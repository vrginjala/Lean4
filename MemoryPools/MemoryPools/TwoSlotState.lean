import MemoryPools.StatePool
import MemoryPools.StreamPool

/-!
# Two-slot state pool

Same observable behaviour as `StatePool` (latest value), implemented on a ring
of two slots: item `k` is stored in slot `k % 2`. The slot holding the latest
item is therefore never the one being written by the next publication, which is
what lets a reader copy the latest value without colliding with the writer.

This is the model of `MP_STATE_DOUBLE_SLOT` in `c/src/mempool.c`; the concrete
pool is `StreamPool α 2`, so the ring invariant `StreamPool.publish_inv` is reused.
-/

namespace MemoryPools

variable {α : Type} {n : Nat} [NeZero n]

/-- Two-slot state pool = ring of capacity 2. -/
abbrev TwoSlotState (α : Type) := StreamPool α 2

/-- Latest published item: the slot of sequence number `head - 1`. -/
def StreamPool.latest (p : StreamPool α n) : Option (Item α) :=
  if p.head = 0 then none else p.buf (slot (p.head - 1))

/-- Abstraction to the single-value `StatePool`. -/
def StreamPool.toState (p : StreamPool α n) : StatePool α :=
  { latest := p.latest, count := p.head }

/-- After a publication the latest item is exactly the published one. -/
theorem StreamPool.latest_publish (p : StreamPool α n) (x : α) (ts : Nat) (v : Validity) :
    (p.publish x ts v).latest =
      some { seq := p.head, ts := ts, validity := v, payload := x } := by
  unfold StreamPool.latest StreamPool.publish
  simp

/-- Under the ring invariant, the latest item (if any) has sequence `head - 1`. -/
theorem StreamPool.latest_seq (p : StreamPool α n) (hinv : p.Inv) (h : 0 < p.head) :
    ∃ it, p.latest = some it ∧ it.seq = p.head - 1 := by
  have hn := Nat.pos_of_neZero n
  obtain ⟨it, hb, hs⟩ := hinv (p.head - 1) (by omega) (by omega)
  exact ⟨it, by simp [StreamPool.latest, show p.head ≠ 0 by omega, hb], hs⟩

/-- Refinement: publishing on the ring behaves exactly like publishing on the
abstract `StatePool` (same latest item, same count). Needs no invariant. -/
theorem StreamPool.toState_publish (p : StreamPool α n) (x : α) (ts : Nat) (v : Validity) :
    (p.publish x ts v).toState = p.toState.publish x ts v := by
  unfold StreamPool.toState
  rw [StreamPool.latest_publish, StreamPool.publish_head]
  rfl

/-- Double-buffer safety: with two slots, publishing never writes the slot that
holds the latest item, so a reader of the latest item cannot be overwritten by
the publication in progress. -/
theorem TwoSlotState.write_spares_latest (p : TwoSlotState α) (h : 0 < p.head) :
    slot (n := 2) p.head ≠ slot (n := 2) (p.head - 1) :=
  (slot_ne (n := 2) (k := p.head - 1) (h := p.head) (by omega) (by omega)).symm

/-- With a single slot the same statement is false: the writer always
overwrites the latest item. -/
theorem StreamPool.single_slot_overwrites_latest (k : Nat) :
    slot (n := 1) k = slot (n := 1) (k + 1) := by
  ext
  simp [slot]

/-- The latest item is invalidated only by the second publication after it:
after two more publications the slot of item `k` has been reused. -/
theorem TwoSlotState.slot_reused_after_two (k : Nat) :
    slot (n := 2) k = slot (n := 2) (k + 2) := by
  ext
  simp [slot]

end MemoryPools
