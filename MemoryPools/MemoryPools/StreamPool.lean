import MemoryPools.Types

/-!
# Stream pool (queuing semantics)

A bounded ring buffer of capacity `n` with a single writer and any number of
independent subscribers. The writer never blocks: a subscriber that falls more
than `n` items behind loses the oldest items, and the loss is counted exactly
in `StreamSub.overruns`.
-/

namespace MemoryPools

variable {α : Type} {n : Nat} [NeZero n]

/-- Ring slot used for sequence number `k`. -/
def slot (k : Nat) : Fin n := ⟨k % n, Nat.mod_lt _ (Nat.pos_of_neZero n)⟩

structure StreamPool (α : Type) (n : Nat) where
  buf  : Fin n → Option (Item α)
  /-- Total number of items ever published = next sequence number. -/
  head : Nat

def StreamPool.empty : StreamPool α n := { buf := fun _ => none, head := 0 }

def StreamPool.publish (p : StreamPool α n) (payload : α) (ts : Nat) (v : Validity) :
    StreamPool α n :=
  let idx := slot (n := n) p.head
  let it : Item α := { seq := p.head, ts := ts, validity := v, payload := payload }
  { buf  := fun i => if i = idx then some it else p.buf i
    head := p.head + 1 }

structure StreamSub where
  cursor   : Nat := 0
  overruns : Nat := 0

/-- Read the next item for a subscriber. Reading does not modify the pool, so
subscribers cannot influence the publisher or each other. -/
def StreamPool.read (p : StreamPool α n) (s : StreamSub) : Option (Item α) × StreamSub :=
  if s.cursor < p.head then
    let start := if p.head - s.cursor > n then p.head - n else s.cursor
    (p.buf (slot start),
     { cursor := start + 1, overruns := s.overruns + (start - s.cursor) })
  else
    (none, s)

/-- Pool invariant: every one of the last `n` published items is still in its
slot and carries the right sequence number. -/
def StreamPool.Inv (p : StreamPool α n) : Prop :=
  ∀ k, k < p.head → p.head - k ≤ n → ∃ it, p.buf (slot k) = some it ∧ it.seq = k

theorem slot_ne {k h : Nat} (hk : k < h) (hd : h - k < n) :
    slot (n := n) k ≠ slot h := by
  intro heq
  have hm : k % n = h % n := by
    have := congrArg Fin.val heq
    simpa [slot] using this
  have h0 : (h - k) % n = 0 := Nat.sub_mod_eq_zero_of_mod_eq hm.symm
  have hdvd := Nat.dvd_of_mod_eq_zero h0
  have := Nat.le_of_dvd (by omega) hdvd
  omega

theorem StreamPool.empty_inv : (StreamPool.empty : StreamPool α n).Inv := by
  intro k hk
  simp [StreamPool.empty] at hk

/-- Publishing preserves the invariant (no loss or corruption of the last `n` items). -/
theorem StreamPool.publish_inv (p : StreamPool α n) (hinv : p.Inv) (x ts v) :
    (p.publish x ts v).Inv := by
  intro k hk hkn
  simp only [StreamPool.publish] at hk hkn ⊢
  by_cases hkh : k = p.head
  · subst hkh
    exact ⟨{ seq := p.head, ts := ts, validity := v, payload := x }, by simp, rfl⟩
  · have hlt : k < p.head := by omega
    have hle : p.head - k ≤ n := by omega
    have hdn : p.head - k < n := by omega
    obtain ⟨it, hb, hs⟩ := hinv k hlt hle
    refine ⟨it, ?_, hs⟩
    have hne := slot_ne (n := n) hlt hdn
    simp [hne, hb]

theorem StreamPool.publish_head (p : StreamPool α n) (x ts v) :
    (p.publish x ts v).head = p.head + 1 := rfl

/-- Reading from an empty subscriber position yields nothing and changes nothing. -/
theorem StreamPool.read_empty (p : StreamPool α n) (s : StreamSub)
    (h : ¬ s.cursor < p.head) : p.read s = (none, s) := by
  simp [StreamPool.read, h]

/-- Core read theorem: the delivered item is in order, never duplicated, and
every skipped item is accounted for in `overruns`. -/
theorem StreamPool.read_some (p : StreamPool α n) (hinv : p.Inv) (s : StreamSub)
    (h : s.cursor < p.head) :
    ∃ it, (p.read s).1 = some it ∧
      s.cursor ≤ it.seq ∧ it.seq < p.head ∧
      (p.read s).2.cursor = it.seq + 1 ∧
      (p.read s).2.overruns = s.overruns + (it.seq - s.cursor) ∧
      (p.head - s.cursor ≤ n → it.seq = s.cursor) ∧
      (n < p.head - s.cursor → it.seq = p.head - n) := by
  have hn := Nat.pos_of_neZero n
  by_cases hov : p.head - s.cursor > n
  · have hs : p.head - n < p.head := by omega
    have hr : p.head - (p.head - n) ≤ n := by omega
    obtain ⟨it, hb, hseq⟩ := hinv _ hs hr
    have hrd : p.read s = (some it, StreamSub.mk (p.head - n + 1)
        (s.overruns + (p.head - n - s.cursor))) := by
      simp [StreamPool.read, h, hov, hb]
    refine ⟨it, by rw [hrd], by omega, by omega, ?_, ?_, fun hh => by omega,
      fun _ => hseq⟩
    · simp only [hrd]; omega
    · simp only [hrd]; omega
  · have hr : p.head - s.cursor ≤ n := by omega
    obtain ⟨it, hb, hseq⟩ := hinv _ h hr
    have hrd : p.read s = (some it, StreamSub.mk (s.cursor + 1)
        (s.overruns + (s.cursor - s.cursor))) := by
      simp [StreamPool.read, h, hov, hb]
    refine ⟨it, by rw [hrd], by omega, by omega, ?_, ?_, fun _ => hseq,
      fun hh => by omega⟩
    · simp only [hrd]; omega
    · simp only [hrd]; omega

/-- No overrun: the subscriber receives exactly the next item. -/
theorem StreamPool.read_no_overrun (p : StreamPool α n) (hinv : p.Inv) (s : StreamSub)
    (h : s.cursor < p.head) (hn : p.head - s.cursor ≤ n) :
    ∃ it, (p.read s).1 = some it ∧ it.seq = s.cursor ∧
      (p.read s).2 = { cursor := s.cursor + 1, overruns := s.overruns } := by
  obtain ⟨it, h1, _, _, h4, h5, h6, _⟩ := p.read_some hinv s h
  have hseq := h6 hn
  refine ⟨it, h1, hseq, ?_⟩
  rw [hseq, Nat.sub_self, Nat.add_zero] at h5
  rcases hr : (p.read s).2 with ⟨c, o⟩
  rw [hr] at h4 h5
  simp only at h4 h5
  simp [h4, h5, hseq]

/-- Overrun: the subscriber resumes at the oldest retained item and the exact
number of lost items is added to `overruns`. -/
theorem StreamPool.read_overrun (p : StreamPool α n) (hinv : p.Inv) (s : StreamSub)
    (h : s.cursor < p.head) (hn : n < p.head - s.cursor) :
    ∃ it, (p.read s).1 = some it ∧ it.seq = p.head - n ∧
      (p.read s).2.overruns = s.overruns + (p.head - n - s.cursor) := by
  obtain ⟨it, h1, _, _, _, h5, _, h7⟩ := p.read_some hinv s h
  have hseq := h7 hn
  exact ⟨it, h1, hseq, by rw [h5, hseq]⟩

end MemoryPools
