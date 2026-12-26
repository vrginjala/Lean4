import MemoryPools.Types

/-!
# State pool (sampling semantics)

Holds only the latest value. Used for sensor data, actuator set-points and
housekeeping telemetry. One publisher, any number of subscribers; each
subscriber remembers which publication it last consumed.
-/

namespace MemoryPools

variable {α : Type}

structure StatePool (α : Type) where
  latest : Option (Item α) := none
  /-- Number of publications so far = sequence number of the next one. -/
  count  : Nat := 0

def StatePool.publish (p : StatePool α) (payload : α) (ts : Nat) (v : Validity) :
    StatePool α :=
  { latest := some { seq := p.count, ts := ts, validity := v, payload := payload }
    count  := p.count + 1 }

/-- Latest value, regardless of whether the caller has seen it. -/
def StatePool.peek (p : StatePool α) : Option (Item α) := p.latest

/-- Next unseen sequence number for a subscriber. -/
structure StateSub where
  seen : Nat := 0

/-- Return the latest item if it is new to this subscriber. -/
def StatePool.poll (p : StatePool α) (s : StateSub) : Option (Item α) × StateSub :=
  match p.latest with
  | some it => if s.seen ≤ it.seq then (some it, { seen := it.seq + 1 }) else (none, s)
  | none    => (none, s)

theorem StatePool.publish_count (p : StatePool α) (x ts v) :
    (p.publish x ts v).count = p.count + 1 := rfl

theorem StatePool.peek_publish (p : StatePool α) (x ts v) :
    (p.publish x ts v).peek =
      some { seq := p.count, ts := ts, validity := v, payload := x } := rfl

/-- A subscriber that is up to date with the pool sees every new publication. -/
theorem StatePool.poll_after_publish (p : StatePool α) (s : StateSub)
    (hs : s.seen ≤ p.count) (x ts v) :
    ∃ it, ((p.publish x ts v).poll s).1 = some it ∧
          it.payload = x ∧ it.ts = ts ∧ it.validity = v ∧ it.seq = p.count := by
  refine ⟨{ seq := p.count, ts := ts, validity := v, payload := x }, ?_, rfl, rfl, rfl, rfl⟩
  simp [StatePool.poll, StatePool.publish, hs]

/-- A second poll without an intervening publication returns nothing. -/
theorem StatePool.poll_twice (p : StatePool α) (s : StateSub) :
    (p.poll (p.poll s).2).1 = none := by
  unfold StatePool.poll
  cases h : p.latest with
  | none => simp
  | some it =>
    by_cases hs : s.seen ≤ it.seq
    · have hn : ¬ (it.seq + 1 ≤ it.seq) := by omega
      simp [hs, hn]
    · simp [hs]

end MemoryPools
