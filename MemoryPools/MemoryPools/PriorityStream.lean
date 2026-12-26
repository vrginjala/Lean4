import MemoryPools.StreamPool

/-!
# Priority stream (telecommand pool)

One `StreamPool` per priority level. The publisher (TC decoder) picks the level;
a subscriber (command dispatcher) always drains the highest non-empty level first.
Order is FIFO within a level. Because levels are separate rings, a flood of
low-priority commands can never overwrite higher-priority ones.

Strict priority can starve low levels; bounding that (rate limits, aging) is a
scheduling-policy decision left to the dispatcher.
-/

namespace MemoryPools

variable {α : Type} {n : Nat} [NeZero n]

inductive Priority where
  | critical
  | high
  | normal
  | low
  deriving DecidableEq, Repr

/-- Highest priority first. -/
def Priority.all : List Priority := [.critical, .high, .normal, .low]

structure PriorityStream (α : Type) (n : Nat) where
  levels : Priority → StreamPool α n

def PriorityStream.empty : PriorityStream α n := { levels := fun _ => StreamPool.empty }

def PriorityStream.publish (pp : PriorityStream α n) (prio : Priority)
    (payload : α) (ts : Nat) (v : Validity) : PriorityStream α n :=
  { levels := fun q =>
      if q = prio then (pp.levels q).publish payload ts v else pp.levels q }

structure PrioSub where
  levels : Priority → StreamSub

def PrioSub.init : PrioSub := { levels := fun _ => {} }

/-- Scan `ls` in order and take the first level with unread data. -/
def PriorityStream.readFrom (pp : PriorityStream α n) (ss : PrioSub) :
    List Priority → Option (Priority × Item α) × PrioSub
  | [] => (none, ss)
  | q :: qs =>
    if (ss.levels q).cursor < (pp.levels q).head then
      match (pp.levels q).read (ss.levels q) with
      | (some it, s') =>
        (some (q, it), { levels := fun r => if r = q then s' else ss.levels r })
      | (none, _) => (none, ss)
    else
      pp.readFrom ss qs

def PriorityStream.read (pp : PriorityStream α n) (ss : PrioSub) :
    Option (Priority × Item α) × PrioSub :=
  pp.readFrom ss Priority.all

/-- Publishing at one level leaves every other level untouched (isolation). -/
theorem PriorityStream.publish_other (pp : PriorityStream α n) (prio r : Priority)
    (x ts v) (h : r ≠ prio) : (pp.publish prio x ts v).levels r = pp.levels r := by
  simp [PriorityStream.publish, h]

/-- Whatever `readFrom` delivers comes from a level that had unread data, and
every level scanned before it was empty for this subscriber. -/
theorem PriorityStream.readFrom_prefix (pp : PriorityStream α n) (ss : PrioSub)
    (ls : List Priority) (q : Priority) (it : Item α) (ss' : PrioSub)
    (h : pp.readFrom ss ls = (some (q, it), ss')) :
    ∃ pre post, ls = pre ++ q :: post ∧
      (∀ r ∈ pre, ¬ (ss.levels r).cursor < (pp.levels r).head) ∧
      (ss.levels q).cursor < (pp.levels q).head := by
  induction ls with
  | nil => simp [PriorityStream.readFrom] at h
  | cons l ls ih =>
    unfold PriorityStream.readFrom at h
    by_cases hc : (ss.levels l).cursor < (pp.levels l).head
    · simp only [hc, ↓reduceIte] at h
      split at h
      · rename_i it' s' hread
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨⟨hq, _⟩, _⟩ := h
        subst hq
        exact ⟨[], ls, by simp, by simp, hc⟩
      · simp at h
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨pre, post, hl, hpre, hq⟩ := ih h
      refine ⟨l :: pre, post, by simp [hl], ?_, hq⟩
      intro r hr
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hc
      · exact hpre r hr

theorem PriorityStream.readFrom_skip (pp : PriorityStream α n) (ss : PrioSub)
    (l : Priority) (ls : List Priority)
    (hc : ¬ (ss.levels l).cursor < (pp.levels l).head) :
    pp.readFrom ss (l :: ls) = pp.readFrom ss ls := by
  simp [PriorityStream.readFrom, hc]

theorem PriorityStream.readFrom_take (pp : PriorityStream α n) (ss : PrioSub)
    (l : Priority) (ls : List Priority) (q : Priority) (it : Item α) (ss' : PrioSub)
    (hc : (ss.levels l).cursor < (pp.levels l).head)
    (h : pp.readFrom ss (l :: ls) = (some (q, it), ss')) : q = l := by
  obtain ⟨pre, post, hl, hpre, _⟩ := pp.readFrom_prefix ss _ q it ss' h
  cases pre with
  | nil => simp at hl; exact hl.1.symm
  | cons a pre =>
    simp at hl
    obtain ⟨rfl, _⟩ := hl
    exact absurd hc (hpre l (by simp))

/-- Strict priority: if a level delivers, all higher levels were empty. -/
theorem PriorityStream.read_priority (pp : PriorityStream α n) (ss : PrioSub)
    (q : Priority) (it : Item α) (ss' : PrioSub)
    (h : pp.read ss = (some (q, it), ss')) :
    (q = .critical) ∨
    (q = .high   ∧ ¬ (ss.levels .critical).cursor < (pp.levels .critical).head) ∨
    (q = .normal ∧ ¬ (ss.levels .critical).cursor < (pp.levels .critical).head
                 ∧ ¬ (ss.levels .high).cursor < (pp.levels .high).head) ∨
    (q = .low    ∧ ¬ (ss.levels .critical).cursor < (pp.levels .critical).head
                 ∧ ¬ (ss.levels .high).cursor < (pp.levels .high).head
                 ∧ ¬ (ss.levels .normal).cursor < (pp.levels .normal).head) := by
  unfold PriorityStream.read at h
  have h0 : pp.readFrom ss [.critical, .high, .normal, .low] = (some (q, it), ss') := h
  by_cases c1 : (ss.levels .critical).cursor < (pp.levels .critical).head
  · exact Or.inl (pp.readFrom_take ss _ _ q it ss' c1 h0)
  rw [pp.readFrom_skip ss _ _ c1] at h0
  by_cases c2 : (ss.levels .high).cursor < (pp.levels .high).head
  · exact Or.inr (Or.inl ⟨pp.readFrom_take ss _ _ q it ss' c2 h0, c1⟩)
  rw [pp.readFrom_skip ss _ _ c2] at h0
  by_cases c3 : (ss.levels .normal).cursor < (pp.levels .normal).head
  · exact Or.inr (Or.inr (Or.inl ⟨pp.readFrom_take ss _ _ q it ss' c3 h0, c1, c2⟩))
  rw [pp.readFrom_skip ss _ _ c3] at h0
  by_cases c4 : (ss.levels .low).cursor < (pp.levels .low).head
  · exact Or.inr (Or.inr (Or.inr ⟨pp.readFrom_take ss _ _ q it ss' c4 h0, c1, c2, c3⟩))
  rw [pp.readFrom_skip ss _ _ c4] at h0
  simp [PriorityStream.readFrom] at h0

end MemoryPools
