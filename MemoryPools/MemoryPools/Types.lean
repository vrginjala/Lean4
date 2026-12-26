/-!
# Common types

Every datum stored in a pool is an `Item`: a payload plus a header carrying
the pool-assigned sequence number, the acquisition timestamp and the
validity declared by the publisher.
-/

namespace MemoryPools

/-- Data validity, ordered `valid > stale > invalid`. -/
inductive Validity where
  | valid
  | stale
  | invalid
  deriving DecidableEq, Repr

/-- Numeric rank used to state "validity can only degrade". -/
def Validity.rank : Validity → Nat
  | .valid   => 2
  | .stale   => 1
  | .invalid => 0

/-- A pool entry. `seq` is assigned by the pool (never by the caller),
`ts` is the acquisition time in ticks (e.g. microseconds of on-board time). -/
structure Item (α : Type) where
  seq      : Nat
  ts       : Nat
  validity : Validity
  payload  : α
  deriving Repr

/-- Validity as seen by a consumer at time `now`: an item older than
`maxAge` ticks is downgraded to `stale`; `invalid` is never upgraded. -/
def Item.effectiveValidity {α : Type} (it : Item α) (now maxAge : Nat) : Validity :=
  if it.validity = .invalid then .invalid
  else if it.ts + maxAge < now then .stale
  else it.validity

/-- Ageing never improves validity. -/
theorem Item.effectiveValidity_rank_le {α : Type} (it : Item α) (now maxAge : Nat) :
    (it.effectiveValidity now maxAge).rank ≤ it.validity.rank := by
  unfold Item.effectiveValidity
  split
  · simp [Validity.rank]
  · split
    · rename_i hne _
      cases hv : it.validity <;> simp_all [Validity.rank]
    · exact Nat.le_refl _

/-- `invalid` is absorbing. -/
theorem Item.effectiveValidity_invalid {α : Type} (it : Item α) (now maxAge : Nat)
    (h : it.validity = .invalid) : it.effectiveValidity now maxAge = .invalid := by
  simp [Item.effectiveValidity, h]

/-- A valid item that is not older than `maxAge` stays valid. -/
theorem Item.effectiveValidity_fresh {α : Type} (it : Item α) (now maxAge : Nat)
    (hv : it.validity = .valid) (hage : now ≤ it.ts + maxAge) :
    it.effectiveValidity now maxAge = .valid := by
  have : ¬ (it.ts + maxAge < now) := by omega
  simp [Item.effectiveValidity, hv, this]

/-- A valid item older than `maxAge` becomes `stale`. -/
theorem Item.effectiveValidity_old {α : Type} (it : Item α) (now maxAge : Nat)
    (hv : it.validity = .valid) (hage : it.ts + maxAge < now) :
    it.effectiveValidity now maxAge = .stale := by
  simp [Item.effectiveValidity, hv, hage]

end MemoryPools
