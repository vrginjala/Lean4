/-
  My second Lean 4 program: more theorems. Read Hello.lean first.

  Check it with:   lean Theorems.lean
  No errors means every theorem below is proved.

  In VS Code, put the cursor inside a proof: the InfoView panel shows the GOAL
  (what is left to prove) at that point. It is like a debugger for proofs.

  Each section introduces one or two new tactics (proof steps).
-/


/- ========== 1. `intro` and `exact`: IF ... THEN ... ==========

   For claims P and Q (`Prop` is the type of claims):
       P → Q    means "if P then Q"
   This is the same arrow as in a function type, because a proof of P → Q IS a
   function: give it a proof of P, and it returns a proof of Q.

     intro hp   assume P, and call that assumption hp (like a parameter)
     exact hp   finish: hp is exactly what the goal asks for
-/
theorem p_implies_p (P : Prop) : P → P := by
  intro hp
  exact hp

-- The same proof written directly as a function, like Python's `lambda hp: hp`.
theorem p_implies_p' (P : Prop) : P → P :=
  fun hp => hp

-- Chaining: if P gives Q, and Q gives R, then P gives R.
-- This is just function composition: g(f(x)).
theorem chain (P Q R : Prop) (f : P → Q) (g : Q → R) : P → R := by
  intro hp
  exact g (f hp)


/- ========== 2. AND, OR ==========

   P ∧ Q  means "P and Q"   (type \and in VS Code)
   P ∨ Q  means "P or Q"    (type \or  in VS Code)

   A proof of P ∧ Q is a pair, like a C++ struct with two fields:
     h.left is the proof of P, and h.right is the proof of Q.
   `constructor` splits an "and" goal into two goals. Each `·` proves one.
-/
theorem and_swap (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  constructor
  · exact h.right
  · exact h.left

/- A proof of P ∨ Q is one of two cases, like a tagged union (std::variant).
   `cases h with` handles each case, like a `switch` on the tag.
   `Or.inl` proves an "or" using its left side, `Or.inr` using its right side.
-/
theorem or_swap (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq


/- ========== 3. `rw`: REPLACE EQUALS BY EQUALS ==========

   If h : a = b, then `rw [h]` replaces a with b in the goal, like
   find-and-replace. Afterwards it tries `rfl` to close the goal.

   Here the goal goes from  a + 1 = b + 1  to  b + 1 = b + 1, and is done.
-/
theorem add_one_both (a b : Nat) (h : a = b) : a + 1 = b + 1 := by
  rw [h]

/- `calc` writes a proof as a chain of steps, as you would on paper.
   Each step gives its reason after `:=`. `_` means "the previous right side".
-/
theorem chain_eq (a b c : Nat) (h1 : a = b + 1) (h2 : b = c) : a = c + 1 := by
  calc a = b + 1 := h1
    _ = c + 1 := by rw [h2]


/- ========== 4. `omega` and `simp`: LET LEAN DO THE WORK ==========

   omega   solves goals about whole numbers that use +, -, =, <, ≤, and
           multiplication by a constant.
   simp    simplifies the goal using a large set of library facts.
-/
theorem between (x y : Nat) (h1 : x < y) (h2 : y < x + 2) : y = x + 1 := by
  omega

-- Adding an empty list on the right changes nothing. `++` joins lists.
theorem append_empty (xs : List Nat) : xs ++ [] = xs := by
  simp


/- ========== 5. THERE EXISTS ==========

   ∃ k, ...  means "there is some k such that ..."   (type \ex in VS Code)

   To PROVE it, give an actual k, then prove it works:  ⟨k, proof⟩
   To USE it, unpack the k and its proof:               obtain ⟨k, hk⟩ := h

   `def ... : Prop` defines a property. Think of a function returning bool,
   except that it states a claim instead of computing an answer.
-/
def IsEven (n : Nat) : Prop := ∃ k, n = 2 * k

-- 10 is even, because 10 = 2 * 5.
theorem ten_is_even : IsEven 10 := ⟨5, rfl⟩

-- even + even = even.  If m = 2a and n = 2b, then m + n = 2(a + b).
theorem even_add_even (m n : Nat) (hm : IsEven m) (hn : IsEven n) :
    IsEven (m + n) := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  exact ⟨a + b, by omega⟩


/- ========== 6. NOT ==========

   ¬P  means "not P"   (type \not in VS Code)
   It is defined as  P → False:  "assuming P leads to a contradiction".
   So we `intro` the assumption, then show that it is impossible.

   If 7 = 2 * k for a whole number k, omega finds the contradiction.
-/
theorem seven_not_even : ¬ IsEven 7 := by
  intro h
  obtain ⟨k, hk⟩ := h
  omega


/- ========== 7. INDUCTION: A FAMOUS FORMULA ==========

   0 + 1 + 2 + ... + n = n(n + 1) / 2

   We prove  2 * sumTo n = n * (n + 1)  to avoid division, because division on
   Nat rounds down, like `/` on ints in C.

   In the succ case, the induction hypothesis is
       ih : 2 * sumTo k = k * (k + 1)
   The steps are:
     rw [sumTo]          unfold the definition: sumTo (k+1) = (k+1) + sumTo k
     rw [Nat.mul_add]    multiply out:  2 * (a + b) = 2 * a + 2 * b
     rw [ih]             use the induction hypothesis
     rw [← Nat.add_mul]  collect the common factor (k + 1)
                         (`←` uses an equation from right to left)
     rw [Nat.mul_comm, Nat.add_comm 2 k]
                         reorder the factors, then the sum,
                         until both sides are the same
-/
def sumTo : Nat → Nat
  | 0     => 0
  | n + 1 => (n + 1) + sumTo n

theorem sumTo_formula (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumTo]
    rw [Nat.mul_add]
    rw [ih]
    rw [← Nat.add_mul]
    rw [Nat.mul_comm, Nat.add_comm 2 k]


/- ========== 8. PROVING YOUR OWN CODE CORRECT ==========

   This is where proofs meet programming. We write a function, then prove that
   it behaves correctly for every input, not just the ones we tested.

   `unfold myMax` replaces the name by its definition.
   `split` makes one goal for each branch of the `if`, and remembers the
   condition in each.
   `<;> omega` runs omega on every goal that is left.
-/
def myMax (a b : Nat) : Nat :=
  if a ≤ b then b else a

-- The result is at least as big as both inputs...
theorem myMax_ge (a b : Nat) : a ≤ myMax a b ∧ b ≤ myMax a b := by
  unfold myMax
  split <;> omega

-- ...and it is one of the inputs. Together, these fully describe "maximum".
theorem myMax_is_input (a b : Nat) : myMax a b = a ∨ myMax a b = b := by
  unfold myMax
  split <;> omega


/- ========== YOUR TURN ==========

   Remove the `--` and replace each `sorry` with a proof.
   Hints: 1 is like and_swap. 2 is like ten_is_even. 3 is like even_add_even.
-/
-- theorem ex1 (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by sorry
-- theorem ex2 : IsEven 24 := by sorry
-- theorem ex3 (n : Nat) (h : IsEven n) : IsEven (n + 2) := by sorry


-- The functions are ordinary code too, so we can run them.
#eval sumTo 100     -- 5050
#eval myMax 3 8     -- 8
