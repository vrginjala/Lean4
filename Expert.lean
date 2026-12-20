/-
  My fourth Lean 4 program: even more advanced theorems.
  Read Hello.lean, Theorems.lean and Advanced.lean first.

  Check it with:   lean Expert.lean

  What is inside:
    1. Vectors with their length in the type    (dependent types)
    2. Group theory from three axioms           (type classes, algebra)
    3. Euclid's gcd algorithm is correct        (proving termination)
    4. The square root of 2 is irrational       (infinite descent)
    5. The pigeonhole principle                 (a clever induction)
    6. Lawvere's fixed point theorem            (Cantor, generalized)
    7. Verifying a C-like while loop            (Hoare logic)

  Sections do not depend on each other, so you can read them in any order.
-/


/- ========== 1. DEPENDENT TYPES: THE LENGTH IS PART OF THE TYPE ==========

   `Vec α n` is a list of exactly n elements. It resembles std::array<T, N>,
   but in C++ N must be known when you compile. Here n can be any expression,
   even a value that is only known when the program runs.

   A type that mentions a value is called a DEPENDENT type.
-/
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons {n : Nat} (x : α) (xs : Vec α n) : Vec α (n + 1)

/- The first element. There is no case for `nil`, and Lean accepts that:
   the input has length n + 1, so it cannot be empty. Reading from an empty
   vector is a compile error here, not undefined behaviour as in C++. -/
def Vec.head {α : Type} {n : Nat} : Vec α (n + 1) → α
  | cons x _ => x

-- The type promises that the lengths add up, and Lean checks the promise.
def Vec.append {α : Type} {m n : Nat} : Vec α m → Vec α n → Vec α (n + m)
  | nil,       ys => ys
  | cons x xs, ys => cons x (append xs ys)

-- Both inputs must have the same length n, so no element is ever left over.
def Vec.zipWith {α β γ : Type} {n : Nat} (f : α → β → γ) :
    Vec α n → Vec β n → Vec γ n
  | nil,       nil       => nil
  | cons x xs, cons y ys => cons (f x y) (zipWith f xs ys)

def Vec.toList {α : Type} {n : Nat} : Vec α n → List α
  | nil       => []
  | cons x xs => x :: xs.toList

-- The number in the type really is the length.
theorem Vec.length_toList {α : Type} {n : Nat} (v : Vec α n) :
    v.toList.length = n := by
  induction v with
  | nil => rfl
  | cons x xs ih => simp [Vec.toList, ih]


/- ========== 2. GROUP THEORY FROM THREE AXIOMS ==========

   A `class` is like a C++ concept or an abstract base class: it lists what a
   type must provide. The difference is that it can also demand LAWS, and
   whoever writes an instance must prove them.

   A group has a multiplication, a unit `one`, and inverses. We assume only the
   LEFT unit and LEFT inverse laws, and prove that the right ones follow.
-/
class Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc   : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul : ∀ a, mul (inv a) a = one

namespace Grp        -- like a C++ namespace

infixl:70 " ⋆ " => Grp.mul      -- lets us write a ⋆ b

variable {G : Type} [Grp G]     -- "for any group G" in the theorems below

-- Cancel a on the left: multiply both sides by its inverse.
theorem cancel (a b c : G) (h : a ⋆ b = a ⋆ c) : b = c := by
  calc b = one ⋆ b         := (one_mul b).symm
    _ = (inv a ⋆ a) ⋆ b    := by rw [inv_mul]
    _ = inv a ⋆ (a ⋆ b)    := assoc _ _ _
    _ = inv a ⋆ (a ⋆ c)    := by rw [h]
    _ = (inv a ⋆ a) ⋆ c    := (assoc _ _ _).symm
    _ = one ⋆ c            := by rw [inv_mul]
    _ = c                  := one_mul c

-- The right unit law.
theorem mul_one (a : G) : a ⋆ one = a := by
  apply cancel (inv a)
  rw [← assoc, inv_mul, one_mul]

-- The right inverse law.
theorem mul_inv (a : G) : a ⋆ inv a = one := by
  apply cancel (inv a)
  rw [← assoc, inv_mul, one_mul, mul_one]

-- To undo "a then b", undo b first. (Socks and shoes!)
theorem inv_of_mul (a b : G) : inv (a ⋆ b) = inv b ⋆ inv a := by
  apply cancel (a ⋆ b)
  rw [mul_inv, assoc, ← assoc b, mul_inv, one_mul, mul_inv]

end Grp

/- The integers with + are a group. We supply the operations AND the proofs.
   Everything proved above now holds for Int, with no extra work. -/
instance : Grp Int where
  mul a b := a + b
  one     := 0
  inv a   := -a
  assoc   := Int.add_assoc
  one_mul := Int.zero_add
  inv_mul := Int.add_left_neg


/- ========== 3. EUCLID'S ALGORITHM, WITH TERMINATION ==========

   In C:
       unsigned gcd(unsigned a, unsigned b) {
         return b == 0 ? a : gcd(b, a % b);
       }

   The recursion is not on "n + 1 → n", so Lean needs our help to see that it
   stops:
     termination_by b        "look at b: it gets smaller in every call"
     have : a % b < b := ..  the proof that it does get smaller
   `if h : b = 0` also gives us the condition as a proof named h. In the else
   branch, h says b ≠ 0, which the proof needs.
-/
def gcd (a b : Nat) : Nat :=
  if h : b = 0 then a
  else
    have : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
    gcd b (a % b)
termination_by b

/- The full specification, in one line: the divisors of gcd a b are exactly the
   common divisors of a and b.   (↔ means "if and only if")

   `fun_induction` does induction that follows the recursive calls of gcd:
   one case per branch of the `if`.
-/
theorem dvd_gcd_iff (d a b : Nat) : d ∣ gcd a b ↔ d ∣ a ∧ d ∣ b := by
  fun_induction gcd a b with
  | case1 a =>
    -- b = 0, and everything divides 0.
    simp
  | case2 a b h _ ih =>
    rw [ih]
    constructor
    · intro ⟨hb, hmod⟩
      exact ⟨(Nat.dvd_mod_iff hb).mp hmod, hb⟩
    · intro ⟨ha, hb⟩
      exact ⟨hb, (Nat.dvd_mod_iff hb).mpr ha⟩

-- From that, the familiar facts follow: it divides both numbers...
theorem gcd_dvd (a b : Nat) : gcd a b ∣ a ∧ gcd a b ∣ b :=
  (dvd_gcd_iff (gcd a b) a b).mp (Nat.dvd_refl _)

-- ...and no common divisor is greater.
theorem gcd_greatest (a b d : Nat) (ha : d ∣ a) (hb : d ∣ b) (hpos : 0 < a) :
    d ≤ gcd a b := by
  have hd : d ∣ gcd a b := (dvd_gcd_iff d a b).mpr ⟨ha, hb⟩
  have hg : 0 < gcd a b := Nat.pos_of_dvd_of_pos (gcd_dvd a b).left hpos
  exact Nat.le_of_dvd hg hd


/- ========== 4. THE SQUARE ROOT OF 2 IS IRRATIONAL ==========

   If √2 = p / q, then p² = 2q². We show this forces q = 0, so no such
   fraction exists.

   Infinite descent: p² is even, so p is even, say p = 2k. Then q² = 2k², which
   is the same equation with smaller numbers. That cannot go on forever.
   In Lean, "cannot go on forever" is strong induction.

   `grind` is a powerful automatic tactic. Here it does the algebra.
-/
theorem sqrt_two_irrational (p q : Nat) (h : p * p = 2 * (q * q)) : q = 0 := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    -- p is even or odd.
    have hp : ∃ k, p = 2 * k ∨ p = 2 * k + 1 := ⟨p / 2, by omega⟩
    obtain ⟨k, hk⟩ := hp
    cases hk with
    | inr hodd =>
      -- If p is odd then p² is odd, but 2q² is even.
      have : p * p = 2 * (2 * (k * k) + 2 * k) + 1 := by
        rw [hodd]
        grind
      omega
    | inl heven =>
      have hsq : p * p = 4 * (k * k) := by
        rw [heven]
        grind
      have hdescend : q * q = 2 * (k * k) := by omega
      apply Classical.byContradiction
      intro hq
      have hqq : 0 < q * q := Nat.mul_pos (by omega) (by omega)
      -- q is smaller than p, so we may use the induction hypothesis on q.
      have hlt : q < p := by
        apply Classical.byContradiction
        intro hge
        have : p * p ≤ q * q := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hk0 : k = 0 := ih q hlt k hdescend
      rw [hk0] at hdescend
      omega


/- ========== 5. THE PIGEONHOLE PRINCIPLE ==========

   Put m pigeons into n holes, with n < m. Some hole has two pigeons.
   This is why a hash function must have collisions.

   f i is the hole of pigeon i. Pigeons are 0 .. m-1, and holes are 0 .. n-1.

   Induction on the number of holes. Look at the last pigeon, m - 1:
     * If it shares its hole, we are done.
     * If not, remove it and its hole. One hole and one pigeon fewer, so use
       the induction hypothesis. But the holes must still be numbered 0 .. n-1,
       so whoever sat in the last hole moves to the one just freed (function g).
-/
theorem pigeonhole (n m : Nat) (f : Nat → Nat) (hnm : n < m)
    (hf : ∀ i, i < m → f i < n) :
    ∃ i j, i < j ∧ j < m ∧ f i = f j := by
  induction n generalizing m f with
  | zero =>
    -- There are no holes, so pigeon 0 has nowhere to be.
    have := hf 0 hnm
    omega
  | succ n ih =>
    by_cases hshare : ∃ i, i < m - 1 ∧ f i = f (m - 1)
    · obtain ⟨i, hi, hfi⟩ := hshare
      exact ⟨i, m - 1, hi, by omega, hfi⟩
    · have hno : ∀ i, i < m - 1 → f i ≠ f (m - 1) :=
        fun i hi heq => hshare ⟨i, hi, heq⟩
      let g := fun i => if f i = n then f (m - 1) else f i
      have hg : ∀ i, i < m - 1 → g i < n := by
        intro i hi
        have h1 := hf i (by omega)
        have h2 := hf (m - 1) (by omega)
        have h3 := hno i hi
        simp only [g]
        split <;> omega
      obtain ⟨i, j, hij, hj, hgij⟩ := ih (m - 1) g (by omega) hg
      refine ⟨i, j, hij, by omega, ?_⟩
      have h1 := hno i (by omega)
      have h2 := hno j hj
      simp only [g] at hgij
      split at hgij <;> split at hgij <;> omega


/- ========== 6. LAWVERE'S FIXED POINT THEOREM ==========

   Cantor's theorem, the halting problem and Gödel's incompleteness theorem all
   use the same "diagonal" trick. Lawvere (1969) found one theorem behind them:

     If some f : A → (A → B) reaches every function from A to B,
     then every g : B → B has a fixed point (a b with g b = b).

   The proof is two lines. Read it slowly: it is a small gem.
-/
theorem lawvere {A B : Type _} (f : A → (A → B))
    (hf : ∀ h : A → B, ∃ a, f a = h) (g : B → B) : ∃ b, g b = b := by
  obtain ⟨a, ha⟩ := hf (fun x => g (f x x))
  exact ⟨f a a, (congrFun ha a).symm⟩

-- Turn it around: if some g has NO fixed point, no such f exists.
-- `!b` has no fixed point, so infinite bit sequences cannot be listed
-- as number 0, number 1, number 2, ...
theorem bit_sequences_uncountable (f : Nat → (Nat → Bool)) :
    ¬ ∀ s : Nat → Bool, ∃ n, f n = s := by
  intro hf
  obtain ⟨b, hb⟩ := lawvere f hf (fun b => !b)
  cases b <;> simp at hb


/- ========== 7. VERIFYING A C-LIKE PROGRAM: HOARE LOGIC ==========

   So far we proved things about Lean functions. Now we model an imperative
   language, with variables that change and while loops, and prove a program
   in it correct. Tools that verify real C code rest on the same ideas.

   Step 1: the language. `σ` is the type of the program state, that is, the
   values of all variables. An assignment is a function from old to new state.
-/
inductive Cmd (σ : Type) where
  | assign (f : σ → σ)
  | seq (c₁ c₂ : Cmd σ)                          -- c₁; c₂
  | ite (b : σ → Bool) (c₁ c₂ : Cmd σ)           -- if (b) c₁ else c₂
  | loop (b : σ → Bool) (body : Cmd σ)           -- while (b) body

/- Step 2: what programs do. `Runs c s t` means: started in state s, the
   command c stops in state t. This is an inductive PREDICATE. Its cases are
   the only ways to show that a program runs from s to t.
   We cannot simply write a function `run`, because a while loop may never stop.
-/
inductive Runs {σ : Type} : Cmd σ → σ → σ → Prop where
  | assign {f s} : Runs (.assign f) s (f s)
  | seq {c₁ c₂ s t u} : Runs c₁ s t → Runs c₂ t u → Runs (.seq c₁ c₂) s u
  | iteTrue {b c₁ c₂ s t} : b s = true → Runs c₁ s t → Runs (.ite b c₁ c₂) s t
  | iteFalse {b c₁ c₂ s t} : b s = false → Runs c₂ s t → Runs (.ite b c₁ c₂) s t
  | loopStop {b body s} : b s = false → Runs (.loop b body) s s
  | loopStep {b body s t u} : b s = true → Runs body s t →
      Runs (.loop b body) t u → Runs (.loop b body) s u

/- Step 3: specifications. A Hoare triple {P} c {Q} means: if P holds before,
   and c stops, then Q holds after. -/
def Hoare {σ : Type} (P : σ → Prop) (c : Cmd σ) (Q : σ → Prop) : Prop :=
  ∀ s t, P s → Runs c s t → Q t

-- Step 4: one proof rule for each command we need.
theorem hoare_assign {σ : Type} {P Q : σ → Prop} {f : σ → σ}
    (h : ∀ s, P s → Q (f s)) : Hoare P (.assign f) Q := by
  intro s t hP hrun
  cases hrun             -- the only way an assignment can run
  exact h s hP

theorem hoare_seq {σ : Type} {P Q R : σ → Prop} {c₁ c₂ : Cmd σ}
    (h₁ : Hoare P c₁ Q) (h₂ : Hoare Q c₂ R) : Hoare P (.seq c₁ c₂) R := by
  intro s u hP hrun
  cases hrun with
  | seq r₁ r₂ => exact h₂ _ _ (h₁ _ _ hP r₁) r₂

/- The famous rule for loops. Inv is a LOOP INVARIANT: if each trip round the
   loop keeps it true, then it is still true when the loop ends, and the loop
   condition is then false. The proof is by induction on the run itself.
-/
theorem hoare_loop {σ : Type} {Inv : σ → Prop} {b : σ → Bool} {body : Cmd σ}
    (h : Hoare (fun s => Inv s ∧ b s = true) body Inv) :
    Hoare Inv (.loop b body) (fun s => Inv s ∧ b s = false) := by
  intro s t hInv hrun
  generalize hc : Cmd.loop b body = c at hrun
  induction hrun with
  | loopStop hb =>
    cases hc
    exact ⟨hInv, hb⟩
  | loopStep hb hbody _ _ ih =>
    cases hc
    exact ih (h _ _ ⟨hInv, hb⟩ hbody) rfl
  | assign => cases hc
  | seq => cases hc
  | iteTrue => cases hc
  | iteFalse => cases hc

/- Step 5: a real program, and its proof.

       i = 0; sum = 0;
       while (i < n) { i = i + 1; sum = sum + i; }

   Claim: afterwards, 2 * sum = n * (n + 1).
   `{ s with i := 0 }` is a copy of s with the field i changed.
-/
structure Vars where
  n   : Nat
  i   : Nat
  sum : Nat

def sumProgram : Cmd Vars :=
  .seq (.assign fun s => { s with i := 0, sum := 0 })
    (.loop (fun s => s.i < s.n)
      (.seq (.assign fun s => { s with i := s.i + 1 })
            (.assign fun s => { s with sum := s.sum + s.i })))

/- The invariant is the creative part. After each trip, sum is the total up to
   i, so 2 * sum = i * (i + 1), and i has not passed n. When the loop stops,
   i = n, and that is the claim.

   N is the original n: we also check that the program does not change n.
   Without that, a program that sets n = 0 and sum = 0 would pass!
-/
theorem sumProgram_correct (N : Nat) :
    Hoare (fun s => s.n = N) sumProgram
          (fun s => s.n = N ∧ 2 * s.sum = N * (N + 1)) := by
  let Inv : Vars → Prop :=
    fun s => s.n = N ∧ s.i ≤ s.n ∧ 2 * s.sum = s.i * (s.i + 1)
  -- The setup makes the invariant true.
  have hinit : Hoare (fun s => s.n = N)
      (.assign fun s => { s with i := 0, sum := 0 }) Inv := by
    apply hoare_assign
    intro s hs
    simp [Inv, hs]
  -- Each trip keeps it true. In the middle, i is already one ahead of sum.
  have hbody : Hoare (fun s => Inv s ∧ decide (s.i < s.n) = true)
      (.seq (.assign fun s => { s with i := s.i + 1 })
            (.assign fun s => { s with sum := s.sum + s.i })) Inv := by
    refine hoare_seq
      (Q := fun s => s.n = N ∧ s.i ≤ s.n ∧ 2 * (s.sum + s.i) = s.i * (s.i + 1))
      ?_ ?_
    · apply hoare_assign
      intro s ⟨⟨hn, _, hsum⟩, hlt⟩
      have hlt' : s.i < s.n := of_decide_eq_true hlt
      exact ⟨hn, hlt', by grind⟩
    · apply hoare_assign
      intro s hs
      exact hs
  -- Put the pieces together.
  intro s t hs hrun
  obtain ⟨⟨hn, hle, hsum⟩, hstop⟩ :=
    hoare_seq hinit (hoare_loop hbody) s t hs hrun
  have hge : ¬ t.i < t.n := of_decide_eq_false hstop
  have hiN : t.i = N := by omega
  rw [hiN] at hsum
  exact ⟨hn, hsum⟩

/- An honest limit: a Hoare triple says "IF the program stops, the answer is
   right". This is called PARTIAL correctness. That the loop really stops is a
   separate claim, which we did not prove here. -/


/- ========== TRY IT, AND CHECK WHAT WE ASSUMED ========== -/

#eval (Vec.cons 1 (.cons 2 .nil)).head                                -- 1
#eval (Vec.zipWith (· + ·) (.cons 1 (.cons 2 .nil)) (.cons 10 (.cons 20 .nil))).toList   -- [11, 22]
#eval gcd 48 36                                                       -- 12

-- Remove the `--` to see an empty vector rejected by the type checker:
-- #eval (Vec.nil : Vec Nat 0).head

#print axioms Grp.inv_of_mul
#print axioms dvd_gcd_iff
#print axioms sqrt_two_irrational
#print axioms pigeonhole
#print axioms lawvere
#print axioms sumProgram_correct


/- ========== YOUR TURN ==========

   Remove the `--` and replace each `sorry` with a proof.
   Hints: 1: use cancel, then the laws, as in mul_inv.
          2: use Nat.dvd_antisymm, dvd_gcd_iff and gcd_dvd.
          3: copy the shape of hoare_seq. There are two ways an `if` can run.
-/
-- theorem ex1 {G : Type} [Grp G] (a : G) : Grp.inv (Grp.inv a) = a := by sorry
-- theorem ex2 (a b : Nat) : gcd a b = gcd b a := by sorry
-- theorem ex3 {σ : Type} {P Q : σ → Prop} {b : σ → Bool} {c₁ c₂ : Cmd σ}
--     (h₁ : Hoare (fun s => P s ∧ b s = true) c₁ Q)
--     (h₂ : Hoare (fun s => P s ∧ b s = false) c₂ Q) :
--     Hoare P (.ite b c₁ c₂) Q := by sorry
