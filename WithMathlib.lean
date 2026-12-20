/-
  My fifth Lean 4 program: using Mathlib, Lean's mathematics library.

  Check it with:   lake env lean WithMathlib.lean

  Plain `lean` does not know where Mathlib is. `lake env` tells it, a bit like
  passing -I and -L paths to a C++ compiler. Loading Mathlib takes a while.

  What is inside:
    1. Tactics for algebra             (ring, norm_num, linarith, nlinarith)
    2. Finding theorems in Mathlib     (exact?, #check)
    3. Sums                            (the formula from Theorems.lean, again)
    4. Primes and √2, the short way    (compare Advanced.lean and Expert.lean)
    5. Limits, from the definition     (epsilon and N)
    6. Continuity and derivatives      (calculus)
    7. An equation with a real root    (the intermediate value theorem)
    8. Groups and homomorphisms        (abstract algebra)
-/

-- Like `#include` in C++ or `import` in Python. This loads all of Mathlib.
import Mathlib

-- Like `using namespace`: we can write `Tendsto` for `Filter.Tendsto`.
-- `open ... in` and `open scoped` also switch on notation such as ∑ and 𝓝.
open Filter Finset
open scoped Topology

-- Keeps our names separate from the names in Mathlib.
namespace Lesson5


/- ========== 1. TACTICS FOR ALGEBRA ==========

   ℝ is the type of real numbers (type \R in VS Code). These are the true
   mathematical reals, not `double`: no rounding, and no largest value.
   The price is that you prove things about them rather than compute with them.

     ring        proves equations that follow by expanding and rearranging
     norm_num    proves facts about specific numbers
     linarith    proves linear inequalities from the assumptions
     nlinarith   the same, but also tries multiplying facts together
     positivity  proves goals such as 0 < x or 0 ≤ x
-/
example (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

example : (1 : ℝ) / 3 + 1 / 6 = 1 / 2 := by
  norm_num

-- With `double`, 0.1 + 0.2 == 0.3 is false. With real numbers it is true.
example : (0.1 : ℝ) + 0.2 = 0.3 := by
  norm_num

example (x y : ℝ) (h1 : x + y ≤ 10) (h2 : 4 ≤ x) : y ≤ 6 := by
  linarith

example (x : ℝ) : 0 < x ^ 2 + 1 := by
  positivity

/- A classic: ab ≤ (a² + b²) / 2. The idea is that (a - b)² ≥ 0.
   We give nlinarith that fact as a hint, and it does the rest. -/
theorem two_mul_le (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]


/- ========== 2. FINDING THEOREMS IN MATHLIB ==========

   Mathlib has a huge number of theorems, so finding the right one is a skill:
     * Write `by exact?`. Lean searches the library, and suggests a proof.
     * Guess the name. Names describe the statement: `mul_pos` says that a
       product is positive, and `add_comm` says that + is commutative.
     * Search by meaning or by shape on https://loogle.lean-lang.org
-/
#check mul_pos        -- 0 < a → 0 < b → 0 < a * b
#check sq_nonneg      -- 0 ≤ a ^ 2

-- Replace the proof by `by exact?` to see a suggestion. It may be a different
-- theorem from this one: Mathlib often has several that fit.
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  mul_pos ha hb


/- ========== 3. SUMS ==========

   ∑ i ∈ range n, f i   is   f 0 + f 1 + ... + f (n - 1)
   just like `for i in range(n)` in Python: n itself is not included.
   (type \sum and \in in VS Code)

   sum_range_succ splits off the last term. After that, `ring` or `linarith`
   does the algebra. Compare the many `rw` steps we needed in Theorems.lean!
-/
theorem sum_first (n : ℕ) : 2 * ∑ i ∈ range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

-- The sum of the first n odd numbers is n².   1 + 3 + 5 + 7 = 16 = 4²
theorem sum_odd (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    ring


/- ========== 4. PRIMES AND √2, THE SHORT WAY ==========

   In Advanced.lean and Expert.lean we proved these with our bare hands.
   Mathlib already has them, ready to use like any library function.
-/
theorem primes_infinite (n : ℕ) : ∃ p, n ≤ p ∧ Nat.Prime p :=
  Nat.exists_infinite_primes n

-- Now it is about the real number √2 itself, not only about whole numbers.
theorem sqrt2_irrational : Irrational (√2) :=
  irrational_sqrt_two

-- We can build on it. If 1 + √2 were rational, then √2 would be too.
theorem one_add_sqrt2_irrational : Irrational (1 + √2) := by
  intro ⟨q, hq⟩                  -- suppose 1 + √2 is the fraction q
  apply irrational_sqrt_two
  refine ⟨q - 1, ?_⟩             -- then √2 is the fraction q - 1
  push_cast                      -- move the conversion ℚ → ℝ inside
  linarith


/- ========== 5. LIMITS, FROM THE DEFINITION ==========

   A sequence a₀, a₁, a₂, ... has limit L if, for every tolerance ε > 0, all
   terms from some point N on are within ε of L.

   Think of a game: your opponent picks ε, and you must answer with an N.
-/
def HasLimit (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε

-- 1 / (n + 1) goes to 0. We answer ε with an N that is bigger than 1 / ε.
theorem limit_one_div : HasLimit (fun n => 1 / ((n : ℝ) + 1)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n + 1 := by positivity
  rw [sub_zero, abs_of_pos (by positivity)]
  rw [div_lt_iff₀ hpos]
  rw [div_lt_iff₀ hε] at hN
  nlinarith

-- The limit of a sum is the sum of the limits.
-- The trick: use half of the tolerance for each sequence.
theorem limit_add {a b : ℕ → ℝ} {L M : ℝ}
    (ha : HasLimit a L) (hb : HasLimit b M) :
    HasLimit (fun n => a n + b n) (L + M) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha (ε / 2) (by linarith)
  obtain ⟨N₂, h₂⟩ := hb (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have h₁' := h₁ n (le_trans (le_max_left _ _) hn)
  have h₂' := h₂ n (le_trans (le_max_right _ _) hn)
  -- |x| < c means -c < x and x < c
  rw [abs_lt] at *
  constructor <;> linarith

-- Our definition agrees with Mathlib's far more general one, `Tendsto`.
-- So everything Mathlib knows about limits applies to ours too.
theorem hasLimit_iff (a : ℕ → ℝ) (L : ℝ) :
    HasLimit a L ↔ Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  simp only [HasLimit, Real.dist_eq]


/- ========== 6. CONTINUITY AND DERIVATIVES ==========

   `HasDerivAt f d x` means: at the point x, f has derivative d.
   `fun_prop` proves that functions built from continuous pieces are
   continuous (and the same for other such properties).
-/
example : Continuous (fun x : ℝ => x ^ 2 * Real.sin x + Real.exp x) := by
  fun_prop

-- The derivative of x³ + 2x is 3x² + 2. We combine the rules for x³ and 2x.
-- `convert` uses a proof whose statement is nearly right, and leaves the
-- differences as goals.
theorem deriv_example (x : ℝ) :
    HasDerivAt (fun x => x ^ 3 + 2 * x) (3 * x ^ 2 + 2) x := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  exact h1.add h2

-- The derivative of sin is cos.
example : deriv Real.sin = Real.cos :=
  Real.deriv_sin


/- ========== 7. AN EQUATION WITH A REAL ROOT ==========

   Does x³ + x = 1 have a solution? At x = 0 the left side is 0, which is too
   small. At x = 1 it is 2, which is too big. The function is continuous, so
   somewhere in between it is exactly 1: the intermediate value theorem.

   Note that we prove a root exists without computing it.
   `Set.Icc 0 1` is the closed interval [0, 1].
-/
theorem root_exists : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ x ^ 3 + x = 1 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 + x) (Set.Icc 0 1) := by
    fun_prop
  have hmem : (1 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 3 + 0) ((1 : ℝ) ^ 3 + 1) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨h0, h1⟩, hx⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  exact ⟨x, h0, h1, hx⟩

-- And there is only one root, because x³ + x always increases.
-- If x ≠ y then one is smaller, and then its value is smaller too.
theorem root_unique (x y : ℝ) (hx : x ^ 3 + x = 1) (hy : y ^ 3 + y = 1) :
    x = y := by
  have hfactor : (x - y) * (x ^ 2 + x * y + y ^ 2 + 1) = 0 := by
    linear_combination hx - hy
  have hpos : 0 < x ^ 2 + x * y + y ^ 2 + 1 := by
    nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
  cases mul_eq_zero.mp hfactor with
  | inl h => linarith
  | inr h => linarith


/- ========== 8. GROUPS AND HOMOMORPHISMS ==========

   In Expert.lean we built our own group class. Mathlib has `Group`, and
   thousands of theorems about it. The tactic `group` proves any equation that
   holds in every group.
-/
example {G : Type} [Group G] (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  group

-- If every element is its own inverse, the group is commutative.
theorem comm_of_square_one {G : Type} [Group G] (h : ∀ a : G, a * a = 1)
    (a b : G) : a * b = b * a := by
  have hinv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_left (h x)
  calc a * b = (a * b)⁻¹ := (hinv _).symm
    _ = b⁻¹ * a⁻¹        := mul_inv_rev a b
    _ = b * a            := by rw [hinv, hinv]

/- `G →* H` is the type of homomorphisms: functions with f (a * b) = f a * f b.
   f is one-to-one exactly when only 1 is sent to 1. -/
theorem injective_iff {G H : Type} [Group G] [Group H] (f : G →* H) :
    Function.Injective f ↔ ∀ a, f a = 1 → a = 1 := by
  constructor
  · intro hf a ha
    apply hf
    rw [ha, map_one]
  · intro h a b hab
    have h1 : a * b⁻¹ = 1 := by
      apply h
      rw [map_mul, map_inv, hab, mul_inv_cancel]
    exact mul_inv_eq_one.mp h1

-- Lagrange's theorem: the size of a subgroup divides the size of the group.
example {G : Type} [Group G] (H : Subgroup G) : Nat.card H ∣ Nat.card G :=
  Subgroup.card_subgroup_dvd_card H


/- ========== CHECK WHAT WE ASSUMED ========== -/

#print axioms limit_add
#print axioms root_exists
#print axioms injective_iff


/- ========== YOUR TURN ==========

   Remove the `--` and replace each `sorry` with a proof.
   Hints: 1: nlinarith, with three squares as hints.
          2: the same shape as sum_odd.
          3: the same shape as limit_add, but simpler. Any N will do.
-/
-- theorem ex1 (a b c : ℝ) : a*b + b*c + c*a ≤ a^2 + b^2 + c^2 := by sorry
-- theorem ex2 (n : ℕ) : (∑ i ∈ range n, 2 ^ i) + 1 = 2 ^ n := by sorry
-- theorem ex3 (c : ℝ) : HasLimit (fun _ => c) c := by sorry

end Lesson5
