/-
  My sixth Lean 4 program: more advanced mathematics with Mathlib.
  Read WithMathlib.lean first.

  Check it with:   lake env lean MathlibAdvanced.lean

  What is inside:
    1. Number theory        (modular arithmetic, Fermat's little theorem)
    2. Linear algebra       (linear maps, rank-nullity, Cayley-Hamilton)
    3. Cauchy-Schwarz       (geometry in any number of dimensions)
    4. Compactness          (why a maximum exists)
    5. The mean value theorem (f' = 0 means f is constant)
    6. Integrals            (the fundamental theorem of calculus)
    7. Contractions         (Banach's fixed point theorem)
    8. Complex numbers      (Euler's identity, roots of polynomials)
    9. Abstract algebra     (the first isomorphism theorem)

  Two kinds of theorem appear below. Some we prove ourselves, step by step.
  Others are famous results that Mathlib already contains; there the skill is
  to state them correctly and to USE them. Comments marked [library] say so.
-/
import Mathlib

open Set
open scoped Topology

namespace Lesson6


/- ========== 1. NUMBER THEORY ==========

   `a ≡ b [MOD n]` means a % n == b % n.
   `ZMod n` is the type of integers modulo n, where arithmetic wraps around.
   C's `unsigned char` behaves like ZMod 256.

   ZMod 4 has only 4 elements, so `decide` can simply try every case.
-/
theorem squares_mod_four : ∀ x y : ZMod 4, x ^ 2 + y ^ 2 ≠ 3 := by
  decide

-- So a number that is 3 more than a multiple of 4 is never a sum of two
-- squares. A finite check settles infinitely many cases!
theorem not_sum_two_squares (a b k : ℤ) : a ^ 2 + b ^ 2 ≠ 4 * k + 3 := by
  intro h
  -- Apply "take it modulo 4" to both sides of h.
  have h4 := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at h4
  have h0 : (4 : ZMod 4) = 0 := by decide
  rw [h0, zero_mul, zero_add] at h4
  exact squares_mod_four _ _ h4

-- [library] Fermat's little theorem: aᵖ = a modulo a prime p.
-- `[Fact p.Prime]` passes "p is prime" automatically, like a type class.
theorem fermat_little (p : ℕ) [Fact p.Prime] (a : ZMod p) : a ^ p = a :=
  ZMod.pow_card a

-- Using it: p divides aᵖ - a, for every integer a.
theorem prime_dvd_pow_sub (p : ℕ) [Fact p.Prime] (a : ℤ) :
    (p : ℤ) ∣ a ^ p - a := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [fermat_little, sub_self]


/- ========== 2. LINEAR ALGEBRA ==========

   `V →ₗ[ℝ] W` is the type of linear maps from V to W, for real vector spaces.
   There are no matrices and no coordinates here, so the results hold for any
   vector space, including spaces whose "vectors" are functions.

   LinearMap.ker f is the kernel: all v with f v = 0.
-/
section LinearAlgebra

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

-- A linear map is one-to-one exactly when only 0 is sent to 0.
theorem linear_injective_iff (f : V →ₗ[ℝ] W) :
    Function.Injective f ↔ ∀ v, f v = 0 → v = 0 := by
  constructor
  · intro hf v hv
    apply hf
    rw [hv, map_zero]
  · intro h u v huv
    have : u - v = 0 := by
      apply h
      rw [map_sub, huv, sub_self]
    exact sub_eq_zero.mp this

-- [library] Rank-nullity: dim (image) + dim (kernel) = dim V.
theorem rank_nullity [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] W) :
    Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.ker f)
      = Module.finrank ℝ V :=
  LinearMap.finrank_range_add_finrank_ker f

-- Using it: a map into a smaller space must send some nonzero vector to 0.
-- It is the pigeonhole principle, for dimensions.
theorem exists_nonzero_in_kernel [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (f : V →ₗ[ℝ] W) (h : Module.finrank ℝ W < Module.finrank ℝ V) :
    ∃ v, v ≠ 0 ∧ f v = 0 := by
  by_contra hnone
  push Not at hnone
  have hinj : Function.Injective f := by
    rw [linear_injective_iff]
    intro v hv
    by_contra hv0
    exact hnone v hv0 hv
  have := LinearMap.finrank_le_finrank_of_injective hinj
  omega

end LinearAlgebra

-- Concrete matrices: `!![a, b; c, d]` has rows (a, b) and (c, d).
example : !![1, 2; 3, 4] * !![0, 1; 1, 0] = !![2, 1; 4, (3 : ℤ)] := by
  decide

-- [library] Cayley-Hamilton: a matrix is a root of its own characteristic
-- polynomial. `Fin n` is the type with the n elements 0, ..., n - 1.
theorem cayley_hamilton {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Polynomial.aeval M M.charpoly = 0 :=
  Matrix.aeval_self_charpoly M


/- ========== 3. THE CAUCHY-SCHWARZ INEQUALITY ==========

   (a₁b₁ + ... + aₙbₙ)² ≤ (a₁² + ... + aₙ²)(b₁² + ... + bₙ²)

   Mathlib has it, but the proof is lovely, so we do it ourselves. Write
     A = ∑ aᵢ²,  B = ∑ bᵢ²,  C = ∑ aᵢbᵢ.
   For every real t,  ∑ (aᵢ t + bᵢ)² = A t² + 2C t + B,  and this is ≥ 0.
   A quadratic that is never negative has discriminant ≤ 0:
     (2C)² - 4AB ≤ 0,   which says   C² ≤ AB.
-/
theorem cauchy_schwarz {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i, a i * b i) ^ 2 ≤ (∑ i, a i ^ 2) * (∑ i, b i ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ (∑ i, a i ^ 2) * (t * t)
      + (2 * ∑ i, a i * b i) * t + ∑ i, b i ^ 2 := by
    intro t
    have hexpand : (∑ i, a i ^ 2) * (t * t) + (2 * ∑ i, a i * b i) * t
        + ∑ i, b i ^ 2 = ∑ i, (a i * t + b i) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hexpand]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  nlinarith


/- ========== 4. COMPACTNESS: WHY A MAXIMUM EXISTS ==========

   Does a function reach a largest value? Not always: f x = x on the open
   interval (0, 1) gets close to 1, but never reaches it.

   A closed, bounded interval [a, b] is COMPACT, and on a compact set every
   continuous function has a maximum.

   `Icc a b` is [a, b].  `Ioo a b` is (a, b), without the end points.
-/
theorem exists_max (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, ∀ x ∈ Icc a b, f x ≤ f c := by
  obtain ⟨c, hc, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf
  exact ⟨c, hc, fun x hx => hmax hx⟩

-- And the open interval really does fail. If c were the largest point, then
-- the point halfway between c and 1 would be larger.
theorem no_max_on_open : ¬ ∃ c ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1, x ≤ c := by
  intro ⟨c, ⟨h0, h1⟩, hmax⟩
  have := hmax ((c + 1) / 2) ⟨by linarith, by linarith⟩
  linarith


/- ========== 5. THE MEAN VALUE THEOREM ==========

   Drive 100 km in one hour, and at some moment your speed is exactly 100 km/h.
   In symbols: some c between a and b has  f' c = (f b - f a) / (b - a).

   We use it to show: if f' is 0 everywhere, then f is constant.
-/
theorem constant_of_deriv_zero (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (h0 : ∀ x, deriv f x = 0) (x y : ℝ) : f x = f y := by
  -- First the case x < y. The case y < x then follows by symmetry.
  have key : ∀ a b : ℝ, a < b → f a = f b := by
    intro a b hab
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hab
      hf.continuous.continuousOn hf.differentiableOn
    rw [h0 c] at hc
    have hba : b - a ≠ 0 := by linarith
    field_simp at hc
    linarith
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact key x y hxy
  · rw [hxy]
  · exact (key y x hxy).symm

/- A lovely use: sin² + cos² has derivative 2 sin cos - 2 cos sin = 0, so it is
   constant. At 0 it is 0 + 1 = 1. So it is 1 everywhere! -/
theorem sin_sq_add_cos_sq' (x : ℝ) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  have hderiv : ∀ t, HasDerivAt
      (fun t => Real.sin t ^ 2 + Real.cos t ^ 2) 0 t := by
    intro t
    have h := ((Real.hasDerivAt_sin t).pow 2).add ((Real.hasDerivAt_cos t).pow 2)
    convert h using 1
    ring
  have hconst := constant_of_deriv_zero
    (fun t => Real.sin t ^ 2 + Real.cos t ^ 2)
    (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv) x 0
  -- `simp` would finish at once, as Mathlib knows this identity. That would be
  -- cheating, so we only use the values of sin and cos at 0.
  have hzero : Real.sin 0 ^ 2 + Real.cos 0 ^ 2 = 1 := by
    rw [Real.sin_zero, Real.cos_zero]
    norm_num
  exact hconst.trans hzero


/- ========== 6. INTEGRALS ==========

   `∫ x in a..b, f x` is the integral of f from a to b.

   The fundamental theorem of calculus: if F' = f, the integral is F b - F a.
-/
-- The short way: simp knows the integrals of common functions.
example : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by
  rw [integral_pow]
  norm_num

-- The long way, showing the theorem at work: ∫ 2x eˣ² dx, with F x = eˣ².
theorem integral_example :
    ∫ x in (0 : ℝ)..1, 2 * x * Real.exp (x ^ 2) = Real.exp 1 - 1 := by
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun x => Real.exp (x ^ 2)) (2 * x * Real.exp (x ^ 2)) x := by
    intro x _
    have h := (hasDerivAt_pow 2 x).exp       -- the chain rule
    convert h using 1
    norm_num
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ => 2 * x * Real.exp (x ^ 2)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  norm_num


/- ========== 7. CONTRACTIONS AND FIXED POINTS ==========

   f is a contraction if it brings all points closer together, by a factor
   K < 1. Banach: then f has exactly one fixed point, and repeating
   x = f(x) finds it from ANY starting point. Many numerical methods are
   this loop. Also, the theorem is how one shows that differential equations
   have solutions.

   `MetricSpace X`: X has a distance, `dist x y`.
   `CompleteSpace X`: X has no gaps, as ℝ does but ℚ does not.
-/
-- At most one fixed point: we prove this ourselves.
theorem fixed_point_unique {X : Type} [MetricSpace X] (f : X → X) (K : ℝ)
    (hK : K < 1) (hf : ∀ x y, dist (f x) (f y) ≤ K * dist x y)
    (x y : X) (hx : f x = x) (hy : f y = y) : x = y := by
  have h := hf x y
  rw [hx, hy] at h                 -- now h : dist x y ≤ K * dist x y
  have hnonneg : 0 ≤ dist x y := dist_nonneg
  have hzero : dist x y = 0 := by nlinarith
  exact dist_eq_zero.mp hzero

-- At least one, and the loop converges to it: [library].
-- `f^[n] x₀` is f applied n times to x₀.
theorem banach {X : Type} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (f : X → X) (K : NNReal) (hf : ContractingWith K f) (x₀ : X) :
    ∃ p, f p = p ∧ Filter.Tendsto (fun n => f^[n] x₀) Filter.atTop (𝓝 p) :=
  ⟨hf.fixedPoint, hf.fixedPoint_isFixedPt, hf.tendsto_iterate_fixedPoint x₀⟩


/- ========== 8. COMPLEX NUMBERS ==========

   ℂ is the type of complex numbers, and Complex.I is i.
-/
-- Euler's identity joins e, i, π, 1 and 0.
theorem euler : Complex.exp (Real.pi * Complex.I) + 1 = 0 := by
  rw [Complex.exp_pi_mul_I]
  ring

-- [library] The fundamental theorem of algebra: every polynomial that is not
-- a constant has a complex root.
theorem exists_complex_root (p : Polynomial ℂ) (hp : 0 < p.degree) :
    ∃ z, p.IsRoot z :=
  Complex.exists_root hp

-- It is false over ℝ: x² + 1 has no real root.
theorem no_real_root : ¬ ∃ x : ℝ, x ^ 2 + 1 = 0 := by
  intro ⟨x, hx⟩
  nlinarith [sq_nonneg x]


/- ========== 9. THE FIRST ISOMORPHISM THEOREM ==========

   For a homomorphism f : G → H, call two elements of G "the same" if f sends
   them to the same place. The result, G ⧸ ker f, is a copy of the image of f.

   `A ≃* B` is the type of isomorphisms. It is data (a function with an
   inverse), not a claim, so we write `def` and not `theorem`. `noncomputable`
   says that Lean cannot run it as a program, as it uses the axiom of choice.
-/
noncomputable def firstIsomorphism {G H : Type} [Group G] [Group H]
    (f : G →* H) : G ⧸ f.ker ≃* f.range :=
  QuotientGroup.quotientKerEquivRange f          -- [library]

-- Using it: for finite groups, |G| = |image of f| * |kernel of f|.
-- Compare rank-nullity in section 2: it is the same idea.
theorem card_eq_range_mul_ker {G H : Type} [Group G] [Group H] (f : G →* H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker]
  rw [Nat.card_congr (firstIsomorphism f).toEquiv]


/- ========== CHECK WHAT WE ASSUMED ========== -/

#print axioms not_sum_two_squares
#print axioms exists_nonzero_in_kernel
#print axioms cauchy_schwarz
#print axioms sin_sq_add_cos_sq'
#print axioms integral_example
#print axioms card_eq_range_mul_ker


/- ========== YOUR TURN ==========

   Remove the `--` and replace each `sorry` with a proof.
   Hints: 1: `decide`, as in squares_mod_four.
          2: use constant_of_deriv_zero on the function  fun t => f t - g t.
             `deriv_fun_sub` gives the derivative of a difference.
          3: the same shape as integral_example, or try `simp`.
-/
-- theorem ex1 : ∀ x : ZMod 8, x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 := by sorry
-- theorem ex2 (f g : ℝ → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
--     (h : ∀ x, deriv f x = deriv g x) (x y : ℝ) : f x - g x = f y - g y := by sorry
-- theorem ex3 : ∫ x in (0 : ℝ)..Real.pi, Real.sin x = 2 := by sorry

end Lesson6
