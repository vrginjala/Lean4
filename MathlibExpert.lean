/-
  My seventh Lean 4 program: graduate-level mathematics with Mathlib.
  Read WithMathlib.lean and MathlibAdvanced.lean first.

  Check it with:   lake env lean MathlibExpert.lean

  What is inside:
    1. Infinity             (a transcendental number exists, by counting)
    2. Measure theory       (the rationals have length zero)
    3. Topology             (Brouwer's fixed point theorem in dimension 1)
    4. Complex analysis     (Liouville's theorem)
    5. Functional analysis  (Hilbert spaces, Riesz, Banach-Steinhaus)
    6. Finite groups        (Cauchy, Sylow, groups of prime order)
    7. Commutative algebra  (ideals, Hilbert's basis theorem)
    8. Analytic number theory (Dirichlet's theorem, the Basel problem)
    9. Category theory      (functors, the Yoneda lemma)

  This is the material of several university courses, so treat it as a tour.
  As before, [library] marks a famous theorem that we take from Mathlib. The
  pattern in most sections is: state a big theorem, then USE it in a proof.
-/
import Mathlib

open Set
open scoped Topology ENNReal

namespace Lesson7


/- ========== 1. INFINITY: COUNTING WITHOUT NUMBERS ==========

   A set is COUNTABLE if its elements can be put in a list: 0th, 1st, 2nd, ...
   The rationals are countable. The reals are not (Cantor, as in Advanced.lean).

   A real number is ALGEBRAIC if it is a root of a nonzero polynomial with
   rational coefficients, like √2 for x² - 2. Otherwise it is TRANSCENDENTAL,
   like π. Showing that one given number is transcendental is very hard. But:
   there are only countably many polynomials, so only countably many algebraic
   numbers. The reals are uncountable, so transcendental numbers must exist!
-/
theorem exists_transcendental : ∃ x : ℝ, Transcendental ℚ x := by
  by_contra hnone
  -- Then every real number is algebraic...
  have hall : {x : ℝ | IsAlgebraic ℚ x} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    by_contra hx
    exact hnone ⟨x, hx⟩
  -- ...so ℝ is countable, which is false.
  have hcount : {x : ℝ | IsAlgebraic ℚ x}.Countable := Algebraic.countable ℚ ℝ
  rw [hall] at hcount
  exact not_countable_univ hcount

-- [library] Schröder-Bernstein: if A fits inside B, and B fits inside A, then
-- A and B have the same size. Obvious for finite sets, but not for infinite.
theorem schroeder_bernstein {A B : Type} (f : A → B) (g : B → A)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : A → B, Function.Bijective h :=
  Function.Embedding.schroeder_bernstein hf hg


/- ========== 2. MEASURE THEORY: THE SIZE OF A SET ==========

   `MeasureTheory.volume s` is the length of a set s of real numbers. It works
   for very complicated sets, not just intervals. Its values are in ℝ≥0∞: the
   numbers from 0 up to and including infinity.

   It is also the foundation of probability: a probability is a measure for
   which the whole space has size 1.
-/
-- The rationals are everywhere on the line, and yet their total length is 0.
theorem rationals_length_zero :
    MeasureTheory.volume (range ((↑) : ℚ → ℝ)) = 0 :=
  (countable_range _).measure_zero _

-- So every interval contains an irrational number. Otherwise the interval
-- would be inside the rationals, and have length 0, but its length is b - a.
theorem exists_irrational_between (a b : ℝ) (hab : a < b) :
    ∃ x, a < x ∧ x < b ∧ Irrational x := by
  by_contra hnone
  have hsub : Ioo a b ⊆ range ((↑) : ℚ → ℝ) := by
    intro x ⟨hax, hxb⟩
    by_contra hx
    exact hnone ⟨x, hax, hxb, hx⟩
  have hzero : MeasureTheory.volume (Ioo a b) = 0 :=
    MeasureTheory.measure_mono_null hsub rationals_length_zero
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
  linarith

-- [library] Borel-Cantelli: if the sizes of s₀, s₁, s₂, ... have a finite sum,
-- then almost no point lies in infinitely many of the sets.
theorem borel_cantelli {X : Type} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (s : ℕ → Set X) (h : ∑' n, μ (s n) ≠ ∞) :
    ∀ᵐ x ∂μ, ∀ᶠ n in Filter.atTop, x ∉ s n :=
  MeasureTheory.ae_eventually_notMem h


/- ========== 3. TOPOLOGY: A FIXED POINT IN DIMENSION 1 ==========

   Take a rubber band lying on [0, 1]. Stretch, squeeze or fold it, without
   tearing, so that it still lies inside [0, 1]. Some point is exactly where
   it started. (Brouwer proved this in every dimension.)

   Proof: look at g x = f x - x. At 0 it is ≥ 0, and at 1 it is ≤ 0, so by the
   intermediate value theorem it is 0 somewhere. There, f x = x.
-/
theorem brouwer_one (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (hmaps : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, f x = x := by
  have hg : ContinuousOn (fun x => f x - x) (Icc 0 1) := hf.sub continuousOn_id
  have h0 := hmaps 0 (by norm_num)
  have h1 := hmaps 1 (by norm_num)
  have hmem : (0 : ℝ) ∈ Icc (f 1 - 1) (f 0 - 0) :=
    ⟨by linarith [h1.2], by linarith [h0.1]⟩
  obtain ⟨x, hx, hgx⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg hmem
  have hgx' : f x - x = 0 := hgx
  exact ⟨x, hx, by linarith⟩

-- A continuous image of a compact set is compact. We prove it from the
-- definition with open covers: every open cover has a finite subcover.
-- Idea: pull the cover back along f, pick finitely many, and push forward.
theorem compact_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {K : Set X} (hK : IsCompact K) :
    IsCompact (f '' K) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hopen hcover
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i => f ⁻¹' U i)
    (fun i => (hopen i).preimage hf)
    (by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_image_of_mem f hx))
      exact mem_iUnion.mpr ⟨i, hi⟩)
  refine ⟨t, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have := ht hx
  simp only [mem_iUnion, mem_preimage] at this ⊢
  exact this


/- ========== 4. COMPLEX ANALYSIS: LIOUVILLE'S THEOREM ==========

   A function ℂ → ℂ with a derivative everywhere is called ENTIRE. These
   functions are astonishingly rigid. Over ℝ, sin is differentiable and stays
   between -1 and 1. Over ℂ nothing like that can happen:

   [library] Liouville: a bounded entire function is constant.
-/
theorem liouville (f : ℂ → ℂ) (hf : Differentiable ℂ f) (C : ℝ)
    (hC : ∀ z, ‖f z‖ ≤ C) (z w : ℂ) : f z = f w := by
  apply hf.apply_eq_apply_of_bounded
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact hC u

-- Using it: an entire function that stays away from 0 is constant too.
-- The trick is that 1 / f is then entire and bounded.
theorem constant_of_norm_ge_one (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h1 : ∀ z, 1 ≤ ‖f z‖) (z w : ℂ) : f z = f w := by
  have hne : ∀ u, f u ≠ 0 := by
    intro u hu
    have := h1 u
    rw [hu, norm_zero] at this
    linarith
  have hinv : (f z)⁻¹ = (f w)⁻¹ := by
    apply liouville (fun u => (f u)⁻¹) (fun u => (hf u).inv (hne u)) 1
    intro u
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (h1 u)
  exact inv_injective hinv


/- ========== 5. FUNCTIONAL ANALYSIS: INFINITE DIMENSIONS ==========

   A HILBERT SPACE is a vector space with an inner product (so it has lengths
   and angles) and no gaps. It may have infinitely many dimensions. Quantum
   mechanics takes place in one.

   `inner ℝ x y` is the inner product, the "dot product" of x and y.
-/
section Hilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Pythagoras, in any number of dimensions, even infinitely many.
theorem pythagoras (x y : H) (h : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, h]
  ring

-- The parallelogram law: the squares of the two diagonals add up to the
-- squares of the four sides.
theorem parallelogram (x y : H) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

-- If y has the same inner product as x with every vector, then y = x.
-- The trick: test with the vector x - y itself.
theorem ext_of_inner (x y : H) (h : ∀ v, inner ℝ x v = inner ℝ y v) :
    x = y := by
  have hself : inner ℝ (x - y) (x - y) = 0 := by
    rw [inner_sub_left, h, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

-- [library] Riesz: every continuous linear function φ : H → ℝ is "take the
-- inner product with x", for some fixed x. By ext_of_inner, x is unique.
theorem riesz [CompleteSpace H] (φ : H →L[ℝ] ℝ) :
    ∃! x : H, ∀ v, φ v = inner ℝ x v := by
  refine ⟨(InnerProductSpace.toDual ℝ H).symm φ, ?_, ?_⟩
  · intro v
    exact (InnerProductSpace.toDual_symm_apply).symm
  · intro y hy
    apply ext_of_inner
    intro v
    rw [← hy v]
    exact (InnerProductSpace.toDual_symm_apply).symm

end Hilbert

-- [library] Banach-Steinhaus (uniform boundedness): if a family of continuous
-- linear maps is bounded at each point separately, then one single bound
-- works for all of them.
theorem banach_steinhaus' {E F ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ι → E →L[ℝ] F) (h : ∀ x, ∃ C, ∀ i, ‖T i x‖ ≤ C) :
    ∃ C, ∀ i, ‖T i‖ ≤ C :=
  banach_steinhaus h


/- ========== 6. FINITE GROUPS ==========

   Lagrange: the order of an element divides the size of the group. The order
   of a is the smallest n > 0 with aⁿ = 1.

   Is the converse true: if d divides the size, is there an element of order d?
   Not in general, but Cauchy showed that it is true when d is prime.
-/
-- [library] Cauchy's theorem.
theorem cauchy {G : Type} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (h : p ∣ Nat.card G) : ∃ a : G, orderOf a = p :=
  exists_prime_orderOf_dvd_card' p h

-- [library] The first Sylow theorem: it works for powers of primes as well,
-- if we ask for a subgroup instead of an element.
theorem sylow_first {G : Type} [Group G] [Finite G] (p n : ℕ) [Fact p.Prime]
    (h : p ^ n ∣ Nat.card G) : ∃ K : Subgroup G, Nat.card K = p ^ n :=
  Sylow.exists_subgroup_card_pow_prime p h

-- In a group of prime size, every element except 1 has order p. Its powers
-- therefore fill the whole group.
theorem order_in_prime_group {G : Type} [Group G] {p : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p) (a : G) (ha : a ≠ 1) : orderOf a = p := by
  have hdvd : orderOf a ∣ p := hG ▸ orderOf_dvd_natCard a
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
  · exact absurd (orderOf_eq_one_iff.mp h1) ha
  · exact h1

-- If a and b commute and have orders 3 and 5, then ab has order 15. So a
-- commutative group with 15 elements has an element that generates it all.
theorem comm_group_15 {G : Type} [CommGroup G] (hG : Nat.card G = 15) :
    ∃ g : G, orderOf g = Nat.card G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨a, ha⟩ := cauchy (G := G) 3 (by rw [hG]; norm_num)
  obtain ⟨b, hb⟩ := cauchy (G := G) 5 (by rw [hG]; norm_num)
  refine ⟨a * b, ?_⟩
  have hco : (orderOf a).Coprime (orderOf b) := by
    rw [ha, hb]
    norm_num
  rw [(Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime hco, ha, hb, hG]


/- ========== 7. COMMUTATIVE ALGEBRA: IDEALS ==========

   An IDEAL I of a ring R is closed under +, and under multiplication by ANY
   element of R. In ℤ, the ideals are the multiples of a fixed number.

     I is PRIME if      x * y ∈ I  implies  x ∈ I or y ∈ I   (like 7ℤ, not 6ℤ)
     I is MAXIMAL if    there is no ideal strictly between I and R
-/
-- Every maximal ideal is prime.
-- If x ∉ M, then M and x together give everything, so 1 = r * x + m for some
-- r in R and m in M. Multiply by y:  y = r * (x * y) + m * y, which is in M.
theorem maximal_is_prime {R : Type} [CommRing R] (M : Ideal R)
    (hM : M.IsMaximal) (x y : R) (hxy : x * y ∈ M) : x ∈ M ∨ y ∈ M := by
  by_cases hx : x ∈ M
  · exact Or.inl hx
  · right
    obtain ⟨r, m, hm, h1⟩ := hM.exists_inv hx
    have hy : y = r * (x * y) + m * y := by
      calc y = (r * x + m) * y := by rw [h1, one_mul]
        _ = r * (x * y) + m * y := by ring
    rw [hy]
    exact M.add_mem (M.mul_mem_left r hxy) (M.mul_mem_right y hm)

/- [library] Hilbert's basis theorem. A ring is NOETHERIAN if every ideal is
   generated by finitely many elements. If R is, then so is the ring of
   polynomials R[x]. Mathlib has it as a type class instance, so Lean can
   find the proof by itself: that is what `inferInstance` asks for. -/
theorem hilbert_basis {R : Type} [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing (Polynomial R) :=
  inferInstance

-- Polynomials with integer coefficients in two variables (a polynomial in y
-- whose coefficients are polynomials in x): Lean applies the theorem twice.
example : IsNoetherianRing (Polynomial (Polynomial ℤ)) :=
  inferInstance


/- ========== 8. ANALYTIC NUMBER THEORY ==========

   [library] Dirichlet (1837): if a and q have no common factor, there are
   infinitely many primes p with p % q = a % q. All known proofs of the general
   case are deep, and the usual one uses complex analysis.
-/
theorem dirichlet (n q a : ℕ) (hq : q ≠ 0) (h : a.Coprime q) :
    ∃ p, n < p ∧ p.Prime ∧ p ≡ a [MOD q] := by
  obtain ⟨p, hp, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq n hq h
  exact ⟨p, hp, hprime, hmod⟩

-- Using it: infinitely many primes end in the digit 7.
theorem primes_ending_in_seven (n : ℕ) :
    ∃ p, n < p ∧ p.Prime ∧ p % 10 = 7 := by
  obtain ⟨p, hp, hprime, hmod⟩ := dirichlet n 10 7 (by norm_num) (by norm_num)
  exact ⟨p, hp, hprime, hmod⟩

-- [library] The Basel problem, solved by Euler in 1734:
--   1 + 1/4 + 1/9 + 1/16 + ... = π² / 6
-- (Lean's sum starts at n = 0, but 1 / 0 is defined as 0, so that term is 0.)
theorem basel : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) :=
  hasSum_zeta_two

-- Using it: no matter how many terms you add, you never pass π² / 6.
theorem basel_partial (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / (n : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  apply sum_le_hasSum _ _ basel
  intro n _
  positivity


/- ========== 9. CATEGORY THEORY: THE MATHEMATICS OF MATHEMATICS ==========

   A CATEGORY has objects, and arrows between them that can be composed: sets
   and functions, groups and homomorphisms, spaces and continuous maps, or
   types and programs.

     X ⟶ Y    an arrow from X to Y          (type \hom)
     f ≫ g    first f, then g               (type \gg)
     𝟙 X      the identity arrow of X       (type \b1)
     C ⥤ D    a FUNCTOR: it maps objects to objects and arrows to arrows, and
              respects ≫ and 𝟙               (type \func)

   In C++, `std::vector` with `std::transform` behaves like a functor: from
   an arrow A → B you get an arrow vector<A> → vector<B>.
-/
section Categories

open CategoryTheory

universe u₁ u₂ v₁ v₂ v u

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

-- Functors preserve isomorphisms: if f and g undo each other, so do F f, F g.
theorem functor_preserves_inverse (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : f ≫ g = 𝟙 X) (h₂ : g ≫ f = 𝟙 Y) :
    F.map f ≫ F.map g = 𝟙 (F.obj X) ∧ F.map g ≫ F.map f = 𝟙 (F.obj Y) := by
  constructor
  · rw [← F.map_comp, h₁, F.map_id]
  · rw [← F.map_comp, h₂, F.map_id]

-- An arrow has at most one inverse. (Compare groups: the proof is the same.)
theorem inverse_unique {X Y : C} (f : X ⟶ Y) (g h : Y ⟶ X)
    (hg : g ≫ f = 𝟙 Y) (hh : f ≫ h = 𝟙 X) : g = h := by
  calc g = g ≫ 𝟙 X    := (Category.comp_id g).symm
    _ = g ≫ (f ≫ h)   := by rw [hh]
    _ = (g ≫ f) ≫ h   := (Category.assoc g f h).symm
    _ = 𝟙 Y ≫ h       := by rw [hg]
    _ = h             := Category.id_comp h

/- [library] The Yoneda lemma. `yoneda.obj X` sends each object Y to the set of
   arrows Y ⟶ X. Yoneda: the natural maps from it to a functor F match exactly
   the elements of F X.
   The slogan: an object is completely determined by the arrows into it.

   `A ≃ B` is a one-to-one correspondence. It is data, so we write `def`. -/
def yonedaLemma {C : Type u} [Category.{v} C] (X : C) (F : Cᵒᵖ ⥤ Type v) :
    (yoneda.obj X ⟶ F) ≃ F.obj (Opposite.op X) :=
  yonedaEquiv

end Categories


/- ========== CHECK WHAT WE ASSUMED ==========

   Even Dirichlet's theorem, with everything it rests on, comes down to Lean's
   three standard axioms.
-/
#print axioms exists_transcendental
#print axioms exists_irrational_between
#print axioms constant_of_norm_ge_one
#print axioms comm_group_15
#print axioms maximal_is_prime
#print axioms primes_ending_in_seven
#print axioms inverse_unique


/- ========== YOUR TURN ==========

   Remove the `--` and replace each `sorry` with a proof.
   Hints: 1: use dirichlet, as in primes_ending_in_seven.
          2: expand both squares, as in parallelogram, then use h.
          3: use constant_of_norm_ge_one on the function  fun z => f z / c.
             (c : ℂ) is the real number c seen as a complex number.
-/
-- theorem ex1 (n : ℕ) : ∃ p, n < p ∧ p.Prime ∧ p % 4 = 1 := by sorry
-- theorem ex2 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : H)
--     (h : ‖x + y‖ = ‖x - y‖) : inner ℝ x y = 0 := by sorry
-- theorem ex3 (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℝ) (hc : 0 < c)
--     (h : ∀ z, c ≤ ‖f z‖) (z w : ℂ) : f z = f w := by sorry

end Lesson7
