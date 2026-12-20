/-
  My third Lean 4 program: advanced theorems.
  Read Hello.lean and Theorems.lean first.

  Check it with:   lean Advanced.lean

  What is inside:
    1. Reversing a list twice           (helper lemmas)
    2. Mirroring a binary tree          (your own data types)
    3. A tiny compiler is correct       (generalizing a claim)
    4. Insertion sort really sorts      (full program correctness)
    5. Cantor's theorem                 (some infinities are bigger)
    6. Classical logic                  (proof by contradiction, axioms)
    7. There are infinitely many primes (everything together)

  Do not expect to follow every line at once. Put the cursor inside a proof in
  VS Code, and watch the goal change in the InfoView.
-/


/- ========== 1. HELPER LEMMAS: REVERSING A LIST ==========

   `{α : Type}` is like `template <typename T>` in C++. The curly braces mean
   that Lean works out α by itself, as C++ deduces template arguments.

   A list is either  []  (empty)  or  x :: xs  (first element x, then the rest).
   So induction on lists has two cases: nil and cons.
-/
def rev {α : Type} : List α → List α
  | []      => []
  | x :: xs => rev xs ++ [x]

/- Our target is  rev (rev xs) = xs.  Tried directly, the proof gets stuck: we
   need to know what rev does to `++`. So we prove that first, as a helper,
   just as you would pull a helper function out of a big function.

   `simp [rev, ih]` means: simplify, also using the definition of rev and ih.
-/
theorem rev_append {α : Type} (xs ys : List α) :
    rev (xs ++ ys) = rev ys ++ rev xs := by
  induction xs with
  | nil => simp [rev]
  | cons x xs ih => simp [rev, ih]

theorem rev_rev {α : Type} (xs : List α) : rev (rev xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [rev, rev_append, ih]


/- ========== 2. YOUR OWN DATA TYPES: BINARY TREES ==========

   `inductive` defines a type by listing every way to build a value.
   In C++ this would be a node struct with two child pointers, where a null
   pointer plays the role of `leaf`. Here there are no pointers and no nulls.

   Every inductive type comes with its own induction principle. For trees:
     leaf:  prove the claim for a leaf;
     node:  assume it for both subtrees (ihl and ihr), prove it for the node.
-/
inductive Tree (α : Type) where
  | leaf : Tree α
  | node (left : Tree α) (value : α) (right : Tree α) : Tree α

-- Swap left and right everywhere (the famous "invert a binary tree").
def Tree.mirror {α : Type} : Tree α → Tree α
  | leaf       => leaf
  | node l v r => node r.mirror v l.mirror

def Tree.size {α : Type} : Tree α → Nat
  | leaf       => 0
  | node l _ r => l.size + 1 + r.size

theorem mirror_mirror {α : Type} (t : Tree α) : t.mirror.mirror = t := by
  induction t with
  | leaf => rfl
  | node l v r ihl ihr => simp [Tree.mirror, ihl, ihr]

theorem size_mirror {α : Type} (t : Tree α) : t.mirror.size = t.size := by
  induction t with
  | leaf => rfl
  | node l v r ihl ihr =>
    simp only [Tree.mirror, Tree.size, ihl, ihr]
    omega


/- ========== 3. A TINY COMPILER, PROVED CORRECT ==========

   We have arithmetic expressions, and a stack machine like a simple CPU.
     eval     computes an expression directly (an interpreter)
     compile  translates an expression into machine instructions
     run      executes the instructions on a stack
   Claim: running the compiled code gives the same answer as eval, for EVERY
   expression. Real verified compilers, such as CompCert for C, prove a much
   bigger version of this idea.
-/
inductive Expr where
  | num (n : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)

inductive Instr where
  | push (n : Nat)
  | add
  | mul

def eval : Expr → Nat
  | .num n   => n
  | .add a b => eval a + eval b
  | .mul a b => eval a * eval b

def compile : Expr → List Instr
  | .num n   => [.push n]
  | .add a b => compile a ++ compile b ++ [.add]
  | .mul a b => compile a ++ compile b ++ [.mul]

-- The stack is a list whose first element is the top.
-- The last case (too few values on the stack) stops with an empty stack.
def run : List Instr → List Nat → List Nat
  | [],              stack           => stack
  | .push n :: rest, stack           => run rest (n :: stack)
  | .add :: rest,    y :: x :: stack => run rest ((x + y) :: stack)
  | .mul :: rest,    y :: x :: stack => run rest ((x * y) :: stack)
  | _,               _               => []

/- The trick: the claim we want, run (compile e) [] = [eval e], is too weak for
   induction, because in the middle of a run the stack is not empty and more
   instructions follow. So we prove something STRONGER, for any remaining
   instructions and any stack. Strangely, the stronger claim is easier to
   prove, because the induction hypothesis is stronger too.

   `generalizing rest stack` makes ih hold for every rest and stack.
-/
theorem run_compile (e : Expr) (rest : List Instr) (stack : List Nat) :
    run (compile e ++ rest) stack = run rest (eval e :: stack) := by
  induction e generalizing rest stack with
  | num n => simp [compile, eval, run]
  | add a b iha ihb => simp [compile, eval, run, iha, ihb]
  | mul a b iha ihb => simp [compile, eval, run, iha, ihb]

theorem compiler_correct (e : Expr) : run (compile e) [] = [eval e] := by
  have h := run_compile e [] []
  simpa [run] using h      -- simplify h and the goal; then they match


/- ========== 4. INSERTION SORT REALLY SORTS ==========

   What does "sort is correct" mean? Two things:
     (a) the output is in order;
     (b) the output has the same elements as the input, with the same counts.
   Forgetting (b) is a classic mistake: a function that always returns []
   satisfies (a)!

   From Lean's library:
     List.Perm xs ys            ys is a rearrangement of xs
     List.Pairwise (· ≤ ·) xs   each element is ≤ every later element
     (· ≤ ·)                    short for  fun a b => a ≤ b
-/
def insertSorted (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def insertionSort : List Nat → List Nat
  | []      => []
  | x :: xs => insertSorted x (insertionSort xs)

-- Inserting x gives a rearrangement of x :: ys.
theorem insertSorted_perm (x : Nat) (ys : List Nat) :
    List.Perm (insertSorted x ys) (x :: ys) := by
  induction ys with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertSorted
    split
    · exact List.Perm.refl _
    · -- y :: insertSorted x ys  ~  y :: x :: ys  ~  x :: y :: ys
      exact (ih.cons y).trans (List.Perm.swap x y ys)

-- Inserting into a list that is in order keeps it in order.
theorem insertSorted_sorted (x : Nat) (ys : List Nat)
    (h : List.Pairwise (· ≤ ·) ys) :
    List.Pairwise (· ≤ ·) (insertSorted x ys) := by
  induction ys with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    -- h splits into: y ≤ everything in ys, and ys is in order.
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    unfold insertSorted
    split
    · -- Case x ≤ y: x goes first.
      rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      cases List.mem_cons.mp hz with
      | inl hzy => omega
      | inr hzys =>
        have := hy z hzys
        omega
    · -- Case y < x: y stays first, and x goes somewhere later.
      rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      -- z is in the new list, so z is x or z was already in ys.
      cases List.mem_cons.mp ((insertSorted_perm x ys).mem_iff.mp hz) with
      | inl hzx => omega
      | inr hzys => exact hy z hzys

-- (a) The output is in order.
theorem insertionSort_sorted (xs : List Nat) :
    List.Pairwise (· ≤ ·) (insertionSort xs) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertSorted_sorted x _ ih

-- (b) The output is a rearrangement of the input.
theorem insertionSort_perm (xs : List Nat) :
    List.Perm (insertionSort xs) xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertSorted_perm x _).trans (ih.cons x)


/- ========== 5. CANTOR'S THEOREM ==========

   A property of things in α is a function  α → Prop, and describes a subset
   of α. Cantor: no function f from α to subsets of α can reach every subset.
   For α = Nat, this says there are more sets of numbers than numbers, even
   though both are infinite.

   The idea: look at D = "all x that are NOT in their own set f x".
   If D = f a for some a, ask: is a in D?  By definition, a is in D exactly
   when a is not in f a, which is D. Contradiction!
   It is the same trick as the proof that the halting problem is unsolvable.
-/
theorem cantor {α : Type} (f : α → (α → Prop)) :
    ¬ ∀ S : α → Prop, ∃ a, f a = S := by
  intro h
  obtain ⟨a, ha⟩ := h (fun x => ¬ f x x)
  -- Apply both sides of ha to a: "a is in f a" equals "a is not in f a".
  have key : f a a = ¬ f a a := congrFun ha a
  have not_in : ¬ f a a := by
    intro hin
    have hout := hin
    rw [key] at hout
    exact hout hin
  have is_in : f a a := by
    rw [key]
    exact not_in
  exact not_in is_in


/- ========== 6. CLASSICAL LOGIC ==========

   In Lean, a proof of P ∨ Q normally says WHICH side is true. So "P or not P"
   for an unknown P cannot be proved from the basic rules alone. Ordinary
   mathematics accepts it, and Lean provides it as `Classical.em`, which is
   derived from a few standard axioms.

   Classical.byContradiction: to prove P, assume ¬P and reach a contradiction.
-/
theorem not_not_elim (P : Prop) (h : ¬¬P) : P := by
  cases Classical.em P with
  | inl hp  => exact hp
  | inr hnp => exact absurd hnp h

-- If not everything satisfies P, then something fails P.
theorem exists_counterexample {α : Type} (P : α → Prop) (h : ¬ ∀ x, P x) :
    ∃ x, ¬ P x := by
  apply Classical.byContradiction
  intro none_fail
  apply h
  intro x
  apply Classical.byContradiction
  intro hx
  exact none_fail ⟨x, hx⟩


/- ========== 7. THERE ARE INFINITELY MANY PRIMES ==========

   Euclid's proof, about 2300 years old. Given any n, we find a prime bigger
   than n:
     * Let N = n! + 1. Some prime p divides N.
     * If p ≤ n, then p divides n! too, so p divides N - n! = 1. Impossible.
     * So p > n.

   `d ∣ n` means "d divides n", like n % d == 0.
   Type it as \mid or \| in VS Code: it is not the keyboard character |.
-/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

-- Every d from 1 to n divides n!.
theorem dvd_fact (d n : Nat) (h1 : 1 ≤ d) (h2 : d ≤ n) : d ∣ fact n := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold fact
    by_cases h : d = k + 1
    · rw [h]
      exact Nat.dvd_mul_right (k + 1) (fact k)
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) (k + 1)

/- Every n ≥ 2 has a prime factor.
   This uses STRONG induction: we may assume the claim for ALL smaller numbers,
   not just n - 1. If n is prime, we are done. If not, it has a smaller divisor
   d, and d has a prime factor, which also divides n.
-/
theorem exists_prime_factor (n : Nat) (h : 2 ≤ n) :
    ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : IsPrime n
    · exact ⟨n, hn, Nat.dvd_refl n⟩
    · -- n is not prime, so it has a divisor other than 1 and n.
      have hd : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro none
        apply hn
        refine ⟨h, ?_⟩
        intro d hdn
        apply Classical.byContradiction
        intro hne
        exact none ⟨d, hdn, fun e => hne (Or.inl e), fun e => hne (Or.inr e)⟩
      obtain ⟨d, hdn, hd1, hd2⟩ := hd
      have hle : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩

theorem infinitely_many_primes (n : Nat) : ∃ p, n < p ∧ IsPrime p := by
  have hpos := fact_pos n
  obtain ⟨p, hp, hdvd⟩ := exists_prime_factor (fact n + 1) (by omega)
  refine ⟨p, ?_, hp⟩
  apply Classical.byContradiction
  intro hnot
  have hp2 : 2 ≤ p := hp.left
  have h1 : p ∣ fact n := dvd_fact p n (by omega) (by omega)
  have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hdvd
  have h3 : p ≤ 1 := Nat.le_of_dvd (by decide) h2
  omega


/- ========== TRY IT, AND CHECK WHAT WE ASSUMED ==========

   `#print axioms` lists what a proof rests on. The names you may see,
   propext, Classical.choice and Quot.sound, are Lean's three standard axioms.
   What matters is that `sorryAx` is NOT listed: nothing was left unfinished.
-/
#eval rev [1, 2, 3]                                          -- [3, 2, 1]
#eval insertionSort [5, 2, 9, 2, 1]                          -- [1, 2, 2, 5, 9]
#eval run (compile (.add (.num 2) (.mul (.num 3) (.num 4)))) []      -- [14]

#print axioms cantor
#print axioms compiler_correct
#print axioms insertionSort_sorted
#print axioms infinitely_many_primes


/- ========== YOUR TURN ==========

   Remove the `--` and replace each `sorry` with a proof.
   Hints: 1 and 2 are inductions, like rev_append and size_mirror.
          3 follows from insertionSort_perm: look up List.Perm.length_eq.
-/
-- theorem ex1 {α : Type} (xs : List α) : (rev xs).length = xs.length := by sorry
-- theorem ex2 (n : Nat) : n ≤ fact n := by sorry   -- harder: also use fact_pos
-- theorem ex3 (xs : List Nat) : (insertionSort xs).length = xs.length := by sorry
