/-
  My first Lean 4 program, explained for someone who knows Python / C / C++.

  Run it with:   lean --run Hello.lean

  Lean is two things in one:
    1. a compiled, statically typed functional language (like C++ in strictness,
       though types can often be inferred, as with `auto`);
    2. a proof checker: you state a mathematical fact, and the compiler
       checks your proof of it.

  Comments:  `--` is like `//` in C++ or `#` in Python.
             `/- ... -/` is like `/* ... */` in C.
-/


/- ========== 1. FUNCTIONS ==========

   Lean:    def greet (name : String) : String := ...
   C++:     std::string greet(std::string name) { return ...; }
   Python:  def greet(name: str) -> str: return ...

   * The type comes AFTER the name, as in Python type hints, but it is enforced.
   * `:=` means "is defined as".
   * There is no `return` here: the body is an expression, and its value is
     the result.
   * s!"...{name}..." is like Python's f"...{name}...".
-/
def greet (name : String) : String :=
  s!"Hello, {name}!"


/- ========== 2. RECURSION AND PATTERN MATCHING ==========

   `Nat` is a natural number: 0, 1, 2, ...  It has no maximum, like a Python
   int, so it never overflows the way a C `int` can.
   `Nat → Nat` is the type "function from Nat to Nat".

   Each `|` line is a case, like `match` in Python or `switch` in C:
     * if the input is 0, the answer is 1;
     * otherwise the input is n + 1 for some smaller n.

   Python equivalent:
     def factorial(m):
         return 1 if m == 0 else m * factorial(m - 1)

   Calls are written `factorial n`, not `factorial(n)`.

   Lean also checks that this recursion always stops. It can see that n is
   smaller than n + 1. Python and C++ would happily let you recurse forever.
-/
def factorial : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * factorial n


/- ========== 3. #eval: RUN SOMETHING NOW ==========

   `#eval` runs an expression while the file is being checked, like typing it
   at the Python prompt. VS Code shows the result beside the line.
-/
#eval greet "Lean"      -- "Hello, Lean!"
#eval factorial 5       -- 120


/- ========== 4. A FIRST PROOF, AND WHAT `rfl` MEANS ==========

   Read the line below as:
       example  :  factorial 5 = 120  :=  rfl
                   ^ the claim            ^ the proof

   Compare it with `def x : Nat := 5`, where 5 is a value of type Nat.
   A proof has the same shape: the CLAIM is the type, and the PROOF is a value
   of that type. So checking a proof is just type checking!

   `rfl` is short for "reflexivity": everything equals itself (a = a).
   Lean computes `factorial 5`, gets 120, and the claim becomes 120 = 120.
   So `rfl` means "both sides compute to the same thing".

   `example` is a theorem without a name, so you cannot refer to it later.

   The nearest C++ idea is   static_assert(factorial(5) == 120);
   Both are checked at compile time, before the program runs.
-/
example : factorial 5 = 120 := rfl


/- ========== 5. `theorem`: TRUE FOR EVERY INPUT ==========

   A `theorem` is a claim with a name and a proof. This one says:
       for EVERY natural number n, factorial n is greater than 0.

   A test such as `assert factorial(5) > 0` checks one input. No number of
   tests can cover all the infinitely many n. A proof does.

   `by` starts "tactic mode": instead of writing the proof value directly, you
   give Lean steps, and it builds the proof. What is left to prove at any
   moment is called the GOAL.

   The proof uses INDUCTION, which is like recursion for proofs:
     * zero:    prove it for 0.
     * succ k:  assume it is true for k, and prove it for k + 1.
   Like falling dominoes, together these cover every number.

   Step by step:
     | zero => decide
         Goal: 0 < factorial 0, which is 0 < 1.
         `decide` settles yes/no questions like this by computing the answer.

     | succ k ih => ...
         `ih` is the "induction hypothesis", what we may assume:
                0 < factorial k
         Goal:  0 < factorial (k + 1), which is 0 < (k + 1) * factorial k
         `Nat.succ_pos k` is a library theorem:  0 < k + 1
         `Nat.mul_pos`    is a library theorem:  if 0 < a and 0 < b,
                                                 then 0 < a * b
         `exact` says "this is exactly the proof of the goal".

   Notice that theorems are used like functions: Nat.mul_pos takes two proofs
   as arguments and returns a new proof.
-/
theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih


/- ========== 6. HOW DO WE KNOW IT IS PROVED? ==========

   If Lean reports NO ERROR on a theorem, and no `sorry` warning, it is proved.
   No output is good news. A small part of Lean called the "kernel" checks
   every finished proof, however it was produced.

   Try these to see failure (remove the `--`, then put it back):
-/

-- A false claim. Lean gives an error, because 120 is not 121:
-- example : factorial 5 = 121 := rfl

-- An unfinished proof. `sorry` means "trust me, I'll do it later", a bit like
-- `pass` or a TODO. Lean accepts it, but WARNS that it uses `sorry`:
-- theorem not_done (n : Nat) : n < factorial n + n := sorry

/- An error means "this proof does not work". It does not always mean that the
   claim is false: a true claim with a wrong proof is rejected too.

   `#check` shows what a theorem says.
   `#print axioms` shows what it assumes without proof. If `sorryAx` is
   listed, the proof is unfinished somewhere.
-/
#check factorial_pos
#print axioms factorial_pos


/- ========== 7. main: THE PROGRAM ITSELF ==========

   `main` is where the program starts, as in C and C++.
   `IO Unit` means "does input/output and returns nothing useful", roughly
   `void main()`. Lean marks side effects such as printing in the type, so
   `greet : String → String` cannot print anything.
   `do` lets you write steps one after another, as in Python or C.

   Theorems do nothing here. They were checked before main ever started.
-/
def main : IO Unit := do
  IO.println (greet "world")
  for n in [1, 2, 3, 4, 5] do
    IO.println s!"{n}! = {factorial n}"
