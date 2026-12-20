# Mathematics in Lean: exercises

These are the exercise files of the online book *Mathematics in Lean* by Jeremy Avigad
and Patrick Massot: <https://leanprover-community.github.io/mathematics_in_lean/>

Copied on 20 December 2026 from
<https://github.com/leanprover-community/mathematics_in_lean> (commit cff0128).
The licence is in `LICENSE` (Apache 2.0).

## Using the files

- Start with `C02_Basics/S01_Calculating.lean`. Replace each `sorry` with a proof.
- Answers are in the `solutions` folder of each chapter.
- Work in a copy, for example `C02_Basics/My_S01.lean`, to keep the original clean.

## Changes from the original

The original uses Mathlib 4.34.0. These files were adjusted for Mathlib 4.37.1:

- C08 S03 (and solution): `.ofSetLike` takes one argument; `SetLike.le_def` is now
  `IsMemLE.le_iff_mem_imp_mem`.
- C09 S01: added `import Mathlib.GroupTheory.Perm.Closure`.
- C10 S03 (and solution): `End.mul_apply` is now `mul_apply_eq_comp`.
- C12 S02: `hasStrictFDerivAt` is now `hasStrictFDerivAt_fderiv`.
- C12 S02 (and solution): added `import Mathlib.Topology.Baire.CompleteMetrizable`.
- C13 S03 (and solution): added `import Mathlib.MeasureTheory.Integral.Prod`.
