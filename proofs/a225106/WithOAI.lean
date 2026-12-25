import A225106
import OAI.NumberTheory.ABC.Main

/- Illustrative source for a unified checkout. This file has not been compiled in
that setup. The supplied proof terms were assembled and checked at export level. -/
open OMA.S_oeis_a225106

theorem A225106.abcSevenSixths : OMA.R_oeis_a225106_R1.H2 :=
  A225106.integerABC OAI.NumberTheory.ABC.abc.variants.lt_constant_mul

theorem A225106.fromOAI :
    {n : ℕ | IsA025475 n ∧ ∃ a b : ℕ, a ≠ b ∧ IsA025475 a ∧ IsA025475 b ∧ n = a+b}.Finite :=
  A225106.finite_of_abc OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
