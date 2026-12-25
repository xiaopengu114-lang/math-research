import R1Analytic

/-!
Compatibility check for the three propositions proposed by @para1lel in
lefttosolve2/open-math-agents#256383, head b29d67a09ba43fa700f3e016d92cdf0324df110b.
The declarations of H1, H2 and H3 below are the text of that proposal.
This standalone test imports neither the open challenge nor any proof of it.
-/

namespace OMA.R_mo_311485_R1

open Polynomial
open scoped BigOperators

/-- Subtracting the harmonic term makes the contribution of a fixed pole summable. -/
def H1 : Prop :=
  ∀ z c : ℂ, Summable fun n : ℕ =>
    (c * (1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1))).re

/-- Partial fractions at simple roots, with the harmonic terms canceling in the root sum. -/
def H2 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    let p := f.map (Int.castRingHom ℂ)
    ∀ n : ℕ, 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ) =
      ∑ z ∈ p.roots.toFinset,
        ((p.derivative.eval z)⁻¹ * (1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1))).re

/-- Irrationality of the weighted digamma values, using the subtracted series
    for `ψ(1) - ψ(1 - z)` (DLMF 5.7.6). -/
def H3 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    let p := f.map (Int.castRingHom ℂ)
    Irrational (∑ z ∈ p.roots.toFinset, ∑' n : ℕ,
      ((p.derivative.eval z)⁻¹ * (1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1))).re)

theorem analytic_step_one : H1 := MO311485.ReductionR1.summable_regularized

theorem analytic_step_two : H2 := MO311485.ReductionR1.partial_fractions

theorem arithmetic_step_iff :
    H3 ↔ (∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
      Irrational (∑' n : ℕ, 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ))) :=
  MO311485.ReductionR1.arithmetic_iff

end OMA.R_mo_311485_R1

#print axioms MO311485.ReductionR1.summable_regularized
#print axioms MO311485.ReductionR1.derivative_weight
#print axioms MO311485.ReductionR1.partial_fractions
#print axioms MO311485.ReductionR1.digamma_eq
#print axioms OMA.R_mo_311485_R1.analytic_step_one
#print axioms OMA.R_mo_311485_R1.analytic_step_two
#print axioms OMA.R_mo_311485_R1.arithmetic_step_iff
