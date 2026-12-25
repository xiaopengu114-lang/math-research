import A064107
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

/- For a unified upstream checkout only. Replace the local ExpInput.lean with
   the second import above before rebuilding A064107.lean. This file shows the
   two closed proof terms that join.cjs constructs at the Lean export level. -/
open OMA.S_oeis_a064107
open OAI.NumberTheory.Transcendence.Exponential

theorem A064107.solution : ¬ expansion.Terminates ∧
    ¬ ∃ N d : ℕ, 0 < d ∧ ∀ n ≥ N, quotient (n + d) = quotient n :=
  A064107.solution_of_expOverLog ExpOverLog.assembled

theorem A064107.transcendence : Transcendental ℚ (Real.exp (Real.exp 1)) :=
  A064107.tower_of_expOverLog ExpOverLog.assembled

#print axioms A064107.solution
#print axioms A064107.transcendence
