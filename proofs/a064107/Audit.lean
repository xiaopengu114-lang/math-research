import A064107

open OMA.S_oeis_a064107
open OAI.NumberTheory.Transcendence.Exponential

-- The goal below is copied verbatim from the official declaration.
example : ExpOverLog → (¬ expansion.Terminates ∧
    ¬ ∃ N d : ℕ, 0 < d ∧ ∀ n ≥ N, quotient (n + d) = quotient n) := A064107.solution_of_expOverLog

#print axioms A064107.solution_of_expOverLog
#print axioms A064107.no_return
#print axioms A064107.tower_of_expOverLog
