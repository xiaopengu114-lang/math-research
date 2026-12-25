import A000705
import OAI.NumberTheory.Transcendence.Exponential.FourExponentials

/- Optional link for an openai/math checkout. Compile A000705.lean with
   that checkout's Lean/Mathlib version first. This file requires the actual
   OAI implementation, not a challenge stub. Not built in the local 4.33.1 test. -/

open OMA.S_oeis_a000705

theorem A000705.fromOAI :
    ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → (∀ k, m < k → k < n → ¬ IsSHC k) →
      ∃ p : ℕ, p.Prime ∧ n = p * m :=
  A000705.prime_ratio
    OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture

#print axioms A000705.fromOAI
