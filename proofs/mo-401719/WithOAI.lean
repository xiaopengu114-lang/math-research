import MO401719
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

/- Equivalent source for a unified openai/math checkout.
   Replace the *contents* of ExpInput.lean by the second import above before
   compiling in that checkout. The reproducible export checks apply these
   same six functions to the genuine upstream proof term. -/
namespace MO401719
open OMA.S_mo_401719
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Exponential

theorem injective :
    ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → L m = L n → m = n :=
  @MO401719.injective_of_expOverLog ExpOverLog.assembled

#print axioms injective

theorem independent :
    LinearIndependent logField (fun n : {n : ℕ // 2 ≤ n} => (L n.val : ℂ)) :=
  @MO401719.independent_of_expOverLog ExpOverLog.assembled

#print axioms independent

theorem independent_qbar :
    LinearIndependent qbar (fun n : {n : ℕ // 2 ≤ n} => (L n.val : ℂ)) :=
  @MO401719.independent_qbar_of_expOverLog ExpOverLog.assembled

#print axioms independent_qbar

theorem quotient_transcendental :
    ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → m ≠ n →
      Transcendental logField ((L m : ℂ) / (L n : ℂ)) :=
  @MO401719.quotient_of_expOverLog ExpOverLog.assembled

#print axioms quotient_transcendental

theorem step_R2_H2 :
    ∀ m n : ℕ, 2 ≤ m → m < n →
    ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 n → L m ≠ L n :=
  @MO401719.step_of_expOverLog ExpOverLog.assembled

#print axioms step_R2_H2

theorem rational_exp :
    ∀ {ι : Type} (r : ι → ℚ), (∀ i, 0 ≤ r i) → Function.Injective r →
    LinearIndependent logField (fun i => Complex.exp (-(r i : ℂ))) :=
  @MO401719.rational_exp_independent ExpOverLog.assembled

#print axioms rational_exp

end MO401719
