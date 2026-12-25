import MO401719

/- Check the Left to Solve target (statement by @deepqntm), R2.H2 (reduction by
   @bigdegenenergy) and the additional conclusions. The following are type
   checks in Lean 4.33.1, with the external result still a parameter. -/
namespace MO401719.Audit
open OMA.S_mo_401719
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Exponential

example : ExpOverLog = (∀ β : qbar, β ≠ 0 →
    Transcendental logField (Complex.exp β)) := rfl

theorem check_injective (h : ExpOverLog) :
    ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → L m = L n → m = n :=
  @MO401719.injective_of_expOverLog h

#print axioms check_injective

theorem check_independent (h : ExpOverLog) :
    LinearIndependent logField (fun n : {n : ℕ // 2 ≤ n} => (L n.val : ℂ)) :=
  @MO401719.independent_of_expOverLog h

#print axioms check_independent

theorem check_independent_qbar (h : ExpOverLog) :
    LinearIndependent qbar (fun n : {n : ℕ // 2 ≤ n} => (L n.val : ℂ)) :=
  @MO401719.independent_qbar_of_expOverLog h

#print axioms check_independent_qbar

theorem check_quotient_transcendental (h : ExpOverLog) :
    ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → m ≠ n →
      Transcendental logField ((L m : ℂ) / (L n : ℂ)) :=
  @MO401719.quotient_of_expOverLog h

#print axioms check_quotient_transcendental

theorem check_step_R2_H2 (h : ExpOverLog) :
    ∀ m n : ℕ, 2 ≤ m → m < n →
    ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 n → L m ≠ L n :=
  @MO401719.step_of_expOverLog h

#print axioms check_step_R2_H2

theorem check_rational_exp (h : ExpOverLog) :
    ∀ {ι : Type} (r : ι → ℚ), (∀ i, 0 ≤ r i) → Function.Injective r →
    LinearIndependent logField (fun i => Complex.exp (-(r i : ℂ))) :=
  @MO401719.rational_exp_independent h

#print axioms check_rational_exp

end MO401719.Audit
