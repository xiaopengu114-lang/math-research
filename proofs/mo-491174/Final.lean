import MO491174
import ElliottSolution
import AffineElliott.SmallGap
import AffineGRH.New.Main
open MO491174Elliott437

namespace MO491174
theorem registered_proved : RegisteredOrdinary :=
  @AffineElliott.Registration.ordinary

theorem separation_proved : GapAfterGRH :=
  @AffineElliott.fixed_gap New.grh

theorem both : OMA.S_mo_491174.MainTarget ∧ OMA.R_mo_491174_R1.H2 :=
  via_external registered_proved separation_proved
end MO491174

namespace OMA.S_mo_491174
theorem main : ∀ f : ℕ → ℤ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ z : ℤ, ∃ m : ℕ, 0 < m ∧ f m = z) →
    Balanced (fun j => ∑ i ∈ Finset.Icc 1 j, f i) :=
  MO491174.both.1
end OMA.S_mo_491174
theorem OMA.R_mo_491174_R1.H2_proved : OMA.R_mo_491174_R1.H2 := MO491174.both.2

#check OMA.S_mo_491174.main
#check OMA.R_mo_491174_R1.H2_proved
#print axioms New.grh
#print axioms AffineElliott.Registration.ordinary
#print axioms AffineElliott.fixed_gap
#print axioms MO491174.registered_proved
#print axioms MO491174.separation_proved
#print axioms MO491174.factors_proved
#print axioms MO491174.both
#print axioms OMA.S_mo_491174.main
#print axioms OMA.R_mo_491174_R1.H2_proved

