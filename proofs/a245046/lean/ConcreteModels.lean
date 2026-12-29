import BaseLine
import Divisors
import CurveCrossing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Polynomial
open OAI.NumberTheory.Vojta A245046.Ambient A245046.IntegralModel
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000
noncomputable section
namespace A245046

def integersBase : IntegralModel.Base where
  Y := Ambient.line RK
  p := projection RK
  f := lineMap incK
  pb := lineMap_pullback incK
  j := affineChart RK 0
  over := affineChart_over RK 0
  eval := lineMap_point incK

theorem isoPair {A B C Z : Scheme.{0}} {f : A ⟶ B} {g : A ⟶ C}
    {p : B ⟶ Z} {q : C ⟶ Z} (t : IsTerminal Z)
    (h : IsPullback f g p q) : IsIso (prod.lift f g) := by
  let u : B ⨯ C ⟶ A := h.lift prod.fst prod.snd (t.hom_ext _ _)
  refine ⟨u,?_,?_⟩
  · apply h.hom_ext <;> simp [u,h.lift_fst,h.lift_snd]
  · apply prod.hom_ext <;> simp [u,h.lift_fst,h.lift_snd]

theorem absolutePair :
    IsIso (prod.lift (projection goldenField) (lineMap (algebraMap ℤ goldenField))) :=
  isoPair specZIsTerminal (lineMap_pullback (algebraMap ℤ goldenField)).flip
end A245046
#print axioms A245046.integersBase
#print axioms A245046.absolutePair
