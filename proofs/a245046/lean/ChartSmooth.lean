import Charts
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Algebra
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.Basic

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Evaluation
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Algebra
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Polynomial.Dehomogenization.PolynomialProjective
open Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace A245046.Ambient
variable (R : Type) [CommRing R]
def second (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0
theorem second_ne (i : Fin 2) : second i ≠ i := by fin_cases i <;> decide
def coords (i j : Fin 2) : R[X] := if j = i then 1 else X
theorem coords_self (i : Fin 2) : coords R i i = 1 := ite_eq_left rfl

def toPoly (i : Fin 2) : projectiveChartRing R 1 i →ₐ[R] R[X] :=
  projectiveChartEvaluationAlg (n := 1) (coords R i) i (coords_self R i)
def toChart (i : Fin 2) : R[X] →ₐ[R] projectiveChartRing R 1 i :=
  aeval (dehomogenize (R := R) i (MvPolynomial.X (second i)))

theorem chart_coord (i j : Fin 2) :
    toPoly R i (dehomogenize (R := R) i (MvPolynomial.X j)) = coords R i j :=
  projectiveChartEvaluationAlg_coordinate (n := 1) _ i _ j

def chartIso (i : Fin 2) : R[X] ≃ₐ[R] projectiveChartRing R 1 i :=
  AlgEquiv.ofAlgHom (toChart R i) (toPoly R i)
    (by
      apply projectiveChartAlgebra_ext (n := 1)
      intro j
      rw [AlgHom.comp_apply,chart_coord,AlgHom.id_apply]
      by_cases h : j = i
      · subst j; rw [coords_self,map_one,dehomogenize_self]
      have e : j = second i := by fin_cases i <;> fin_cases j <;> first | rfl | contradiction
      rw [coords,ite_eq_right h,toChart,aeval_X,e])
    (by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply,toChart,aeval_X,chart_coord,coords,ite_eq_right (second_ne i),AlgHom.id_apply])

/-- Both principal opens together cover Proj. -/
theorem covers : (HomogeneousIdeal.irrelevant (grade R)).toIdeal ≤
    Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R)) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le (grade R)).mpr
  intro d hd f hf
  change f ∈ Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R))
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
  intro a ha
  have had : a.degree = d := by
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using
      (show f.IsHomogeneous d from hf) (MvPolynomial.mem_support_iff.mp ha)
  by_contra! he
  have hz : a = 0 := Finsupp.ext fun i => he i (Set.mem_univ _)
  rw [hz,map_zero] at had
  omega

def cover : (line R).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (grade R) MvPolynomial.X
    (fun i => MvPolynomial.isHomogeneous_X R i) (fun _ => Nat.zero_lt_one) (covers R)

theorem chart_over (i : Fin 2) : standardChart R i ≫ projection R =
    spMap (algebraMap R (projectiveChartRing R 1 i)) := by
  have h := Proj.awayι_toSpecZero (grade R) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one
  unfold standardChart projection spMap
  rw [← Category.assoc,h,← Spec.map_comp]
  congr 1
  ext r
  have e := projectiveChart_dehomogenize_constant (R := R) (n := 1) i r
  rw [dehomogenize_C] at e
  exact congrArg HomogeneousLocalization.val e

theorem smoothChart (i : Fin 2) : Smooth (standardChart R i ≫ projection R) := by
  rw [chart_over]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  have : Algebra.Smooth R R[X] := {}
  exact RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_equiv (chartIso R i))

instance smoothLine : Smooth (projection R) := by
  have hloc : IsZariskiLocalAtSource (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{0}) (cover R).openCover]
  intro i
  exact smoothChart R i

instance smoothSurface : Smooth (structureMap R) := by
  unfold structureMap
  infer_instance

end A245046.Ambient
#print axioms A245046.Ambient.smoothSurface
