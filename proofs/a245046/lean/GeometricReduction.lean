import External
import ConcreteModels
import PointRep
import EquationClass
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open OAI.NumberTheory.Vojta
open A245046.Ambient A245046.LineSections
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3000000
noncomputable section
namespace A245046

def goldenProjection : LineProjection where
  g := lineMap (algebraMap ℤ goldenField)
  embedded := by
    haveI := absolutePair
    change IsClosedImmersion (prod.lift (projection goldenField) (lineMap (algebraMap ℤ goldenField)))
    infer_instance
  coordinates := proj_rep goldenField

theorem geometric_reduction
    (hS : SurfaceClass integersBase goldenProjection)
    (hC : CurveClass integersBase goldenProjection) :
    ∀ n : ℕ, 1 ≤ n → (catalogue n).Finite :=
  external_reduction (surface_adjoint _ _ hS) (curve_adjoint _ _ hC)

theorem by_equations (hK : CanonicalIdentity goldenProjection)
    (curve : CurveEquation integersBase goldenProjection)
    (surface : SurfaceEquation integersBase goldenProjection)
    (snc : SurfaceCrossings integersBase) :
    ∀ n : ℕ, 1 ≤ n → (catalogue n).Finite :=
  let setup := OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup
  geometric_reduction (surface_class_of_cuts setup hK surface snc) (curve_class_of_cuts setup hK curve)
end A245046
#print axioms A245046.geometric_reduction
#print axioms A245046.by_equations
#check A245046.by_equations

