import LineSections
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Vojta.Comparison.Variety

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open A245046.Ambient A245046.LineSections
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3000000
namespace A245046

theorem canonical_product (p : LineProjection)
    (e : (Geometry.canonical (projection goldenField)).Isomorphic ((lineBundle p.g ^ 2)⁻¹)) :
    (Geometry.canonical (structureMap goldenField)).Isomorphic ((surfaceBundle p.g ^ 2)⁻¹) := by
  let π := projection goldenField
  have h : Geometry.ConstRdim π := Geometry.constRdim π
  have hb : (Geometry.canonical leftProjection).Isomorphic
      (rightProjection.lineMap (Geometry.canonical π)) :=
    Geometry.canonicalSpec.canonical_baseChange (IsPullback.of_hasPullback π π).flip h
  have hc := Geometry.canonicalSpec.canonical_comp
    (f := leftProjection) (g := π) (Geometry.constRdim _) h
  have he := hc.trans ((hb.trans (e.pull rightProjection)).mul (e.pull leftProjection))
  unfold surfaceBundle
  rw [mul_pow,mul_inv,mul_comm]
  rw [map_inv,map_inv,map_pow,map_pow] at he
  exact he

theorem adjunction_by_section {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp goldenField) [IsProper π] [Smooth π] (D : X.IdealSheafData)
    (A : X.Line) (n : ℕ) (nc : HasNormalCrossings D)
    (e : (Geometry.canonical π).Isomorphic ((A^2)⁻¹))
    (s : X.Raw) (hs : Geometry.Cuts (Geometry.boundaryIdeal D.support) (A^(2+n)) s) :
    Represents (A^n) (logCanonicalBundle π D) := by
  have hc := ((normalCrossings_iff π D).mp nc).1.isCartier
  have hb := (Geometry.cuts_boundary hc).isomorphic hs hc
  apply (represents_logCanonicalBundle π nc).congr
  have hr := e.mul hb
  rw [pow_add,inv_mul_cancel_left] at hr
  exact hr
end A245046
#print axioms A245046.canonical_product
#print axioms A245046.adjunction_by_section
