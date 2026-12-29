import Adjunction
import BundleProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Polynomial
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open A245046.Ambient A245046.LineSections A245046.IntegralModel
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2600000
noncomputable section
namespace A245046

def CanonicalIdentity (p : LineProjection) : Prop :=
  (Geometry.canonical (projection goldenField)).Isomorphic ((lineBundle p.g ^ 2)⁻¹)

def CurveEquation (d : IntegralModel.Base) (p : LineProjection) : Prop :=
  ∀ W : goldenField[X], Squarefree W → 0 < W.natDegree → W.eval 0 ≠ 0 →
  ∀ q : RK, q ≠ 0 → ∀ U : RK[X], U.map incK = C ((q : goldenField)^2) * W →
    ∃ s, Geometry.Cuts (Geometry.boundaryIdeal (curveD d U).support)
      ((lineBundle p.g)^(2+W.natDegree)) s

def SurfaceCrossings (d : IntegralModel.Base) : Prop :=
  ∀ B : ℕ, 0 < B → ∀ a b : Bool, HasSimpleNormalCrossings (surfaceD d B a b)

def SurfaceEquation (d : IntegralModel.Base) (p : LineProjection) : Prop :=
  ∀ B : ℕ, 0 < B → ∀ a b : Bool,
    ∃ s, Geometry.Cuts (Geometry.boundaryIdeal (surfaceD d B a b).support)
      ((surfaceBundle p.g)^4) s

theorem curve_class_of_cuts (setup : Setup) {d : IntegralModel.Base} {p : LineProjection}
    (e : CanonicalIdentity p) (h : CurveEquation d p) : CurveClass d p := by
  intro W hs hd h0 q hq U he
  have hu : U ≠ 0 := by
    intro e
    have hq' : (q : goldenField) ≠ 0 := fun heq => hq (Subtype.ext heq)
    rw [e,Polynomial.map_zero] at he
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hq'))
      (show W ≠ 0 by intro hW; simp [hW] at h0)) he.symm
  have snc : HasSimpleNormalCrossings (curveD d U) :=
    projectiveLine_vanishing_snc goldenField _ (@bad_closed _ _ _ _ d.lineModel d.j d.imm (X*U)) (curve_proper d U hu)
  obtain ⟨s,hc⟩ := h W hs hd h0 q hq U he
  have nc := ((setup.variety (projection goldenField)).log inferInstance).snc _ snc
  exact adjunction_by_section _ _ _ W.natDegree nc e s hc

theorem surface_class_of_cuts (setup : Setup) {d : IntegralModel.Base} {p : LineProjection}
    (e : CanonicalIdentity p) (h : SurfaceEquation d p) (snc : SurfaceCrossings d) :
    SurfaceClass d p := by
  intro B hb a b
  obtain ⟨s,hc⟩ := h B hb a b
  have nc := ((setup.variety (structureMap goldenField)).log inferInstance).snc _ (snc B hb a b)
  exact ⟨snc B hb a b,adjunction_by_section _ _ _ 2 nc (canonical_product p e) s hc⟩

end A245046
#print axioms A245046.surface_class_of_cuts
#print axioms A245046.curve_class_of_cuts

