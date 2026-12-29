import Divisors
import CurveCrossing
import LineSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Polynomial
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open A245046.Ambient A245046.LineSections A245046.IntegralModel
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2600000
noncomputable section
namespace A245046
variable (d : IntegralModel.Base) (p : LineProjection)

abbrev curveD (U : RK[X]) := divisor d.lineModel d.j (X * U)
abbrev surfaceD (B : ℕ) (a b : Bool) := divisor d.productModel d.chart (boundary B a b)

def CurveClass : Prop :=
  ∀ W : goldenField[X], Squarefree W → 0 < W.natDegree → W.eval 0 ≠ 0 →
  ∀ q : RK, q ≠ 0 → ∀ U : RK[X], U.map incK = C ((q : goldenField)^2) * W →
    Represents ((lineBundle p.g)^W.natDegree)
      (logCanonicalBundle (projection goldenField) (curveD d U))

def SurfaceClass : Prop :=
  ∀ B : ℕ, 0 < B → ∀ a b : Bool,
    HasSimpleNormalCrossings (surfaceD d B a b) ∧
    Represents ((surfaceBundle p.g)^2)
      (logCanonicalBundle (structureMap goldenField) (surfaceD d B a b))

theorem curve_adjoint (h : CurveClass d p) : CurveSystems := by
  intro W hs hd h0 q hq U he
  have hu : U ≠ 0 := by
    intro e
    have hq' : (q : goldenField) ≠ 0 := fun heq => hq (Subtype.ext heq)
    rw [e,Polynomial.map_zero] at he
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr (pow_ne_zero 2 hq'))
      (show W ≠ 0 by intro hW; simp [hW] at h0)) he.symm
  have snc : HasSimpleNormalCrossings (curveD d U) :=
    projectiveLine_vanishing_snc goldenField _ (@bad_closed _ _ _ _ d.lineModel d.j d.imm (X*U)) (curve_proper d U hu)
  let P : Polarization (projection goldenField) :=
    ⟨curveD d U,snc,_,(represents_sheaf _).line,line_big p,d.lineModel⟩
  refine ⟨P,@chart_of_eqn _ _ _ _ d.lineModel d.j d.imm (X*U),d.eval,?_,?_⟩
  · let s := curvePowerSections p W.natDegree
    exact ⟨⟨s.L,h W hs hd h0 q hq U he,s.s,s.regular,s.values⟩⟩
  · let s : Sections P.A P₁ (fun t => two (alpha^t)) :=
      ⟨lineBundle p.g,represents_sheaf _,lineRaw p.g,(line_generates _).reg,
        fun t => line_values p (alpha^t)⟩
    exact ⟨s,line_generates p.g⟩

theorem surface_adjoint (h : SurfaceClass d p) : SurfaceSystems := by
  intro B hb a b
  obtain ⟨snc,hrep⟩ := h B hb a b
  let P : Polarization (structureMap goldenField) :=
    ⟨surfaceD d B a b,snc,_,(represents_sheaf _).line,surface_big p,d.productModel⟩
  refine ⟨P,@chart_of_eqn _ _ _ _ d.productModel d.chart (chartOpen d) (boundary B a b),evalChart d,?_,
    surfaceSections p,surfaceSections_generates p⟩
  let s := surfaceDiagonalSections p 2
  exact ⟨⟨s.L,hrep,s.s,s.regular,s.values⟩⟩

end A245046
#print axioms A245046.curve_adjoint
#print axioms A245046.surface_adjoint
