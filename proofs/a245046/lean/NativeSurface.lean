import SurfaceCoords
import PlaneCrossing
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence
open A245046.Ambient A245046.LineSections A245046.IntegralModel A245046.PlaneCrossing
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3000000
noncomputable section
namespace A245046

theorem surface_local (B : ℕ) (hb : 0 < B) (a b : Bool) :
    TransverseSection (surfaceSection goldenProjection B a b) ∧
      ReducedSection (surfaceSection goldenProjection B a b) := by
  suffices h : ∀ x, Crossing (Ideal.span {surfaceSection goldenProjection B a b x}) ∧
      (Ideal.span {surfaceSection goldenProjection B a b x}).IsRadical from
    ⟨fun x => (h x).1, fun x => (h x).2⟩
  intro x
  obtain ⟨i,j,hx⟩ := planeChart_cover x
  let t := switchSign i j a b
  let c := flipSign t (5 * (B : goldenField))
  have hc : c ≠ 0 := by
    have hv : (5 : goldenField) * (B : goldenField) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (by exact_mod_cast hb.ne')
    dsimp [c,flipSign]
    split <;> simp [hv]
  have hd : c^4 ≠ 256 := by
    have he : (5 * (B : goldenField))^4 ≠ 256 := Jacobian.fiveB B hb
    dsimp [c,flipSign]
    split
    · rwa [Even.neg_pow (by decide : Even 4)]
    · exact he
  exact raw_chart_crossing (planeChart i j) _ (planePoly B a b i j)
    (surface_chart_equation B a b i j)
    (iteratedBoundary_crossing _ _ c (flip_sq a) (flip_sq b) hc hd)
    (iteratedBoundary_radical _ _ c (flip_sq a) (flip_sq b) hc hd) x hx

theorem native_surface_equation : SurfaceEquation integersBase goldenProjection := by
  intro B hb a b
  exact ⟨_,section_cuts (surfaceSection_reg goldenProjection B a b)
    (surface_boundary B a b) (surface_local B hb a b).2⟩

theorem native_surface_crossings : SurfaceCrossings integersBase := by
  intro B hb a b
  obtain ⟨ht,hd⟩ := surface_local B hb a b
  exact section_snc (surfaceSection_reg goldenProjection B a b) (surface_boundary B a b) hd ht

end A245046
#print axioms A245046.native_surface_equation
#print axioms A245046.native_surface_crossings

