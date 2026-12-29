import Bridge
import Exceptional
import NormBound
open Polynomial NumberField OAI.NumberTheory.Vojta
attribute [local instance] FieldOfDefinition.num A245046.HeightData.fieldK
  A245046.HeightData.numberK

namespace A245046
def OrbitPoint (d : HeightData) (Z : Set d.X) (L : ℝ) (t : ℕ)
    (W : goldenField[X]) (q : goldenField) : Prop :=
  let H := (t : ℝ) * Real.log phi / 2
  ∃ x : AlgPt d.π, ∃ P : FieldOfDefinition x,
    supp x.val ∉ Z ∧ Module.finrank d.K P.F ≤ 1 ∧
    normalizedLogDiscriminant P.F ≤ L ∧
    W.natDegree * H - L ≤ d.adj x ∧ d.ample x ≤ H + L ∧
    ∃ σ : goldenField →+* P.F, ∃ u b : 𝓞 P.F,
      IsUnit u ∧ (u : P.F) = σ alpha ∧
      (b : P.F) = σ (q^2 * W.eval (alpha^t)) ∧
      ∀ w : Primes P.F, OAI.NumberTheory.Vojta.Hit d.model d.D.support P.desc w → b ∈ w.asIdeal

def OrbitCurve : Prop :=
  ∀ W : goldenField[X], Squarefree W → 0 < W.natDegree → W.eval 0 ≠ 0 →
    ∃ d : HeightData, ∃ q : goldenField, q ≠ 0 ∧
    ∀ Z : Set d.X, d.Exceptional Z →
      ∃ P : ℝ[X], P ≠ 0 ∧ ∃ L : ℝ, ∀ t : ℕ, W.eval (alpha^t) ≠ 0 →
        P.eval (phi^t) ≠ 0 → OrbitPoint d Z L t W q

theorem orbit_curve (h : OrbitCurve) : CurveGeometry := by
  intro W hs hd hz
  obtain ⟨d,q,hq,hd'⟩ := h W hs hd hz
  refine ⟨d, fun Z hZ => ?_⟩
  obtain ⟨P,hp,L,hL⟩ := hd' Z hZ
  obtain ⟨A,ha,hA⟩ := uniform_bound (C (q^2) * W)
  let L' := max L (Real.log A / 2)
  have ll : L ≤ L' := le_max_left _ _
  have la : Real.log A / 2 ≤ L' := le_max_right _ _
  refine ⟨(finite_hits hp).toFinset,L',?_⟩
  intro t hw ht
  have hn : P.eval (phi^t) ≠ 0 := fun e => ht ((finite_hits hp).mem_toFinset.mpr e)
  obtain ⟨x,p,hx,hr,disc,adj,amp,σ,u,b,hu,eu,eb,hits⟩ := hL t hw hn
  have hb : b ≠ 0 := by
    intro e
    have bad : σ (q^2 * W.eval (alpha^t)) = 0 := by rw [← eb, e]; rfl
    apply mul_ne_zero (pow_ne_zero 2 hq) hw
    exact σ.injective (bad.trans (map_zero σ).symm)
  refine ⟨x,p,hx,hr,disc.trans ll,?_,amp.trans (add_le_add_right ll _),σ,u,b,σ q,
    hu,eu,hb,?_,hits,?_⟩
  · exact (sub_le_sub_left ll _).trans adj
  · rw [eb, map_mul, map_pow]
  · have n := norm_bound (C (q^2)*W) A ha hA σ t b u hb hu eu
      (by rw [eval_mul, eval_C]; exact eb)
    rw [natDegree_C_mul (pow_ne_zero 2 hq)] at n
    exact n.trans (by linarith)

theorem orbit_reduction (v : Truncated) (surface : OrbitSurface) (curve : OrbitCurve) :
    ∀ n : ℕ, 1 ≤ n → (catalogue n).Finite :=
  via_geometry v (orbit_surface surface) (orbit_curve curve)

end A245046
#print axioms A245046.orbit_reduction
#check A245046.orbit_reduction
