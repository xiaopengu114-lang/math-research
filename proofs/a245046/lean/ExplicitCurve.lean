import ModelChart
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta NumberField Polynomial
open A245046.Ambient A245046.RationalPoint
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num
set_option maxHeartbeats 1200000
noncomputable section
namespace A245046

abbrev RK := 𝓞 goldenField
abbrev incK := algebraMap RK goldenField

def ExplicitCurve : Prop :=
  ∀ W : goldenField[X], Squarefree W → 0 < W.natDegree → W.eval 0 ≠ 0 →
  ∀ q : RK, q ≠ 0 → ∀ U : RK[X], U.map incK = C ((q : goldenField)^2) * W →
  ∃ d : ProjectiveData (projection goldenField),
  ∃ c : ModelChart d.model d.D.support (X * U),
  (∀ z : RK, spMap (incK.comp (evalRingHom z)) ≫ c.j =
    (linePoint goldenField (incK z)).val ≫ d.model.j) ∧
  ∃ L : ℝ, ∀ t : ℕ, W.eval (alpha^t) ≠ 0 →
    let x := RationalPoint.lift (P₁ t)
    let H := (t:ℝ) * Real.log phi / 2
    supp x.val ∉ d.D.support → W.natDegree * H - L ≤ d.adj x ∧ d.ample x ≤ H + L

theorem explicit_curve (setup : Setup) (h : ExplicitCurve) : FieldCurve := by
  intro W hs hd h0
  obtain ⟨q,hq,U,eU⟩ := clear_square W
  obtain ⟨d,c,hc,L,hL⟩ := h W hs hd h0 q hq U eU
  refine ⟨d,q,fun e => hq (Subtype.ext e),L,?_⟩
  intro t hw
  dsimp only
  intro hx
  obtain ⟨hl,hu⟩ := hL t hw hx
  let z := alphaInt^t
  have ez : incK z = alpha^t := map_pow incK alphaInt t
  let σ := integerMap (P₁ t)
  let F := (RationalPoint.field (P₁ t)).F
  refine ⟨hl,hu,σ (U.eval z),?_,?_⟩
  · have ea : incK (U.eval z) = (q : goldenField)^2 * W.eval (alpha^t) := by
      rw [← eval_map_apply, eU, eval_mul, eval_C, ez]
    have eb : (σ (U.eval z) : F) = algebraMap goldenField F (incK (U.eval z)) := by
      exact (IsScalarTower.algebraMap_apply RK (𝓞 F) F (U.eval z)).symm.trans
        (IsScalarTower.algebraMap_apply RK goldenField F (U.eval z))
    rw [eb,ea]
  · intro w hw'
    have hv := at_rational setup c (P₁ t) (evalRingHom z) (by rw [hc,ez]; try rfl) w hw'
    change σ ((X * U).eval z) ∈ w.asIdeal at hv
    rw [eval_mul,eval_X,map_mul] at hv
    exact (w.isPrime.mem_or_mem hv).resolve_left
      (fun hz => w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz ((alpha_unit.pow t).map σ)))

end A245046
#print axioms A245046.explicit_curve
