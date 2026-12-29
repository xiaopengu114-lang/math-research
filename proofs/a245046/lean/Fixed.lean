import Orbit
import Avoid
import Rational

open AlgebraicGeometry CategoryTheory NumberField Polynomial OAI.NumberTheory.Vojta
open A245046.Ambient A245046.RationalPoint
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num A245046.HeightData.fieldK A245046.HeightData.numberK
set_option maxHeartbeats 1600000

namespace A245046

/-- The remaining OAI geometric data on a specified proper scheme over the
golden field. The variety and structure map are fixed in the applications. -/
structure ProjectiveData {X : Scheme.{0}} (π : X ⟶ sp goldenField) where
  D : X.IdealSheafData
  crossings : HasNormalCrossings D
  A : X.Modules
  line : IsLine A
  big : Big π A
  model : CountingModel π
  adj : AlgPt π → ℝ
  ample : AlgPt π → ℝ
  adjWeil : Weil (logCanonicalBundle π D) adj
  ampleWeil : Weil A ample

noncomputable abbrev ProjectiveData.pack {X : Scheme.{0}} {π : X ⟶ sp goldenField} [IsProper π] [Smooth π] [IsIntegral X]
    (d : ProjectiveData π) : HeightData where
  K := goldenField
  X := X
  π := π
  D := d.D
  crossings := d.crossings
  A := d.A
  line := d.line
  big := d.big
  model := d.model
  adj := d.adj
  ample := d.ample
  adjWeil := d.adjWeil
  ampleWeil := d.ampleWeil

noncomputable section
def P₁ (t : ℕ) := linePoint goldenField (alpha^t)
def P₂ (i j : ℕ) := surfacePoint goldenField (alpha^i) (alpha^j)
def disc₁ := normalizedLogDiscriminant (RationalPoint.field (P₁ 0)).F
def disc₂ := normalizedLogDiscriminant (RationalPoint.field (P₂ 0 0)).F

def FieldCurve : Prop :=
  ∀ W : goldenField[X], Squarefree W → 0 < W.natDegree → W.eval 0 ≠ 0 →
  ∃ d : ProjectiveData (projection goldenField), ∃ q : goldenField, q ≠ 0 ∧
  ∃ L : ℝ, ∀ t : ℕ, W.eval (alpha^t) ≠ 0 →
    let x := RationalPoint.lift (P₁ t)
    let p := RationalPoint.field (P₁ t)
    let H := (t:ℝ) * Real.log phi / 2
    supp x.val ∉ d.D.support → W.natDegree * H - L ≤ d.adj x ∧ d.ample x ≤ H + L ∧
    ∃ b : 𝓞 p.F, (b : p.F) = algebraMap goldenField p.F (q^2 * W.eval (alpha^t)) ∧
      ∀ w : Primes p.F, OAI.NumberTheory.Vojta.Hit d.model d.D.support p.desc w → b ∈ w.asIdeal

theorem field_curve (h : FieldCurve) : OrbitCurve := by
  intro W hq hd hz
  obtain ⟨d,q,hq',L,hL⟩ := h W hq hd hz
  refine ⟨d.pack,q,hq',fun Z hZ => ?_⟩
  obtain ⟨P,hp,hP⟩ := avoid_line hZ.1 hZ.2.1
  let M := max disc₁ L
  have lm : L ≤ M := le_max_right _ _
  refine ⟨P,hp,M,?_⟩
  intro t hw ht
  have hx := hP (alpha^t) (by rwa [map_pow,emb_alpha])
  obtain ⟨adj,amp,b,eb,hit⟩ := hL t hw (fun h => hx (hZ.2.2 h))
  let p := RationalPoint.field (P₁ t)
  let σ := integerMap (P₁ t)
  refine ⟨RationalPoint.lift (P₁ t),p,hx,(RationalPoint.degree _).le,
    show disc₁ ≤ M from le_max_left _ _,(sub_le_sub_left lm _).trans adj,
    amp.trans (add_le_add_right lm _),algebraMap goldenField p.F,σ alphaInt,b,
    alpha_unit.map σ,?_,eb,hit⟩
  rfl

def FieldSurface : Prop :=
  ∀ B : ℕ, 0 < B → ∃ d : Fin 4 → ProjectiveData (structureMap goldenField),
  ∃ L : ℝ, ∀ i j : ℕ, 0 < i → i < j →
    let x := RationalPoint.lift (P₂ i j)
    let p := RationalPoint.field (P₂ i j)
    let u := integerMap (P₂ i j) alphaInt
    let H := ((i:ℝ) + j) * Real.log phi / 2
    ∃ a : Fin 4, supp x.val ∉ (d a).D.support → 2 * H - L ≤ (d a).adj x ∧ (d a).ample x ≤ H + L ∧
    ∀ w : Primes p.F, OAI.NumberTheory.Vojta.Hit (d a).model (d a).D.support p.desc w →
      ((u^i)^2-(-1)^i)*((u^j)^2-(-1)^j)-5*(B : 𝓞 p.F)*u^i*u^j ∈ w.asIdeal

theorem field_surface (h : FieldSurface) : OrbitSurface := by
  intro B hb
  obtain ⟨d,L,hL⟩ := h B hb
  refine ⟨fun a => (d a).pack, fun Z hZ => ?_⟩
  choose P hp hP using fun a => avoid_surface (hZ a).1 (hZ a).2.1
  let M := max L (max disc₂ (Real.log 5))
  have lm : L ≤ M := le_max_left _ _
  refine ⟨P,hp,M,?_⟩
  intro i j hi hij he
  obtain ⟨a,ha⟩ := hL i j hi hij
  have hx := hP a (alpha^i) (alpha^j) (by rw [map_pow,map_pow,emb_alpha]; exact he a)
  obtain ⟨adj,amp,hw⟩ := ha (fun h => hx ((hZ a).2.2 h))
  exact ⟨a, RationalPoint.lift (P₂ i j), RationalPoint.field (P₂ i j), hx, (RationalPoint.degree _).le,
    show disc₂ ≤ M from le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _), (sub_le_sub_left lm _).trans adj,
    amp.trans (add_le_add_right lm _), integerMap (P₂ i j), hw⟩

theorem fixed_models (v : Truncated) (s : FieldSurface) (c : FieldCurve) :
    ∀ n : ℕ, 1 ≤ n → (catalogue n).Finite :=
  orbit_reduction v (field_surface s) (field_curve c)
end
end A245046
#print axioms A245046.fixed_models
#check A245046.fixed_models
