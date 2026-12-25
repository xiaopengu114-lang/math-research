import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- MO 129710. Conditional reduction to a classification of normalized
   spherical orthoscheme volumes. See README.md for the geometric inputs.
   xiaopengu114-lang, with OpenAI Codex. -/
noncomputable section
namespace MO129710
open Real Set MeasureTheory

def phi (s : ℝ) := arccos (sin s / (1 + 2 * sin s))

def alex (t : ℝ) := (1 / π ^ 2) * ∫ s in (0 : ℝ)..π * t, phi s

/-- Length of the edge where the last two faces meet, expressed using
    the cofactors of the Gram matrix for the path (π/3, π/3, g). -/
def edge (g : ℝ) :=
  arccos (√((1 - cos g ^ 2) / (3 - 4 * cos g ^ 2)))

/-- Schläfli integral in units of the volume of S³, anchored at B₄. -/
def pathVol (g : ℝ) :=
  1 / 384 + (1 / (4 * π ^ 2)) * ∫ x in π / 4..g, edge x

def admissible (s : ℝ) : Prop :=
  -(π / 2) < s ∧ s < π / 2 ∧ -(1/3 : ℝ) < sin s

theorem cos_sq_shift (s : ℝ) :
    cos (s / 2 + π / 4) ^ 2 = (1 - sin s) / 2 := by
  have h := cos_two_mul (s / 2 + π / 4)
  rw [show 2 * (s / 2 + π / 4) = s + π / 2 by ring,
    cos_add, cos_pi_div_two, sin_pi_div_two] at h
  linarith

theorem edge_formula {s : ℝ} (h : -(1/3 : ℝ) < sin s) :
    edge (s / 2 + π / 4) = (π - phi s) / 2 := by
  let v := (1 - (1 - sin s) / 2) / (3 - 4 * ((1 - sin s) / 2))
  have hd : 0 < 3 - 4 * ((1 - sin s) / 2) := by linarith
  have he : 0 < 1 + 2 * sin s := by linarith
  have hv : 0 ≤ v := div_nonneg (by linarith) hd.le
  have hv' : v ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have hv1 : √v ≤ 1 := by
    nlinarith [Real.sq_sqrt hv, Real.sqrt_nonneg v]
  have h0 := Real.sqrt_nonneg v
  have h1 : arccos √v ≤ π / 2 := arccos_le_pi_div_two.mpr h0
  have hc : cos (2 * arccos √v) = -(sin s / (1 + 2 * sin s)) := by
    rw [cos_two_mul, cos_arccos (by linarith) hv1, Real.sq_sqrt hv]
    dsimp [v]
    rw [show 3 - 4 * ((1 - sin s) / 2) = 1 + 2 * sin s by ring]
    field_simp
    ring
  have ha := congrArg arccos hc
  rw [arccos_cos (by linarith [arccos_nonneg √v]) (by linarith), arccos_neg] at ha
  unfold edge phi
  rw [cos_sq_shift]
  exact (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).2 ((mul_comm _ _).trans ha)

lemma on_segment {b : ℝ} (hb : admissible b) {s : ℝ} (hs : s ∈ uIcc 0 b) :
    -(1/3 : ℝ) < sin s := by
  rcases mem_uIcc.mp hs with h | h
  · have := sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, hb.2.1, pi_pos])
    linarith
  · exact hb.2.2.trans_le (sin_le_sin_of_le_of_le_pi_div_two hb.1.le
      (by linarith [h.2, pi_pos]) h.1)

theorem volume_identity {t : ℝ} (ht : admissible (π * t)) :
    pathVol (π * t / 2 + π / 4) = 1 / 384 + (t - alex t) / 16 := by
  have hint : IntervalIntegrable phi volume 0 (π * t) := by
    apply ContinuousOn.intervalIntegrable
    unfold phi
    apply ContinuousOn.arccos
    exact continuous_sin.continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_sin)).continuousOn
      (fun s hs => by dsimp; linarith [on_segment ht hs])
  have h := intervalIntegral.integral_comp_div_add (a := 0) (b := π * t) edge
    (show (2:ℝ) ≠ 0 by norm_num) (π/4)
  rw [zero_div, zero_add, smul_eq_mul] at h
  have h' : (∫ s in (0:ℝ)..π*t, edge (s/2 + π/4)) =
      ∫ s in (0:ℝ)..π*t, (π - phi s)/2 :=
    intervalIntegral.integral_congr (fun s hs => edge_formula (on_segment ht hs))
  rw [h', intervalIntegral.integral_div, intervalIntegral.integral_sub
    intervalIntegrable_const hint, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at h
  unfold pathVol alex
  rw [show (∫ x in π/4..π*t/2+π/4, edge x) =
    (π*t*π - ∫ s in (0:ℝ)..π*t, phi s)/4 by linarith]
  field_simp
  ring

def endpoint (t : ℚ) : ℚ := t / 2 + 1 / 4

def listed (q : ℚ) : Prop := q = 1/5 ∨ q = 1/4 ∨ q = 1/3 ∨ q = 2/5

def exceptional (t : ℚ) : Prop := t = -1/10 ∨ t = 0 ∨ t = 1/6 ∨ t = 3/10

theorem listed_iff (t : ℚ) : listed (endpoint t) ↔ exceptional t := by
  unfold listed endpoint exceptional
  constructor <;> intro h <;> rcases h with h|h|h|h
  all_goals first | left; linarith | right; left; linarith |
    right; right; left; linarith | right; right; right; linarith

theorem angle_eq (t : ℚ) : π * (endpoint t : ℝ) = π * (t : ℝ) / 2 + π / 4 := by
  unfold endpoint
  push_cast
  ring

/-- This equality needs no geometric or arithmetic hypothesis. -/
theorem normalized (t : ℚ) (h : admissible (π * (t : ℝ))) :
    pathVol (π * (endpoint t : ℝ)) =
      ((1/384 + t/16 : ℚ) : ℝ) - alex t * ((1/16 : ℚ) : ℝ) := by
  rw [angle_eq, volume_identity h]
  push_cast
  ring

theorem algebraic_iff (t : ℚ) (h : admissible (π * (t : ℝ))) :
    IsAlgebraic ℚ (alex t) ↔ IsAlgebraic ℚ (pathVol (π * (endpoint t : ℝ))) := by
  rw [normalized t h]
  constructor
  · intro ha
    exact (isAlgebraic_ratCast ℚ _).sub (ha.mul (isAlgebraic_ratCast ℚ _))
  · intro ha
    have hd := ((isAlgebraic_ratCast ℚ (A := ℝ) (1/384 + t/16)).sub ha).mul
      (isAlgebraic_ratCast ℚ (A := ℝ) 16)
    have e : ∀ c x : ℝ, (c - (c - x * ((1/16 : ℚ) : ℝ))) * ((16 : ℚ) : ℝ) = x := by
      intro c x
      push_cast
      ring
    rw [e] at hd
    exact hd

theorem rational_iff (t : ℚ) (h : admissible (π * (t : ℝ))) :
    (∃ a : ℚ, (a : ℝ) = alex t) ↔
    (∃ b : ℚ, (b : ℝ) = pathVol (π * (endpoint t : ℝ))) := by
  rw [normalized t h]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨1/384 + t/16 - a * (1/16), ?_⟩
    rw [← ha]
    push_cast
    ring
  · rintro ⟨b, hb⟩
    refine ⟨(1/384 + t/16 - b) * 16, ?_⟩
    push_cast at hb ⊢
    rw [hb]
    ring

/-- These are precisely the two conditions for the acute path here:
    an acute last angle and positive determinant. -/
def valid (q : ℚ) : Prop :=
  0 < q ∧ q < 1/2 ∧ 0 < (2 - 3 * cos (π * (q : ℝ)) ^ 2) / 4

theorem valid_endpoint (t : ℚ) (h : admissible (π * (t : ℝ))) :
    valid (endpoint t) := by
  obtain ⟨hl, hu, hs⟩ := h
  have hp := Real.pi_pos
  have ht : -(1/2 : ℝ) < (t : ℝ) :=
    (mul_lt_mul_iff_right₀ hp).mp (by linarith)
  have ht' : (t : ℝ) < 1/2 :=
    (mul_lt_mul_iff_right₀ hp).mp (by linarith)
  have htq : -(1/2 : ℚ) < t := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact ht
  have htq' : t < 1/2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    push_cast
    exact ht'
  refine ⟨?_, ?_, ?_⟩
  · unfold endpoint; linarith
  · unfold endpoint; linarith
  · rw [angle_eq, cos_sq_shift]
    linarith

theorem admissible_small (t : ℚ) (ht : |t| < 1/10) : admissible (π * (t : ℝ)) := by
  have ht' : |(t : ℝ)| < 1/10 := by
    have hh := (Rat.cast_lt (K := ℝ)).mpr ht
    push_cast at hh
    exact hh
  have hb : |π * (t : ℝ)| < π / 10 := by
    rw [abs_mul, abs_of_pos pi_pos]
    linarith [mul_lt_mul_of_pos_left ht' pi_pos]
  obtain ⟨hl,hu⟩ := abs_lt.mp hb
  refine ⟨by linarith [pi_pos], by linarith [pi_pos], ?_⟩
  have := abs_lt.mp ((Real.abs_sin_le_abs).trans_lt hb)
  linarith [this.1, pi_lt_d2]

theorem admissible_full {t : ℝ} (hl : -arcsin (1/3) / π < t) (hu : t < 1/2) :
    admissible (π * t) := by
  have h1 : arcsin (-(1/3)) < π * t := by
    rw [arcsin_neg]
    linarith [(div_lt_iff₀ pi_pos).mp hl]
  have h2 : π * t < π / 2 := by linarith [mul_lt_mul_of_pos_left hu pi_pos]
  have h3 := neg_pi_div_two_le_arcsin (-(1/3))
  refine ⟨h3.trans_lt h1, h2, ?_⟩
  have h4 := sin_lt_sin_of_lt_of_le_pi_div_two h3 h2.le h1
  rwa [sin_arcsin (by norm_num) (by norm_num)] at h4

/-- An unconditional equivalence, with no classification premise. -/
theorem exact_reduction :
    (∃ t : ℚ, |t| < 1/10 ∧ Irrational (alex t)) ↔
    (∃ q : ℚ, 1/5 < q ∧ q < 3/10 ∧ Irrational (pathVol (π * (q : ℝ)))) := by
  have aux (t : ℚ) (ht : |t| < 1/10) :
      Irrational (alex t) ↔ Irrational (pathVol (π * (endpoint t : ℝ))) :=
    not_congr (rational_iff t (admissible_small t ht))
  constructor
  · rintro ⟨t, ht, ha⟩
    obtain ⟨hl, hu⟩ := abs_lt.mp ht
    refine ⟨endpoint t, ?_, ?_, (aux t ht).mp ha⟩ <;> unfold endpoint <;> linarith
  · rintro ⟨q, hl, hu, hq⟩
    have ht : |2*q-1/2| < 1/10 := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨_, ht, (aux _ ht).mpr ?_⟩
    rwa [show endpoint (2*q-1/2) = q by unfold endpoint; ring]

theorem single_angle :
    Irrational (alex (1/12 : ℚ)) ↔ Irrational (pathVol (π * (7/24))) := by
  have e := rational_iff (1/12) (admissible_small _ (by norm_num))
  rw [show endpoint (1/12) = 7/24 by unfold endpoint; norm_num] at e
  push_cast at e
  push_cast
  exact not_congr e

/-- External input. The first implication is the difficult one. -/
def PathClassification : Prop :=
  ∀ q : ℚ, valid q →
    (IsAlgebraic ℚ (pathVol (π * (q : ℝ))) → listed q) ∧
    (listed q → ∃ b : ℚ, (b : ℝ) = pathVol (π * (q : ℝ)))

theorem classify (H : PathClassification) (t : ℚ) (ht : admissible (π * (t : ℝ))) :
    (IsAlgebraic ℚ (alex t) → exceptional t) ∧
    (exceptional t → ∃ a : ℚ, (a : ℝ) = alex t) := by
  have h := H _ (valid_endpoint t ht)
  exact ⟨fun ha => (listed_iff t).mp (h.1 ((algebraic_iff t ht).mp ha)),
    fun he => (rational_iff t ht).mpr (h.2 ((listed_iff t).mpr he))⟩

theorem all_small (H : PathClassification) (t : ℚ) (ht : |t| < 1/10) (hne : t ≠ 0) :
    Transcendental ℚ (alex t) := by
  intro ha
  obtain ⟨hl,hu⟩ := abs_lt.mp ht
  rcases (classify H t (admissible_small t ht)).1 ha with e|e|e|e
  · linarith
  · exact hne e
  · linarith
  · linarith

/-- Original Left to Solve conclusion, conditional on the path theorem. -/
theorem from_path (H : PathClassification) :
    ∃ t : ℚ, |t| < 1 / 10 ∧
    Irrational ((1 / Real.pi ^ 2) * ∫ s in (0 : ℝ)..(Real.pi * (t : ℝ)),
      Real.arccos (Real.sin s / (1 + 2 * Real.sin s))) := by
  exact ⟨1/12, by norm_num, (all_small H (1/12) (by norm_num) (by norm_num)).irrational⟩

theorem full_range (H : PathClassification) (t : ℚ)
    (hl : -arcsin (1/3) / π < (t : ℝ)) (hu : (t : ℝ) < 1/2) :
    ((∃ a : ℚ, (a : ℝ) = alex t) ↔ exceptional t) ∧
      (¬exceptional t → Transcendental ℚ (alex t)) := by
  obtain ⟨hs,hr⟩ := classify H t (admissible_full hl hu)
  refine ⟨⟨?_,hr⟩, fun he ha => he (hs ha)⟩
  rintro ⟨a,ha⟩
  apply hs
  rw [← ha]
  exact isAlgebraic_ratCast ℚ a

end MO129710
end
#print axioms MO129710.volume_identity
#print axioms MO129710.rational_iff
#print axioms MO129710.algebraic_iff
#print axioms MO129710.exact_reduction
#print axioms MO129710.single_angle
#print axioms MO129710.classify
#print axioms MO129710.from_path
#print axioms MO129710.all_small
#print axioms MO129710.full_range
#check MO129710.exact_reduction
#check MO129710.from_path
#check MO129710.full_range
