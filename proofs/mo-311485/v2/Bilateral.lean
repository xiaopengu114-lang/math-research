import Poles
import Regular

/-!
# Bilateral transcendence and the reflection theorem

A rational weight functional makes a chosen exponential specialize to one.
Any other pole at that specialization comes from an affine conjugate with
slope ±1. Its entire original summand agrees with the chosen summand, so
the poles reinforce each other.
-/

noncomputable section
namespace MO311485
open Complex Polynomial

variable {f : ℤ[X]} {a z : ℂ}

def summand (f : ℤ[X]) (z : ℂ) : ℂ :=
  weight f z * (-(Real.pi : ℂ) * Complex.cot (Real.pi*z))

def factor (f : ℤ[X]) (z : ℂ) : ℂ := weight f z * (-(Real.pi : ℂ) / I)

theorem cot_shift (x : ℂ) (n : ℤ) :
    cot (Real.pi*(x+n)) = cot (Real.pi*x) := by
  rw [cot_pi_eq_exp_ratio,cot_pi_eq_exp_ratio,mul_add,exp_add,
    mul_comm _ (n : ℂ), exp_int_mul_two_pi_mul_I,mul_one]

theorem same_summand (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (ha : a ∈ nodes f) {r : ℚ} {n : ℤ} (hz : affine r n a ∈ nodes f) :
    summand f (affine r n a) = summand f a := by
  obtain ⟨hr,hw⟩ := affine_cases hf hd ha hz
  unfold summand
  rw [hw,affine,cot_shift]
  rcases hr with rfl|rfl
  · simp
  · simp only [Rat.cast_neg,Rat.cast_one,neg_mul,one_mul,mul_neg,
      cot_eq_cos_div_sin,cos_neg,sin_neg,div_neg]
    ring

theorem clear_summand (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hz : z ∈ nodes f) :
    (1-E z) * summand f z = factor f z * (E z + 1) := by
  have hn : 1-E z ≠ 0 := by
    intro h
    obtain ⟨n,hn⟩ := exp_tau_iff.mp (sub_eq_zero.mp h).symm
    exact node_not_rat hf hd hz ⟨n,by push_cast;exact hn.symm⟩
  unfold summand factor
  rw [cot_pi_eq_exp_ratio]
  change (1-E z)*(weight f z*(-(Real.pi : ℂ)*((E z + 1)/(I*(1-E z))))) = _
  have hi := I_ne_zero
  field_simp

theorem factor_ne (hz : z ∈ nodes f) : factor f z ≠ 0 :=
  mul_ne_zero (weight_ne hz) (div_ne_zero
    (neg_ne_zero.mpr (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)

theorem factor_mem (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (hz : z ∈ nodes f) : factor f z ∈ PiClosure :=
  PiClosure.mul_mem (weight_mem hf hd hz) (PiClosure.div_mem (PiClosure.neg_mem pi_mem) i_mem)

theorem special_E {δ : Derivation ℚ ℂ ℂ} {r : ℚ} (h : δ (E z) = r • E z) (a : ℂ) :
    Twist δ (-(tau*a)) (E z) (E (z - r*a)) := by
  have he := Twist.eigen (t := -(tau*a)) r h
  unfold E at *
  rw [← exp_add,show tau*z + (r : ℂ) * -(tau*a) = tau*(z - r*a) by ring] at he
  exact he

theorem twists (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (hz : z ∈ nodes f)
    {δ : Derivation ℚ ℂ ℂ} {t w : ℂ} (hp : δ (Real.pi : ℂ) = 0)
    (he : Twist δ t (E z) w) :
    Twist δ t (1-E z) (1-w) ∧
      Twist δ t ((1-E z)*summand f z) (factor f z*(w+1)) := by
  have h1 : Twist δ t 1 1 := Twist.fixed δ.map_one_eq_zero
  refine ⟨h1.sub he, ?_⟩
  rw [clear_summand hf hd hz]
  exact (Twist.fixed (kills_closure hp (factor_mem hf hd hz))).mul (he.add h1)

theorem moves_bilateral (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {a : ℂ} (ha : a ∈ nodes f) {l : ℂ →ₗ[ℚ] ℚ} (h1 : l (tau*a) = 1)
    {δ : Derivation ℚ ℂ ℂ} (hp : δ (Real.pi : ℂ) = 0)
    (hδ : ∀ z : ℂ, IsAlgebraic ℚ z → δ (E z) = l (tau*z) • E z) :
    δ (bilateral f) ≠ 0 := by
  have he := special_E (hδ a (node_alg hf hd ha)) a
  rw [h1,Rat.cast_one,one_mul,sub_self,show E 0 = 1 by simp [E]] at he
  obtain ⟨hu,hv⟩ := twists hf hd ha hp he
  rw [sub_self] at hu
  have hv' : factor f a * (1+1) ≠ 0 := mul_ne_zero (factor_ne ha) (by norm_num)
  intro h
  apply RegularAt.pole_sum (nodes f) (g := summand f) hu hv hv'
    ⟨a,ha,rfl⟩ _ (RegularAt.fixed h)
  intro z hz
  let r := l (tau*z)
  have ht : Twist δ (-(tau*a)) (E z) (E (z-r*a)) :=
    special_E (hδ z (node_alg hf hd hz)) a
  by_cases hw : E (z-r*a) = 1
  · obtain ⟨n,hn⟩ := exp_tau_iff.mp hw
    have hz' : z = affine r n a := by unfold affine; linear_combination hn
    rw [hz'] at hz ⊢
    exact Or.inl (same_summand hf hd ha hz)
  · have hk := twists hf hd hz hp ht
    exact Or.inr ⟨_,_,_,hk.1,sub_ne_zero.mpr (Ne.symm hw),hk.2⟩

theorem bilateral_over_pi (disc : DiscrepancyStatement)
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Transcendental PiField (bilateral f) := by
  have hs := size hf hd
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (nodes f).card by omega)
  obtain ⟨l,hl,h1⟩ := select_weight (node_not_rat hf hd ha)
  obtain ⟨δ,hp,hδ⟩ := make_derivation disc l hl
  intro h
  exact moves_bilateral hf hd ha h1 hp hδ (kills_closure hp (mem_algebraicClosure_iff.mpr h))

theorem one_side_over_pi (disc : DiscrepancyStatement)
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Transcendental PiField (S f : ℂ) ∨ Transcendental PiField (backward f) := by
  by_contra h0
  change ¬ (¬ IsAlgebraic PiField (S f : ℂ) ∨ ¬ IsAlgebraic PiField (backward f)) at h0
  have hc := not_or.mp h0
  apply bilateral_over_pi disc hf hd
  rw [(decomposition hf hd).2,← cast_S hf hd]
  obtain ⟨q,hq⟩ := rat_term f 0
  rw [← hq]
  exact ((not_not.mp hc.1).add (not_not.mp hc.2)).add (isAlgebraic_ratCast PiField q)

theorem reflection_over_pi (disc : DiscrepancyStatement)
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (a : ℤ) (ha : ∀ m : ℤ, f.eval (a-m) = f.eval m) :
    Transcendental PiField (S f : ℂ) := by
  rcases one_side_over_pi disc hf hd with h|h
  · exact h
  obtain ⟨q,hq⟩ := shift hf hd a ha
  rw [← cast_S hf hd] at hq
  intro hs
  apply h
  rw [show backward f = q + (S f : ℂ) from (eq_sub_iff_add_eq.mp hq).symm]
  exact (isAlgebraic_ratCast PiField q).add hs

theorem reflection_real (disc : DiscrepancyStatement)
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (a : ℤ) (ha : ∀ m : ℤ, f.eval (a-m) = f.eval m) :
    Transcendental ℚ (S f) :=
  real_transcendental (reflection_over_pi disc hf hd a ha)

end MO311485
