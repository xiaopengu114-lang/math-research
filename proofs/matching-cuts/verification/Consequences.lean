/-
Selected consequences: the weighted common threshold, inverse fidelity cutoff,
and the scalar extraction of a finite error bound from a comparison inequality.
This file uses no modular tensor geometry library. The required entropy comparison
is an explicit hypothesis named hcomp.
-/
import Tradeoff
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ThreePairs
noncomputable section

theorem commonWeighted {K : Type} [CommSemiring K] (hU : Crossing K) (hL : Obstruction K)
    {N S : ℕ → ℕ} {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 ≤ r) (hN : Scale N p) (hS : Scale S q) :
    ThreeRates K N S r r ↔ 2*p^2+q*r ≤ r^2 := by
  rw [sharpThree hU hL hp hq hr hr hN hS]
  by_cases h : r ≤ q
  · rw [max_eq_left (by linarith : r-q ≤ 0)]
    constructor
    · rintro (h'|h') <;>
        nlinarith [sq_pos_of_pos hp, mul_nonneg (by linarith : 0 ≤ q-r) (show 0 ≤ q+r by linarith)]
    · intro h'
      nlinarith [mul_nonneg hr (by linarith : 0 ≤ q-r),sq_pos_of_pos hp]
  · rw [max_eq_right (by linarith : 0 ≤ r-q)]
    constructor
    · rintro (h' | h')
      · nlinarith [mul_nonneg hr (show 0 ≤ r-2*p-q by linarith),
          mul_nonneg hp.le (show 0 ≤ r-p by linarith)]
      · nlinarith
    · intro h'
      exact Or.inr (by nlinarith)

theorem thresholdRoot {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 ≤ r) :
    2*p^2+q*r ≤ r^2 ↔ (q+Real.sqrt (q^2+8*p^2))/2 ≤ r := by
  have ht := Real.sq_sqrt (by positivity : 0 ≤ q^2+8*p^2)
  have hn := Real.sqrt_nonneg (q^2+8*p^2)
  constructor
  · intro h
    have hm : q < r := by
      by_contra hh
      nlinarith [mul_nonneg hr (by linarith : 0 ≤ q-r),sq_pos_of_pos hp]
    have hs : Real.sqrt (q^2+8*p^2) ≤ 2*r-q := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> nlinarith
    linarith
  · intro h
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*r-q-Real.sqrt (q^2+8*p^2))
      (by linarith : 0 ≤ 2*r-q+Real.sqrt (q^2+8*p^2))]

theorem harmonicCutoff {u r : ℝ} (hr : 0 < r) :
    2*(1:ℝ)^2 + u*r ≤ r^2 ↔ u ≤ r-2/r := by
  rw [le_sub_comm,div_le_iff₀ hr]
  constructor <;> intro h <;> nlinarith

namespace ErrorBound

def alpha (z : ℝ) := Real.log (1+3*z) / Real.log 2

/-- In our application z is epsilon^k. -/
theorem scalar {z t A M : ℝ} (hz : 0 ≤ z) (ht : 0 < t)
    (hM : 0 ≤ M) (hA : M < A)
    (hcomp : alpha z < t → (t - alpha z)*A ≤ t*M) :
    ((2:ℝ)^(t*(1-M/A))-1)/3 ≤ z := by
  have ha : 0 < A := hM.trans_lt hA
  have hu : t*(1-M/A) ≤ alpha z := by
    rcases lt_or_ge (alpha z) t with h | h
    · have h₀ := hcomp h
      apply (mul_le_mul_iff_left₀ ha).mp
      field_simp
      nlinarith
    · have : 0 ≤ t*(M/A) := by positivity
      nlinarith
  unfold alpha at hu
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog] at hu
  have he : (2:ℝ)^(t*(1-M/A)) ≤ 1+3*z := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
    rw [Real.log_exp]
    linarith
  linarith

theorem logGap {z t A M : ℝ} {k : ℕ} (hz : 0 ≤ z) (hk : 0 < k) (ht : 0 < t)
    (hM : 0 ≤ M) (hA : 1+M ≤ A)
    (hcomp : alpha (z^k) < t → (t-alpha (z^k))*A ≤ t*M) :
    1-z ≤ Real.log (3*(1+M)/(t*Real.log 2))/(k:ℝ) := by
  have h₁ := scalar (z := z^k) (by positivity) ht hM (by linarith : M < A) hcomp
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < A := by linarith
  have hfactor : 1/(1+M) ≤ 1-M/A := by
    rw [div_le_iff₀ (by positivity : 0 < 1+M)]
    have h := mul_nonneg hM (by linarith : 0 ≤ A-(1+M))
    field_simp
    nlinarith
  have h₂ : t*Real.log 2/(3*(1+M)) ≤ z^k := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at h₁
    have h₀ := Real.add_one_le_exp (Real.log 2 * (t*(1-M/A)))
    have h₃ := mul_le_mul_of_nonneg_left hfactor (show 0 ≤ t*Real.log 2 by positivity)
    rw [show t*Real.log 2/(3*(1+M))=t*Real.log 2*(1/(1+M))/3 by field_simp]
    linarith
  have hpos : 0 < z^k := lt_of_lt_of_le (by positivity) h₂
  have hzpos : 0 < z := by
    rcases hz.eq_or_lt with hz' | hz'
    · rw [← hz',zero_pow hk.ne'] at hpos
      linarith
    · exact hz'
  have h₄ := Real.log_le_log (by positivity : 0 < t*Real.log 2/(3*(1+M))) h₂
  rw [Real.log_pow] at h₄
  rw [le_div_iff₀ (by positivity : 0 < (k:ℝ)),← inv_div,Real.log_inv]
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hzpos)
    (by positivity : 0 ≤ (k:ℝ))]

end ErrorBound
end
end ThreePairs

#print axioms ThreePairs.commonWeighted
#print axioms ThreePairs.thresholdRoot
#print axioms ThreePairs.harmonicCutoff
#print axioms ThreePairs.ErrorBound.scalar
#print axioms ThreePairs.ErrorBound.logGap
