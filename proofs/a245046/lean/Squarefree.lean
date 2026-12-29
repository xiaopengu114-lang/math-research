import Specialize
import Mathlib.FieldTheory.Perfect

open Polynomial
namespace A245046

/-- A square divisor has to come entirely from the square part. -/
theorem sq_dvd_extract (V U Q : ℝ[X]) (hv : V ≠ 0) (hq : Squarefree Q)
    (h : V^2 ∣ U^2 * Q) : V ∣ U := by
  induction V using WfDvdMonoid.induction_on_irreducible generalizing U with
  | zero => contradiction
  | unit _ hu => exact hu.dvd
  | mul z p hz hp ih =>
    have hp2 : p^(1+1) ∣ U^2 * Q := dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_right p z) 2) h
    have hp1 := Squarefree.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_left hq hp.prime hp2
    rw [pow_one] at hp1
    obtain ⟨u,rfl⟩ := hp.prime.dvd_of_dvd_pow hp1
    rw [mul_pow, mul_pow, mul_assoc] at h
    exact mul_dvd_mul_left p (ih u hz ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp.ne_zero)).mp h))

variable {K : Type} [Field K] [CharZero K]

/-- The squarefree part can also be chosen over the base field. -/
theorem descend_squarefree (ι : K →+* ℝ) (R : K[X]) (hr : R ≠ 0)
    (U Q : ℝ[X]) (hq : Squarefree Q)
    (hz : Q.eval 0 ≠ 0) (c : ℝ) (hc : 0 < c)
    (he : R.map ι = C c⁻¹ * U^2 * Q) :
    ∃ V W : K[X], R = V^2 * W ∧ Squarefree W ∧ W.natDegree = Q.natDegree ∧ W.eval 0 ≠ 0 := by
  obtain ⟨V,W,hw,hs⟩ := exists_sq_mul_squarefree R
  refine ⟨V,W,hw.symm,hs,?_⟩
  have hv : V ≠ 0 := by
    intro e
    exact hr (by rw [← hw, e]; simp)
  have hv' : V.map ι ≠ 0 := by simpa using hv
  have hs' : Squarefree (W.map ι) :=
    ((PerfectField.separable_iff_squarefree.mpr hs).map (f := ι)).squarefree
  let T := C (Real.sqrt c⁻¹) * U
  have h : (V.map ι)^2 * W.map ι = T^2 * Q := by
    rw [← Polynomial.map_pow, ← Polynomial.map_mul, hw, he]
    simp only [T, mul_pow, ← map_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le)]
  obtain ⟨u,hu⟩ := sq_dvd_extract (V.map ι) T Q hv' hq ⟨_,h.symm⟩
  rw [hu, mul_pow, mul_assoc] at h
  have e := mul_left_cancel₀ (pow_ne_zero 2 hv') h
  have hu' : IsUnit u := hs' u ⟨Q, by rw [e, pow_two]⟩
  constructor
  · rw [← natDegree_map_eq_of_injective ι.injective, e, natDegree_mul (hu'.pow 2).ne_zero hq.ne_zero,
      natDegree_eq_zero_of_isUnit (hu'.pow 2), zero_add]
  · intro h0
    have bad : (W.map ι).eval (ι 0) = 0 := by rw [eval_map_apply, h0, map_zero]
    rw [e, map_zero, eval_mul, eval_pow] at bad
    exact (mul_ne_zero (pow_ne_zero 2 (hu'.map (evalRingHom (0:ℝ))).ne_zero) hz) bad

end A245046
#print axioms A245046.descend_squarefree
