import Golden
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-! Exact normalized archimedean height of a power of a golden unit. -/
open NumberField NumberField.InfinitePlace
open scoped Classical

namespace A245046
variable {F : Type} [Field F] [NumberField F]

theorem conjugate_abs (z : ℂ) (h : z^2 = z+1) :
    ‖z‖ = phi ∨ ‖z‖ = phi⁻¹ := by
  have hh : (phi : ℂ)^2 = phi + 1 := by exact_mod_cast phi_sq
  have hp : 0 < phi := lt_trans zero_lt_one phi_gt_one
  have e : (z - phi)*(z - (1-phi)) = 0 := by linear_combination h - hh
  rcases mul_eq_zero.mp e with h₁|h₂
  · left
    rw [sub_eq_zero.mp h₁, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  · right
    rw [sub_eq_zero.mp h₂, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr phi_gt_one)]
    rw [← one_div]
    apply (eq_div_iff hp.ne').mpr
    nlinarith [phi_sq]

theorem local_golden (x : F) (hx : x^2=x+1) (w : InfinitePlace F) (t : ℕ) :
    (max 1 (w (x^t)))^2 = phi^t * w (x^t) := by
  have hz : (w.embedding x)^2 = w.embedding x + 1 := by
    simpa using congrArg w.embedding hx
  rw [map_pow, ← norm_embedding_eq]
  have hp : 0 < phi := lt_trans zero_lt_one phi_gt_one
  rcases conjugate_abs _ hz with e|e
  · rw [e,max_eq_right (one_le_pow₀ phi_gt_one.le),pow_two]
  · rw [e, max_eq_left (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ phi_gt_one.le)),
      inv_pow, mul_inv_cancel₀ (by positivity),one_pow]

theorem height_product (u : 𝓞 F) (hu : IsUnit u) (hx : (u:F)^2=(u:F)+1) (t : ℕ) :
    (∏ w : InfinitePlace F, (max 1 (w ((u:F)^t)))^w.mult)^2 =
      (phi^t)^(Module.finrank ℚ F) := by
  have prod : (∏ w : InfinitePlace F, w ((u:F)^t)^w.mult) = 1 := by
    rw [prod_eq_abs_norm]
    simpa using congrArg (fun r : ℚ => (r:ℝ)) (NumberField.Units.norm F (hu.unit^t))
  rw [← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [← mul_one (∏ w : InfinitePlace F, (phi^t)^w.mult), ← prod, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro w _
  rw [← mul_pow, ← local_golden _ hx, ← pow_mul, ← pow_mul, Nat.mul_comm]

end A245046
#print axioms A245046.height_product

theorem A245046.power_height {F : Type} [Field F] [NumberField F] (u : 𝓞 F) (hu : IsUnit u)
    (hx : (u:F)^2=(u:F)+1) (t : ℕ) :
    Real.log (∏ w : InfinitePlace F, (max 1 (w ((u:F)^t)))^w.mult) /
      (Module.finrank ℚ F : ℝ) = (t : ℝ) * Real.log A245046.phi / 2 := by
  have h := congrArg Real.log (A245046.height_product u hu hx t)
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at h
  push_cast at h
  have hn : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  apply (div_eq_iff hn.ne').mpr
  linarith only [h]
#print axioms A245046.power_height

