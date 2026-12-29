import Archimedean
import Mathlib.NumberTheory.NumberField.Norm
open NumberField NumberField.InfinitePlace Polynomial
open scoped Classical
noncomputable section
namespace A245046
variable {F : Type} [Field F] [NumberField F]

theorem principal_product (b : 𝓞 F) :
    ((Ideal.span {b}).absNorm : ℝ) = ∏ w : InfinitePlace F, w (b:F)^w.mult := by
  rw [prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp

def polySize (W : goldenField[X]) (σ : goldenField →+* ℂ) : ℝ :=
  ∑ i ∈ Finset.range (W.natDegree + 1), ‖σ (W.coeff i)‖

theorem poly_bound (W : goldenField[X]) (σ : goldenField →+* ℂ) (x : goldenField) :
    ‖σ (W.eval x)‖ ≤ polySize W σ * (max 1 ‖σ x‖)^W.natDegree := by
  have ee : σ (W.eval x) = ∑ i ∈ Finset.range (W.natDegree+1), σ (W.coeff i) * (σ x)^i := by
    conv_lhs => rw [W.as_sum_range_C_mul_X_pow]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_mul, map_pow]
  rw [ee,polySize,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [norm_mul, norm_pow]
  have hn : i ≤ W.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hn)) (norm_nonneg _)

theorem uniform_bound (W : goldenField[X]) :
    ∃ A : ℝ, 0 < A ∧ ∀ σ : goldenField →+* ℂ, polySize W σ ≤ A := by
  have h := (Set.finite_range (polySize W)).bddAbove
  obtain ⟨M,hM⟩ := h
  exact ⟨max 1 M, lt_max_of_lt_left zero_lt_one,
    fun σ => (hM (Set.mem_range_self σ)).trans (le_max_right _ _)⟩

theorem norm_bound (W : goldenField[X]) (A : ℝ) (ha : 0 < A)
    (hA : ∀ σ : goldenField →+* ℂ, polySize W σ ≤ A)
    (σ : goldenField →+* F) (t : ℕ) (b u : 𝓞 F) (hb : b ≠ 0)
    (hu : IsUnit u) (eu : (u:F) = σ alpha) (eb : (b:F) = σ (W.eval (alpha^t))) :
    Real.log ((Ideal.span {b}).absNorm : ℝ) / Module.finrank ℚ F ≤
      (W.natDegree : ℝ) * ((t:ℝ)*Real.log phi/2) + Real.log A := by
  let g (w : InfinitePlace F) := max 1 (w ((u:F)^t))
  have hg (w : InfinitePlace F) : 0 < g w := lt_max_of_lt_left zero_lt_one
  have loc (w : InfinitePlace F) : w (b:F) ≤ A * g w ^ W.natDegree := by
    unfold g
    rw [← norm_embedding_eq, ← norm_embedding_eq, eb, eu, ← map_pow]
    exact (poly_bound W (w.embedding.comp σ) (alpha^t)).trans
      (mul_le_mul_of_nonneg_right (hA _) (by positivity))
  have norm_le : ((Ideal.span {b}).absNorm : ℝ) ≤
      A^(Module.finrank ℚ F) * (∏ w : InfinitePlace F, (g w)^w.mult)^W.natDegree := by
    rw [principal_product, ← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro w _
      exact pow_nonneg (apply_nonneg _ _) _
    intro w _
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (apply_nonneg _ _) (loc w) _
  have hp : 0 < (∏ w : InfinitePlace F, (g w)^w.mult) :=
    Finset.prod_pos fun w _ => pow_pos (hg w) _
  have hn : 0 < ((Ideal.span {b}).absNorm : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
      (show Ideal.span {b} ≠ (⊥ : Ideal (𝓞 F)) by simpa using hb)))
  have hlog := Real.log_le_log hn norm_le
  rw [Real.log_mul (pow_pos ha _).ne' (pow_pos hp _).ne', Real.log_pow, Real.log_pow] at hlog
  have fd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hx : (u:F)^2 = (u:F)+1 := by rw [eu, ← map_pow,alpha_sq,map_add,map_one]
  have val := (div_eq_iff fd.ne').mp (power_height u hu hx t)
  apply (div_le_iff₀ fd).mpr
  unfold g at hlog
  rw [val] at hlog
  linarith only [hlog]

end A245046
#print axioms A245046.norm_bound
