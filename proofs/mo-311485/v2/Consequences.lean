import Bilateral

/-! # Concrete consequences in the one-sided problem -/

noncomputable section
namespace MO311485
open Polynomial Filter Topology

variable {f : ℤ[X]}

theorem quadratic_reflection (hd : f.natDegree = 2)
    (hb : f.coeff 2 ∣ f.coeff 1) : ∃ a : ℤ, ∀ m : ℤ, f.eval (a-m) = f.eval m := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨-b,fun m => ?_⟩
  have he (x : ℤ) : f.eval x = f.coeff 0 + f.coeff 1 * x + f.coeff 2 * x^2 := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    rw [hd]
    simp [Finset.sum_range_succ]
  rw [he,he,hb]
  ring

theorem quadratic_integral_axis (disc : DiscrepancyStatement)
    (hf : Irreducible f) (hd : f.natDegree = 2)
    (hb : f.coeff 2 ∣ f.coeff 1) : Transcendental PiField (S f : ℂ) := by
  obtain ⟨a,ha⟩ := quadratic_reflection hd hb
  exact reflection_over_pi disc hf hd.ge a ha

theorem quadratic_monic (disc : DiscrepancyStatement)
    (hf : Irreducible f) (hd : f.natDegree = 2) (hm : f.Monic) :
    Transcendental PiField (S f : ℂ) := by
  apply quadratic_integral_axis disc hf hd
  have hc : f.coeff 2 = 1 := by rw [← hd]; exact hm
  rw [hc]
  exact one_dvd _

theorem even_composition (disc : DiscrepancyStatement) (g : ℤ[X])
    (hf : Irreducible (g.comp (X^2))) (hd : 2 ≤ (g.comp (X^2)).natDegree) :
    Transcendental PiField (S (g.comp (X^2)) : ℂ) := by
  apply reflection_over_pi disc hf hd 0
  intro m
  simp [eval_comp]

theorem backward_real (f : ℤ[X]) :
    ((∑' n : ℕ, 1 / ((f.eval (-((n:ℤ)+1)) : ℤ) : ℝ) : ℝ) : ℂ) = backward f := by
  rw [Complex.ofReal_tsum]
  simp only [backward,term,one_div,Complex.ofReal_inv,Complex.ofReal_intCast]

theorem paired_real (disc : DiscrepancyStatement)
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Transcendental ℚ (S f) ∨
    Transcendental ℚ (∑' n : ℕ, 1 / ((f.eval (-((n:ℤ)+1)) : ℤ) : ℝ)) := by
  rcases one_side_over_pi disc hf hd with h|h
  · exact Or.inl (real_transcendental h)
  · rw [← backward_real] at h
    exact Or.inr (real_transcendental h)

open scoped Classical in
def good (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun k =>
    Irreducible (quad k) ∧ Transcendental PiField (S (quad k) : ℂ)

theorem mem_good (sch : SchanuelStatement) {N k : ℕ} :
    k ∈ good N ↔ k ∈ Finset.Icc 1 N ∧ ¬ IsSquare k := by
  classical
  rw [good,Finset.mem_filter]
  refine and_congr_right fun _ => ⟨fun h hk => ?_,fun h => ?_⟩
  · obtain ⟨z,hz⟩ := Int.isSquare_natCast_iff.mpr hk
    have hr : (quad k).IsRoot z := by
      simp [quad,IsRoot.def,hz,sq]
    exact h.1.not_isRoot_of_natDegree_ne_one (by rw [degree_quad]; decide) hr
  · have he : ¬ IsSquare (k : ℤ) := fun hs => h (Int.isSquare_natCast_iff.mp hs)
    exact ⟨irr_quad he, quad_over_pi sch he⟩

theorem good_count (sch : SchanuelStatement) (N : ℕ) :
    (good N).card = N - Nat.sqrt N := by
  classical
  let bad := (Finset.Icc 1 N).filter IsSquare
  have hb : bad = (Finset.Icc 1 (Nat.sqrt N)).image (fun k => k*k) := by
    ext k
    simp only [bad,Finset.mem_filter,Finset.mem_Icc,Finset.mem_image]
    constructor
    · rintro ⟨⟨hk,hk'⟩,⟨a,rfl⟩⟩
      have h1 : 1 ≤ a := by
        by_contra! hn
        have he : a = 0 := by omega
        simp [he] at hk
      exact ⟨a,⟨h1, Nat.le_sqrt.mpr hk'⟩,rfl⟩
    · rintro ⟨a,⟨ha,ha'⟩,rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)),
        Nat.le_sqrt.mp ha'⟩,⟨a,rfl⟩⟩
  have hn : bad.card = Nat.sqrt N := by
    rw [hb,Finset.card_image_of_injective _ (fun _ _ h => Nat.mul_self_inj.mp h)]
    simp
  have hg : good N = (Finset.Icc 1 N).filter fun k => ¬ IsSquare k := by
    ext k
    rw [mem_good sch,Finset.mem_filter]
  have hall : bad.card + (good N).card = (Finset.Icc 1 N).card := by
    rw [hg]; exact Finset.card_filter_add_card_filter_not _
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hall
  omega

theorem good_density (sch : SchanuelStatement) :
    Tendsto (fun N : ℕ => ((good N).card : ℝ) / N) atTop (𝓝 1) := by
  have hs : Tendsto (fun N : ℕ => (Nat.sqrt N : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (m*m)] with n hn
    exact Nat.le_sqrt.mpr hn
  have ht : Tendsto (fun N : ℕ => (Nat.sqrt N : ℝ) / N) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0:ℝ))) ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hs)
    · exact Eventually.of_forall (fun n => by positivity)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hp : 0 < (Nat.sqrt n : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hn
      have hp' : 0 < (n:ℝ) := by exact_mod_cast hn
      rw [div_le_div_iff₀ hp' hp,one_mul]
      exact_mod_cast Nat.sqrt_le n
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub ht
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n:ℝ) ≠ 0 := by positivity
  rw [good_count sch,Nat.cast_sub (Nat.sqrt_le_self n),sub_div,div_self hp]

end MO311485

