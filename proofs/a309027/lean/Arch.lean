import Frame
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Analysis.Complex.Basic

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
open Shape

noncomputable section
namespace A309027.Frame

variable {x : ℤ} {Y : ℕ} {K : Type*} [Field K] [CharZero K] (f : Frame K x Y)

theorem ratio_mem [DecidableEq K] (i : Fin 4) :
    f.aFamily i / f.bFamily i ∈ f.ratioSet := by
  fin_cases i <;> simp [ratioSet,aFamily,bFamily,t,u,neg_div]

theorem ratio_nonempty [DecidableEq K] : 0 < f.ratioSet.card :=
  Finset.card_pos.mpr ⟨_, f.ratio_mem 0⟩

theorem inv_mem [DecidableEq K] {z : K} (h : z ∈ f.ratioSet) :
    z⁻¹ ∈ f.ratioSet := by
  simp only [ratioSet,Finset.mem_insert,Finset.mem_singleton] at h ⊢
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem all_good [DecidableEq K] (hY : 0 < Y) (z : K) (h : z ∈ f.ratioSet) :
    z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 := by
  have neg_good {z : K} (h : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1) :
      -z ≠ 0 ∧ -z ≠ 1 ∧ -z ≠ -1 := by
    simpa [neg_eq_iff_eq_neg] using And.intro h.1 (And.intro h.2.2 h.2.1)
  have inv_good {z : K} (h : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1) :
      z⁻¹ ≠ 0 ∧ z⁻¹ ≠ 1 ∧ z⁻¹ ≠ -1 := by
    refine ⟨inv_ne_zero h.1,fun he => h.2.1 ?_,fun he => h.2.2 ?_⟩ <;>
      simpa using congrArg Inv.inv he
  have gg := f.good hY
  simp only [ratioSet,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact gg.1
  · exact neg_good gg.1
  · exact gg.2
  · exact neg_good gg.2
  · exact inv_good gg.1
  · exact inv_good (neg_good gg.1)
  · exact inv_good gg.2
  · exact inv_good (neg_good gg.2)

theorem signs {v z : K} (h : v^2=z^2) : v=z ∨ v= -z := by
  have e : (v-z)*(v+z)=0 := by linear_combination h
  rcases mul_eq_zero.mp e with h|h
  · left; linear_combination h
  · right; linear_combination h

theorem stable [DecidableEq K] (σ : K →+* K) (z : K) (hz : z ∈ f.ratioSet) :
    σ z ∈ f.ratioSet := by
  have ht := f.orbit (f.map σ)
  have hu := f.orbit_u (f.map σ)
  have vt : (f.map σ).t = σ f.t := by simp [map,t]
  have vu : (f.map σ).u = σ f.u := by simp [map,u]
  rw [vt] at ht
  rw [vu] at hu
  have st : σ f.t = f.t ∨ σ f.t = -f.t ∨ σ f.t = f.u ∨ σ f.t = -f.u := by
    rcases ht with h|h
    · exact (signs h).imp_right Or.inl
    · exact Or.inr (Or.inr (signs h))
  have su : σ f.u = f.t ∨ σ f.u = -f.t ∨ σ f.u = f.u ∨ σ f.u = -f.u := by
    rcases hu with h|h
    · exact (signs h).imp_right Or.inl
    · exact Or.inr (Or.inr (signs h))
  have hmt : σ f.t ∈ f.ratioSet := by rcases st with h|h|h|h <;> simp [ratioSet,h]
  have hnt : -σ f.t ∈ f.ratioSet := by rcases st with h|h|h|h <;> simp [ratioSet,h]
  have hmu : σ f.u ∈ f.ratioSet := by rcases su with h|h|h|h <;> simp [ratioSet,h]
  have hnu : -σ f.u ∈ f.ratioSet := by rcases su with h|h|h|h <;> simp [ratioSet,h]
  simp only [ratioSet,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hmt
  · simpa using hnt
  · exact hmu
  · simpa using hnu
  · simpa using f.inv_mem hmt
  · simpa using f.inv_mem hnt
  · simpa using f.inv_mem hmu
  · simpa using f.inv_mem hnu

theorem complexSize (f : Frame ℂ x Y) (hY : 0 < Y) :
    ‖f.a‖^4 = (3:ℝ)*Y ∧ ‖f.c‖^4 = (3:ℝ)*Y ∧ ‖f.b‖^4=32 := by
  have hs := congrArg Complex.re f.hs
  have hi := congrArg Complex.im f.hs
  simp [pow_two,Complex.mul_re] at hs
  simp [pow_two,Complex.mul_im] at hi
  have hr : f.s.re=0 := by
    by_contra h
    have : f.s.im=0 := by
      rcases mul_eq_zero.mp (show f.s.re * f.s.im=0 by linarith) with h'|h'
      · contradiction
      · exact h'
    rw [this] at hs
    nlinarith
  have hsi : f.s.im^2=8 := by rw [hr] at hs; nlinarith
  have hx := congrArg Complex.re f.eqn
  simp [pow_two,Complex.mul_re] at hx
  have s1 : ‖(x:ℂ)+f.s‖^2 = (3:ℝ)*Y := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply,hr]
    nlinarith
  have s2 : ‖-(x:ℂ)+f.s‖^2 = (3:ℝ)*Y := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply,hr]
    nlinarith
  have s3 : ‖(2:ℂ)*f.s‖^2=32 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,hr]
    nlinarith
  refine ⟨?_,?_,?_⟩
  · rwa [← f.ha,norm_pow,← pow_mul] at s1
  · rwa [← f.hc,norm_pow,← pow_mul] at s2
  · rwa [← f.hb,norm_pow,← pow_mul] at s3

theorem archBound (f : Frame ℂ x Y) (hY : 0 < Y) (hH : 100 ≤ Real.log Y) :
    ∀ i : Fin 4, log (‖f.aFamily i‖^((2:ℝ)/square.n) + ‖f.bFamily i‖^((2:ℝ)/square.n)) ≤
       log Y/4+1/2 := by
  have hsize := f.complexSize hY
  let R := exp (log Y/4)
  have hR : 0 < R := by unfold R; positivity
  have hR4 : R^4 = Y := by
    dsimp [R]
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (4:ℝ)*(log Y/4)=log Y by ring,Real.exp_log (by exact_mod_cast hY)]
  have ha : ‖f.a‖ ≤ (4/3)*R := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [hsize.1,mul_pow,hR4]
    nlinarith [show 0 ≤ (Y:ℝ) by positivity]
  have hc : ‖f.c‖ ≤ (4/3)*R := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [hsize.2.1,mul_pow,hR4]
    nlinarith [show 0 ≤ (Y:ℝ) by positivity]
  have hb : ‖f.b‖ ≤ 3 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
    rw [hsize.2.2]
    norm_num
  have hbig : 18 ≤ R := by
    apply (show (18:ℝ) ≤ exp 25 by beal_num).trans
    exact exp_le_exp.mpr (by linarith)
  intro i
  have hsum : ‖f.aFamily i‖+‖f.bFamily i‖ ≤ (3/2)*R := by
    fin_cases i <;> simp [aFamily,bFamily] <;> linarith
  have hbpos : 0 < ‖f.b‖ := norm_pos_iff.mpr f.b_ne
  simp only [Shape.n,Nat.cast_ofNat,show (2:ℝ)/2=1 by norm_num,Real.rpow_one]
  apply (Real.log_le_log (by simpa [bFamily] using add_pos_of_nonneg_of_pos (norm_nonneg (f.aFamily i)) hbpos) hsum).trans
  rw [Real.log_mul (by norm_num) hR.ne']
  change log (3/2:ℝ) + log (exp (log Y/4)) ≤ _
  rw [Real.log_exp]
  have hlog : log (3/2:ℝ) ≤ 1/2 := by beal_num
  linarith

end A309027.Frame
