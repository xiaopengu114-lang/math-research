import Local
import OAI.NumberTheory.Beal.Cyclic.Score
import OAI.NumberTheory.Beal.Numerics

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
open Shape

set_option maxHeartbeats 500000
noncomputable section
namespace A309027

variable {l : ℕ} [Fact l.Prime]

abbrev loc (l : ℕ) [Fact l.Prime] (t : PadicAlgCl l) (d : ℝ) : Prop :=
  square.Local ⟨l, Fact.out⟩ (12/5) t d

theorem inactive {t : PadicAlgCl l} {m D : ℝ} (hne : l ≠ 2)
    (h : JExact t m (m-D)) (hD : 0 ≤ D) :
    loc l t (min 0 (-D+|m|/2)) := by
  refine Local.inactive h hD ?_
  simp [Shape.vd, Shape.wild, Shape.n,hne]

theorem inactiveZero {t : PadicAlgCl l} (hne : l ≠ 2) (h : JExact t 0 0) :
    loc l t 0 := by
  have hh := inactive hne (D:=0) (by simpa using h) (by norm_num)
  norm_num at hh
  exact hh

theorem inactiveSmall {t : PadicAlgCl l} {m : ℝ} (hne : l ≠ 2)
    (h : JExact t m (m-1)) (hm : 2 ≤ m) :
    loc l t 0 := by
  apply Local.mono (inactive hne h (by norm_num))
  rw [abs_of_nonneg (by linarith)]
  exact le_min le_rfl (by linarith)

theorem inactiveHalf {t : PadicAlgCl l} (hne : l ≠ 2)
    (h : JExact t (1/2) (1/2-1)) : loc l t (-3/4) := by
  have hh := inactive hne h (by norm_num)
  norm_num at hh
  convert hh using 1 <;> ring

def scoreAt (b : Bool) (m : ℝ) : ℝ :=
  Shape.score (12/5) (square.weightLog b) m (m-1)

theorem active {t : PadicAlgCl l} {m : ℝ} (hne : l ≠ 2) (b : Bool)
    (hm : 1 ≤ m) (h : JBound (t - ε b) m (m-1)) :
    loc l t (scoreAt b m) := by
  refine Local.active b m (m-1) h ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [Shape.vd,Shape.wild,Shape.n,Shape.vf,Shape.depth,hne,scoreAt]
  all_goals linarith

theorem score_sum {m : ℝ} (hm : 11 ≤ m) :
    (6/5)*m ≤ scoreAt true m + scoreAt false m := by
  have hr : (0:ℝ) < m := by linarith
  have hsqrt : (1.54275:ℝ)*m ≤ Real.sqrt (12/5) * Real.sqrt (m^2-1) := by
    have hpos : 0 ≤ m^2-1 := by nlinarith
    have h0 : 0 ≤ Real.sqrt (12/5) * Real.sqrt (m^2-1) := by positivity
    have h1 : 0 ≤ (1.54275:ℝ)*m := by positivity
    apply le_of_not_gt
    intro hz
    have hs := mul_pos (sub_pos.mpr hz) (show 0 < (1.54275:ℝ)*m + Real.sqrt (12/5)*Real.sqrt (m^2-1) by linarith)
    have hsq : ((1.54275:ℝ)*m)^2 > (Real.sqrt (12/5)*Real.sqrt (m^2-1))^2 := by nlinarith only [hs]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12/5), Real.sq_sqrt hpos] at hsq
    nlinarith [sq_nonneg (m-11)]
  have hcoef : (0.84089:ℝ) ≤ Real.exp (-(Real.log 2 / 2)/2) := by beal_num
  have hh : 0 ≤ Real.sqrt (12/5) * Real.sqrt (m^2-1) := by positivity
  simp only [scoreAt,Shape.score,Shape.weightLog,Bool.false_eq_true,neg_zero,zero_div,Real.exp_zero,one_mul]
  rw [show (m-1)*(2*m-(m-1)) = m^2-1 by ring]
  have h1 := mul_le_mul_of_nonneg_right hcoef hh
  have h2 := mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0:ℝ) ≤ 0.84089)
  rw [mul_assoc (Real.exp _)]
  have h3 : (2.84:ℝ)*m ≤ 1.54275*m + 0.84089*(1.54275*m) := by
    nlinarith only [hr]
  have h4 := add_le_add hsqrt (h2.trans h1)
  have h5 := h3.trans h4
  norm_num at h5 ⊢
  linarith only [h5]

theorem jetSplit {u v : PadicAlgCl l} {M : ℝ}
    (hu : JBound u 0 0) (hv : JBound v 0 0) (hs : u+v=1)
    (hp : JExact (u*v) M (M-1)) :
    (JExact u M (M-1) ∧ JExact v 0 0) ∨ (JExact v M (M-1) ∧ JExact u 0 0) := by
  obtain ⟨a,ha⟩ := VExact.exists (p:=l) (left_ne_zero_of_mul hp.val.ne)
  obtain ⟨b,hb⟩ := VExact.exists (p:=l) (right_ne_zero_of_mul hp.val.ne)
  have ha0 := ha.bound_iff.mp hu.val
  have hb0 := hb.bound_iff.mp hv.val
  have hab := (ha.mul hb).unique hp.val
  have hmin := ha.bound.add_min hb.bound
  rw [hs] at hmin
  have hm := VExact.one.bound_iff.mp hmin
  have divide {u v : PadicAlgCl l} (h : JExact (u*v) M (M-1)) (hv : JExact v 0 0) :
      JExact u M (M-1) := by
    have d := h.div_loss (hv.mono (by norm_num : (0:ℝ)-1 ≤ 0))
    rw [mul_div_cancel_right₀ _ hv.val.ne, sub_zero] at d
    exact d
  rcases le_total a b with hab' | hab'
  · have ha' : a=0 := by rw [min_eq_left hab'] at hm; linarith
    subst a
    have hu' := hu.exact ha
    exact Or.inr ⟨divide (by rw [mul_comm]; exact hp) hu',hu'⟩
  · have hb' : b=0 := by rw [min_eq_right hab'] at hm; linarith
    subst b
    have hv' := hv.exact hb
    exact Or.inl ⟨divide hp hv',hv'⟩

theorem jetSplitZero {u v : PadicAlgCl l}
    (hu : JBound u 0 0) (hv : JBound v 0 0)
    (hp : VExact l (u*v) 0) : JExact u 0 0 ∧ JExact v 0 0 := by
  obtain ⟨a,ha⟩ := VExact.exists (p:=l) (left_ne_zero_of_mul hp.ne)
  obtain ⟨b,hb⟩ := VExact.exists (p:=l) (right_ne_zero_of_mul hp.ne)
  have ha0 := ha.bound_iff.mp hu.val
  have hb0 := hb.bound_iff.mp hv.val
  have hab := (ha.mul hb).unique hp
  have h0 : a=0 ∧ b=0 := ⟨by linarith,by linarith⟩
  rw [h0.1] at ha
  rw [h0.2] at hb
  exact ⟨hu.exact ha,hv.exact hb⟩

theorem rootZero {t : PadicAlgCl l} (hne : l ≠ 2) (h : JExact (t^2) 0 0) :
    JExact t 0 0 := by
  have hh := sqrtJet (d:=0) (by simpa using h) (twoUnit hne).val
  norm_num at hh
  exact hh

theorem rootLoss {t : PadicAlgCl l} {M : ℝ} (hne : l ≠ 2)
    (h : JExact (t^2) M (M-1)) : JExact t (M/2) (M/2-1) := by
  simpa using sqrtJet h (twoUnit hne).val

theorem nearPair {t : PadicAlgCl l} {M : ℝ} (hne : l ≠ 2) (hm : 11 ≤ M)
    (h : JExact (t^2-1) M (M-1)) :
    ∃ d e, loc l t d ∧ loc l (-t) e ∧ (6/5)*M ≤ d+e := by
  have hh := h.peel_sq_one (twoUnit hne).val (by linarith) (by linarith)
  simp only [sub_zero] at hh
  rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · refine ⟨scoreAt true M,scoreAt false M,?_,?_,score_sum hm⟩
    · exact active hne true (by linarith) (by simpa [ε] using h1.bound)
    · apply active hne false (by linarith)
      simpa [ε,sub_neg_eq_add,show -t+1= -(t-1) by ring] using h1.neg.bound
  · refine ⟨scoreAt false M,scoreAt true M,?_,?_,by rw [add_comm];exact score_sum hm⟩
    · exact active hne false (by linarith) (by simpa [ε] using h1.bound)
    · apply active hne true (by linarith)
      simpa [ε,show -t-1= -(t+1) by ring] using h1.neg.bound

end A309027

