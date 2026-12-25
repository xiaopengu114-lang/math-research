import DyadicSine

/-!
An extension of the open-window proof to any mixture of sine and cosine.
This file depends only on the accompanying DyadicSine and its Mathlib imports.
-/
noncomputable section
namespace MO420694
open Real Filter Set

def wave (t : Bool) (x : ℝ) : ℝ := if t then cos x else sin x

theorem visit_wave (t : Bool) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (B : ℕ) : ∃ h : ℕ, B < h ∧ a < wave t (h : ℝ)^2 ∧ wave t (h : ℝ)^2 < b := by
  cases t
  · exact visit ha hab hb B
  · obtain ⟨h,hh,l,u⟩ := visit (a := 1-b) (b := 1-a) (by linarith)
      (by linarith) (by linarith) B
    refine ⟨h,hh,?_⟩
    change a < cos (h:ℝ)^2 ∧ cos (h:ℝ)^2 < b
    constructor <;> linarith [sin_sq_add_cos_sq (h:ℝ)]

/-- A small sine preserves both colours. A small cosine swaps the old colours. -/
theorem transport (t v : Bool) (x y : ℝ) :
    |wave t (x+y)^2 - wave (if v then !t else t) x^2| ≤ |wave v y| := by
  have aa : sin (x+y)^2 - sin x^2 = sin (x+y+x) * sin y := by
    calc
      _ = sin (x+y+x) * sin (x+y-x) := by
        rw [sin_add (x+y), sin_sub (x+y)]
        linear_combination sin x ^ 2 * (sin_sq_add_cos_sq (x+y)) -
          sin (x+y) ^ 2 * (sin_sq_add_cos_sq x)
      _ = _ := by rw [add_sub_cancel_left]
  have bb : cos (x+y)^2 - sin x^2 = cos (x+y+x) * cos y := by
    calc
      _ = cos (x+y+x) * cos (x+y-x) := by
        rw [cos_add (x+y), cos_sub (x+y)]
        linear_combination sin x ^ 2 * (sin_sq_add_cos_sq (x+y)) -
          cos (x+y) ^ 2 * (sin_sq_add_cos_sq x)
      _ = _ := by rw [add_sub_cancel_left]
  have sa : |sin (x+y)^2 - sin x^2| ≤ |sin y| := by
    rw [aa,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  have sb : |cos (x+y)^2 - sin x^2| ≤ |cos y| := by
    rw [bb,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
  cases v <;> cases t
  · exact sa
  · change |cos (x+y)^2 - cos x^2| ≤ |sin y|
    rw [show cos (x+y)^2 - cos x^2 = -(sin (x+y)^2 - sin x^2) by
        linarith [sin_sq_add_cos_sq (x+y),sin_sq_add_cos_sq x],abs_neg]
    exact sa
  · change |sin (x+y)^2 - cos x^2| ≤ |cos y|
    rw [show sin (x+y)^2 - cos x^2 = -(cos (x+y)^2 - sin x^2) by
        linarith [sin_sq_add_cos_sq (x+y),sin_sq_add_cos_sq x],abs_neg]
    exact sb
  · exact sb

def ww (t : Bool) (d k : ℕ) : ℝ := 2^d * wave t ((k:ℝ)-d)^2

theorem move (t v : Bool) (d k h : ℕ) :
    |ww t d (k+h) - ww (if v then !t else t) d k| ≤
      (2:ℝ)^d * |wave v (h:ℝ)| := by
  unfold ww
  rw [Nat.cast_add,show (k:ℝ)+h-d=k-d+(h:ℝ) by ring, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : (0:ℝ)<2^d)]
  exact mul_le_mul_of_nonneg_left (transport t v _ _) (by positivity)

/-- Mix sine and cosine in any finite family of open windows in (0,1). Some fixed offsets
visit all of them simultaneously, at arbitrarily late integer times. -/
theorem joint_windows {r : ℕ} (v : Fin r → Bool) (a b : Fin r → ℝ)
    (ok : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) :
    ∃ d : Fin r → ℕ, ∀ B : ℕ, ∃ k : ℕ, B < k ∧
      ∀ i, d i < k ∧ a i < ww (v i) (d i) k ∧ ww (v i) (d i) k < b i := by
  induction r with
  | zero =>
    exact ⟨Fin.elim0, fun B => ⟨B+1, by omega, fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    let ε (i : Fin n) := (b i.succ - a i.succ) / 3
    have ep (i : Fin n) : 0 < ε i := by
      exact div_pos (sub_pos.mpr (ok i.succ).2.1) (by norm_num)
    obtain ⟨d,hd⟩ := ih (fun i => if v 0 then !(v i.succ) else v i.succ)
      (fun i => a i.succ + ε i) (fun i => b i.succ - ε i) (by
      intro i
      have h := ok i.succ
      dsimp [ε]
      constructor
      · linarith
      constructor <;> linarith)
    have late : ∀ᶠ k : ℕ in atTop, ∀ i, ((2:ℝ) ^ d i / ε i)^2 < (2:ℝ)^k := by
      rw [eventually_all]
      exact fun i => (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually
        (eventually_gt_atTop _)
    obtain ⟨N,hN⟩ := eventually_atTop.1 late
    obtain ⟨k,hkN,hk⟩ := hd N
    have hlarge (i : Fin n) : ((2:ℝ)^d i / ε i)^2 < (2:ℝ)^k :=
      hN k hkN.le i
    refine ⟨Fin.cons k d, ?_⟩
    intro B
    have den : 0 < (2:ℝ)^k := by positivity
    have bd : b 0 / (2:ℝ)^k < 1 := by
      exact (div_lt_one den).mpr ((ok 0).2.2.trans_le (one_le_pow₀ (by norm_num)))
    obtain ⟨h,hB,h1,h2⟩ := visit_wave (v 0) (div_pos (ok 0).1 den)
      (div_lt_div_of_pos_right (ok 0).2.1 den) bd B
    have htop : (2:ℝ)^k * wave (v 0) (h : ℝ)^2 < b 0 := by
      rw [mul_comm]; exact (lt_div_iff₀ den).mp h2
    refine ⟨k+h, by omega, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      refine ⟨by omega, ?_⟩
      rw [ww, Nat.cast_add, add_sub_cancel_left]
      exact ⟨by rw [mul_comm]; exact (div_lt_iff₀ den).mp h1, htop⟩
    · rw [Fin.cons_succ]
      have eps := ep j
      have small : (2:ℝ)^d j * |wave (v 0) (h : ℝ)| < ε j := by
        have hsq : ((2:ℝ)^d j / ε j * |wave (v 0) (h : ℝ)|)^2 < 1 := by
          rw [mul_pow, sq_abs]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hlarge j).le (sq_nonneg _))
            (htop.trans (ok 0).2.2)
        have hh : (2:ℝ)^d j / ε j * |wave (v 0) (h : ℝ)| < 1 := by nlinarith
        rw [div_mul_eq_mul_div] at hh
        exact (div_lt_one eps).mp hh
      have hs := abs_lt.mp ((move (v j.succ) (v 0) (d j) k h).trans_lt small)
      obtain ⟨hj,ha,hb⟩ := hk j
      exact ⟨by omega, by linarith [hs.1], by linarith [hs.2]⟩


/-- For any prescribed r, the same arbitrarily late open dyadic interval
contains at least r distinct values from each positive-index sequence. -/
theorem joint (r B : ℕ) :
    ∃ k : ℕ, B < k ∧ ∀ t : Bool,
      (r : ENat) ≤
        (((fun n : ℕ => wave t (n:ℝ) ^ 2 / (2:ℝ)^n) '' Ioi 0) ∩
          Ioo (1 / (2:ℝ)^(k+1)) (1 / (2:ℝ)^k)).encard := by
  let m := r+r
  let v (i : Fin m) := decide (r ≤ i.val)
  let D : ℝ := 2*m + 2
  have dp : 0 < D := by unfold D; positivity
  let a (i : Fin m) := ((m:ℝ) + 1 + i.val) / D
  let b (i : Fin m) := ((m:ℝ) + 2 + i.val) / D
  have low (i : Fin m) : 1/2 ≤ a i := by
    unfold a
    rw [le_div_iff₀ dp]
    unfold D
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have ok (i : Fin m) : 0 < a i ∧ a i < b i ∧ b i < 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (low i), ?_, ?_⟩
    · exact (div_lt_div_of_pos_right (by linarith : (m:ℝ) + 1 + i.val < m + 2 + i.val) dp)
    · have hi : (i.val:ℝ) < m := by exact_mod_cast i.isLt
      rw [show b i = ((m:ℝ)+2+i.val)/D from rfl,div_lt_one dp]
      unfold D
      linarith
  obtain ⟨d,hd⟩ := joint_windows v a b ok
  obtain ⟨k,hB,hk⟩ := hd B
  refine ⟨k,hB,?_⟩
  intro t
  let emb (i : Fin r) : Fin m := ⟨if t then r+i.val else i.val,by
    dsimp [m]
    split <;> omega⟩
  have mono : StrictMono emb := by
    intro i j hij
    change (emb i).val < (emb j).val
    simp only [emb]
    split <;> omega
  have label (i : Fin r) : v (emb i) = t := by
    cases t <;> simp [v,emb]
  have use (i : Fin r) :
      d (emb i) < k ∧ a (emb i) < ww t (d (emb i)) k ∧ ww t (d (emb i)) k < b (emb i) := by
    simpa only [label i] using hk (emb i)
  let f (i : Fin r) := ww t (d (emb i)) k / 2^k
  have kp : 0 < (2:ℝ)^k := by positivity
  have hm : StrictMono f := by
    intro i j hij
    have h : (emb i).val + 1 ≤ (emb j).val := mono hij
    have h' : ((emb i).val:ℝ) + 1 ≤ (emb j).val := by exact_mod_cast h
    have h'' : b (emb i) ≤ a (emb j) := by
      unfold a b
      exact div_le_div_of_nonneg_right (by linarith) dp.le
    exact div_lt_div_of_pos_right
      (((use i).2.2.trans_le h'').trans (use j).2.1) kp
  have map : MapsTo f univ
      (((fun n : ℕ => wave t (n:ℝ) ^ 2 / (2:ℝ)^n) '' Ioi 0) ∩
          Ioo (1 / (2:ℝ)^(k+1)) (1 / (2:ℝ)^k)) := by
    intro i _
    obtain ⟨hdi,hl,hu⟩ := use i
    constructor
    · refine ⟨k - d (emb i), Nat.sub_pos_of_lt hdi, ?_⟩
      dsimp only [f, ww]
      rw [Nat.cast_sub hdi.le, pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hdi.le]
      field_simp
    · constructor
      · rw [show 1 / (2:ℝ)^(k+1) = (1 / 2) / 2^k by rw [pow_succ]; field_simp]
        exact (div_lt_div_of_pos_right ((low _).trans_lt hl) kp)
      · exact div_lt_div_of_pos_right (hu.trans (ok _).2.2) kp
  simpa using encard_le_encard_of_injOn map hm.injective.injOn

def countZ (f : ℝ → ℝ) (k : ℤ) : ENat :=
  (Set.range (fun n : ℤ => f (n : ℝ) ^ 2 / (2:ℝ)^n) ∩
     Set.Icc (1 / (2:ℝ)^(k+1)) (1 / (2:ℝ)^k)).encard

theorem joint_integer (r B : ℕ) :
    ∃ k : ℤ, (B:ℤ) < k ∧ (r:ENat) ≤ countZ Real.sin k ∧ (r:ENat) ≤ countZ Real.cos k := by
  obtain ⟨k,hk,h⟩ := joint r B
  have each (t : Bool) : (r:ENat) ≤ countZ (wave t) k := by
    apply (h t).trans
    unfold countZ
    apply encard_mono
    rintro y ⟨⟨n,_,rfl⟩,lo,hi⟩
    refine ⟨⟨(n:ℤ),by simp⟩,?_⟩
    rw [← Nat.cast_succ, zpow_natCast, zpow_natCast]
    exact ⟨lo.le,hi.le⟩
  exact ⟨k,by exact_mod_cast hk,each false,each true⟩

end MO420694
end

#print axioms MO420694.joint_windows
#print axioms MO420694.joint
#print axioms MO420694.joint_integer
