import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A direct proof of unbounded occupancy, for natural indices and open intervals.
There is no Diophantine hypothesis in this file.
-/

noncomputable section
namespace MO420694
open Real Filter Set

/-- Arbitrarily large integer times at which the sine squared lies between
two prescribed interior values. -/
theorem visit {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (B : ℕ) :
    ∃ h : ℕ, B < h ∧ a < sin (h : ℝ)^2 ∧ sin (h : ℝ)^2 < b := by
  let A := arcsin (√a)
  let C := arcsin (√b)
  have hb0 : 0 < b := ha.trans hab
  have ha0 : 0 < √a := Real.sqrt_pos.2 ha
  have hb1 : √b < 1 := by
    have := Real.sq_sqrt hb0.le
    nlinarith [Real.sqrt_nonneg b]
  have hA : 0 < A := arcsin_pos.mpr ha0
  have hAC : A < C := arcsin_lt_arcsin (by linarith : -1 ≤ √a)
    (Real.sqrt_lt_sqrt ha.le hab) hb1.le
  have hC : C ≤ π / 2 := arcsin_le_pi_div_two _
  have hgap : 0 < C - A := sub_pos.mpr hAC
  obtain ⟨N, hN⟩ := exists_nat_gt (π / (C - A))
  have hNp : 0 < N := Nat.cast_pos.mp (lt_trans (by positivity) hN)
  let u := B+1
  let ξ := (u : ℝ) * π⁻¹
  have hi : Irrational ξ := irrational_pi.inv.natCast_mul (by unfold u; omega)
  obtain ⟨r, hr, _, he⟩ := Real.exists_nat_abs_mul_sub_round_le ξ hNp
  let m := round ((r : ℝ) * ξ)
  let p := r * u
  let δ := |(p : ℝ) - (m : ℝ)*π|
  have hid : δ = |(r : ℝ)*ξ - (m : ℝ)| * π := by
    unfold δ p ξ
    rw [← abs_of_pos pi_pos, ← abs_mul]
    simp only [abs_of_pos pi_pos, Nat.cast_mul]
    congr 1
    field_simp
  have hδ : 0 < δ := by
    rw [hid]
    exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr ((hi.natCast_mul hr.ne').ne_int m))) pi_pos
  have hδ' : δ < C - A := by
    rw [hid]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right he pi_pos.le) ?_
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ (by positivity : (0:ℝ) < N+1)]
    nlinarith [(div_lt_iff₀ hgap).mp hN]
  let j := ⌊A/δ⌋₊ + 1
  have hjl : A < j * δ := by
    rw [← div_lt_iff₀ hδ]
    simp only [j, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hju : (j : ℝ) * δ < C := by
    have hh := (le_div_iff₀ hδ).mp (Nat.floor_le (show 0 ≤ A/δ by positivity))
    simp only [j, Nat.cast_add, Nat.cast_one]
    nlinarith
  refine ⟨j*p, ?_, ?_⟩
  · have hp : u ≤ p := Nat.le_mul_of_pos_left _ hr
    exact lt_of_lt_of_le (show B < p from hp) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have eq : sin ((j*p : ℕ) : ℝ)^2 = sin ((j : ℝ)*δ)^2 := by
    have hh : (j:ℝ)*δ = |((j*p : ℕ) : ℝ) - (((j:ℤ)*m : ℤ) : ℝ)*π| := by
      simp only [δ, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      rw [mul_assoc (j : ℝ) (m:ℝ) π, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ ↑j)]
    rw [hh]
    generalize ((j*p : ℕ) : ℝ) = x
    generalize ((j : ℤ)*m) = z
    have habs (y : ℝ) : sin |y|^2 = sin y^2 := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_nonpos hy, sin_neg, neg_sq]
    rw [habs, sin_sub_int_mul_pi, mul_pow, ← sq_abs ((-1:ℝ)^z), abs_zpow,
      abs_neg, abs_one, one_zpow, one_pow, one_mul]
  rw [eq]
  have hAm : A ∈ Icc (-(π/2)) (π/2) := ⟨by linarith, by linarith⟩
  have hCm : C ∈ Icc (-(π/2)) (π/2) := ⟨by linarith, hC⟩
  have hjm : (j:ℝ)*δ ∈ Icc (-(π/2)) (π/2) := ⟨by linarith, by linarith⟩
  have hlo := strictMonoOn_sin hAm hjm hjl
  have hhi := strictMonoOn_sin hjm hCm hju
  rw [show sin A = √a from sin_arcsin (by linarith) (by
    exact (Real.sqrt_lt_sqrt ha.le hab).le.trans hb1.le)] at hlo
  rw [show sin C = √b from sin_arcsin (by linarith [Real.sqrt_nonneg b]) hb1.le] at hhi
  constructor
  · nlinarith [sq_sqrt ha.le]
  · nlinarith [sq_sqrt hb0.le]

def wt (d : ℕ) (k : ℕ) : ℝ := (2:ℝ)^d * sin ((k:ℝ) - d)^2

theorem shift (d k h : ℕ) : |wt d (k+h) - wt d k| ≤ (2:ℝ)^d * |sin (h:ℝ)| := by
  let x := (k:ℝ)-d
  have id : sin (x+h)^2 - sin x^2 = sin (x+h+x) * sin (h:ℝ) := by
    calc
      _ = sin (x+h+x) * sin (x+h-x) := by
        rw [sin_add (x+h), sin_sub (x+h)]
        linear_combination sin x ^ 2 * (sin_sq_add_cos_sq (x+h)) -
          sin (x+h) ^ 2 * (sin_sq_add_cos_sq x)
      _ = _ := by rw [add_sub_cancel_left]
  unfold wt
  rw [Nat.cast_add, show (k:ℝ)+h-d=x+h by unfold x; ring, ← mul_sub, id, abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<2^d), abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
    (by positivity)


/-- Prescribe any finite family of open windows in (0,1). Some fixed offsets
visit all of them simultaneously, at arbitrarily late integer times. -/
theorem windows {r : ℕ} (a b : Fin r → ℝ)
    (ok : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) :
    ∃ d : Fin r → ℕ, ∀ B : ℕ, ∃ k : ℕ, B < k ∧
      ∀ i, d i < k ∧ a i < wt (d i) k ∧ wt (d i) k < b i := by
  induction r with
  | zero =>
    exact ⟨Fin.elim0, fun B => ⟨B+1, by omega, fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    let ε (i : Fin n) := (b i.succ - a i.succ) / 3
    have ep (i : Fin n) : 0 < ε i := by
      exact div_pos (sub_pos.mpr (ok i.succ).2.1) (by norm_num)
    obtain ⟨d,hd⟩ := ih (fun i => a i.succ + ε i) (fun i => b i.succ - ε i) (by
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
    obtain ⟨h,hB,h1,h2⟩ := visit (div_pos (ok 0).1 den)
      (div_lt_div_of_pos_right (ok 0).2.1 den) bd B
    have htop : (2:ℝ)^k * sin (h : ℝ)^2 < b 0 := by
      rw [mul_comm]; exact (lt_div_iff₀ den).mp h2
    refine ⟨k+h, by omega, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      refine ⟨by omega, ?_⟩
      rw [wt, Nat.cast_add, add_sub_cancel_left]
      exact ⟨by rw [mul_comm]; exact (div_lt_iff₀ den).mp h1, htop⟩
    · rw [Fin.cons_succ]
      have eps := ep j
      have small : (2:ℝ)^d j * |sin (h : ℝ)| < ε j := by
        have hsq : ((2:ℝ)^d j / ε j * |sin (h : ℝ)|)^2 < 1 := by
          rw [mul_pow, sq_abs]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hlarge j).le (sq_nonneg _))
            (htop.trans (ok 0).2.2)
        have hh : (2:ℝ)^d j / ε j * |sin (h : ℝ)| < 1 := by nlinarith
        rw [div_mul_eq_mul_div] at hh
        exact (div_lt_one eps).mp hh
      have hs := abs_lt.mp ((shift (d j) k h).trans_lt small)
      obtain ⟨hj,ha,hb⟩ := hk j
      exact ⟨by omega, by linarith [hs.1], by linarith [hs.2]⟩


/-- Unbounded occupancy far out, counting distinct real values in open bins.
All witnesses are positive integers. -/
theorem arbitrarily_late (r B : ℕ) :
    ∃ k : ℕ, B < k ∧
      (r : ENat) ≤
        (((fun n : ℕ => sin (n:ℝ) ^ 2 / (2:ℝ)^n) '' Ioi 0) ∩
          Ioo (1 / (2:ℝ)^(k+1)) (1 / (2:ℝ)^k)).encard := by
  let D : ℝ := 2*r + 2
  have dp : 0 < D := by unfold D; positivity
  let a (i : Fin r) := ((r:ℝ) + 1 + i.val) / D
  let b (i : Fin r) := ((r:ℝ) + 2 + i.val) / D
  have low (i : Fin r) : 1/2 ≤ a i := by
    unfold a
    rw [le_div_iff₀ dp]
    unfold D
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have ok (i : Fin r) : 0 < a i ∧ a i < b i ∧ b i < 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (low i), ?_, ?_⟩
    · exact (div_lt_div_of_pos_right (by linarith : (r:ℝ) + 1 + i.val < r + 2 + i.val) dp)
    · have hi : (i.val:ℝ) < r := by exact_mod_cast i.isLt
      exact (div_lt_one dp).mpr (by unfold D; linarith)
  obtain ⟨d,hd⟩ := windows a b ok
  obtain ⟨k,hB,hk⟩ := hd B
  let f (i : Fin r) := wt (d i) k / 2^k
  have kp : 0 < (2:ℝ)^k := by positivity
  have hm : StrictMono f := by
    intro i j hij
    have h : i.val + 1 ≤ j.val := hij
    have h' : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast h
    have h'' : b i ≤ a j := div_le_div_of_nonneg_right (by linarith) dp.le
    exact div_lt_div_of_pos_right
      (((hk i).2.2.trans_le h'').trans (hk j).2.1) kp
  have map : MapsTo f univ
      (((fun n : ℕ => sin (n:ℝ) ^ 2 / (2:ℝ)^n) '' Ioi 0) ∩
          Ioo (1 / (2:ℝ)^(k+1)) (1 / (2:ℝ)^k)) := by
    intro i _
    obtain ⟨hdi,hl,hu⟩ := hk i
    constructor
    · refine ⟨k - d i, Nat.sub_pos_of_lt hdi, ?_⟩
      dsimp only [f, wt]
      rw [Nat.cast_sub hdi.le, pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hdi.le]
      field_simp
    · constructor
      · rw [show 1 / (2:ℝ)^(k+1) = (1 / 2) / 2^k by rw [pow_succ]; field_simp]
        exact div_lt_div_of_pos_right ((low i).trans_lt hl) kp
      · exact div_lt_div_of_pos_right (hu.trans (ok i).2.2) kp
  exact ⟨k,hB,by simpa using encard_le_encard_of_injOn map hm.injective.injOn⟩

/-- The integer-indexed, closed-bin formulation of the question. -/
theorem full_statement (r B : ℕ) :
    ∃ k : ℤ, (B:ℤ) < k ∧
       (r : ENat) ≤
        (Set.range (fun n : ℤ => Real.sin (n : ℝ) ^ 2 / (2:ℝ)^n) ∩
          Set.Icc (1 / (2:ℝ)^(k+1)) (1 / (2:ℝ)^k)).encard := by
  obtain ⟨k,hk,h⟩ := arbitrarily_late r B
  refine ⟨k, by exact_mod_cast hk, h.trans (encard_mono ?_)⟩
  rintro y ⟨⟨n,_,rfl⟩,lo,hi⟩
  refine ⟨⟨(n:ℤ),by simp⟩,?_⟩
  rw [← Nat.cast_succ, zpow_natCast, zpow_natCast]
  exact ⟨lo.le,hi.le⟩
/-- The negation of the proposed uniform bound in the platform statement. -/
theorem no_five_bound :
    ¬ ∀ k : ℤ,
      (Set.range (fun n : ℤ => Real.sin (n : ℝ) ^ 2 / (2:ℝ)^n) ∩
        Set.Icc (1 / (2:ℝ)^(k+1)) (1 / (2:ℝ)^k)).encard < 5 := by
  intro h
  obtain ⟨k,_,hk⟩ := full_statement 5 0
  exact (not_lt_of_ge hk) (by simpa using h k)

end MO420694
end

#print axioms MO420694.windows
#print axioms MO420694.arbitrarily_late
#print axioms MO420694.full_statement
#print axioms MO420694.no_five_bound

