import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace A356856Audit

def validFactor (p : Int × Int) : Prop := 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ 0 < p.2

noncomputable def factor (p : Int × Int) : ℝ := (p.1 : ℝ) / (p.2 : ℝ)

noncomputable def exactProduct (l : List (Int × Int)) : ℝ := (l.map factor).prod

def roundedProduct (l : List (Int × Int)) (start : Int) : Int :=
  l.foldl (fun n p => n * p.1 / p.2) start

theorem factor_bounds {p : Int × Int} (h : validFactor p) :
    0 ≤ factor p ∧ factor p ≤ 1 := by
  have hn : (0 : ℝ) ≤ p.1 := by exact_mod_cast h.1
  have hd : (0 : ℝ) < p.2 := by exact_mod_cast h.2.2
  have hnd : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast h.2.1
  exact ⟨div_nonneg hn hd.le, (div_le_one hd).2 hnd⟩

theorem exactProduct_bounds (l : List (Int × Int)) (h : ∀ p ∈ l, validFactor p) :
    0 ≤ exactProduct l ∧ exactProduct l ≤ 1 := by
  induction l with
  | nil => simp [exactProduct]
  | cons p l ih =>
    have hp := factor_bounds (h p (by simp))
    have hl := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simp only [exactProduct, List.map_cons, List.prod_cons] at *
    exact ⟨mul_nonneg hp.1 hl.1, mul_le_one₀ hp.2 hl.1 hl.2⟩

theorem step_rounding (n : Int) {p : Int × Int} (h : validFactor p) :
    ((n * p.1 / p.2 : Int) : ℝ) ≤ (n : ℝ) * factor p ∧
      (n : ℝ) * factor p < ((n * p.1 / p.2 : Int) : ℝ) + 1 := by
  have he : ⌊(n : ℝ) * factor p⌋ = n * p.1 / p.2 := by
    rw [factor, ← mul_div_assoc, ← Int.cast_mul, Int.floor_div_cast_of_nonneg h.2.2.le,
      Int.floor_intCast]
  rw [← he]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

/-- At most one unit of accumulated error per rounded multiplication by
a rational factor in [0,1], uniformly in the integral starting value. -/
theorem roundedProduct_bounds (l : List (Int × Int)) (start : Int)
    (h : ∀ p ∈ l, validFactor p) :
    (roundedProduct l start : ℝ) ≤ (start : ℝ) * exactProduct l ∧
      (start : ℝ) * exactProduct l ≤ (roundedProduct l start : ℝ) + l.length := by
  induction l generalizing start with
  | nil => simp [roundedProduct, exactProduct]
  | cons p l ih =>
    have hp := h p (by simp)
    have hl (q) (hq : q ∈ l) : validFactor q := h q (List.mem_cons_of_mem p hq)
    have hbound := exactProduct_bounds l hl
    have hstep := step_rounding start hp
    have hi := ih (start * p.1 / p.2) hl
    change (roundedProduct l (start * p.1 / p.2) : ℝ) ≤
        (start : ℝ) * (factor p * exactProduct l) ∧
      (start : ℝ) * (factor p * exactProduct l) ≤
        (roundedProduct l (start * p.1 / p.2) : ℝ) + ((l.length + 1 : Nat) : ℝ)
    rw [← mul_assoc, Nat.cast_add, Nat.cast_one]
    constructor
    · exact hi.1.trans (mul_le_mul_of_nonneg_right hstep.1 hbound.1)
    · have hm := mul_le_mul_of_nonneg_right hstep.2.le hbound.1
      rw [add_mul, one_mul] at hm
      linarith [hi.2, hbound.2]

#print axioms roundedProduct_bounds

end A356856Audit
