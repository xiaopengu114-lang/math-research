import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
The real-rotation part of MO495186. The dyadic bounds are inputs to these
theorems, independently certified in the accompanying exact-arithmetic script.
This file does not construct the real elliptic-curve quotient.
-/

namespace MO495186Review

def ABounds (a : ℝ) : Prop := 1153627767 / 4294967296 < a ∧ a < 1153627768 / 4294967296
def LBounds (L : ℝ) : Prop := 400559872 / 4294967296 < L ∧ L < 400559873 / 4294967296

def d (a : ℝ) := 4 * a - 1
def e (a : ℝ) := 3 - 11 * a
def w (a L : ℝ) := L - d a
def u (a : ℝ) := 2 * d a - 3 * e a
def v (a : ℝ) := 2 * e a - d a

/-- Return to `(0,L)` after `j` rotation steps, with integer wrapping. -/
def Hits (a L x : ℝ) (j : ℕ) : Prop :=
  ∃ m : ℤ, 0 < x + (j : ℝ) * a - m ∧ x + (j : ℝ) * a - m < L

def FirstReturn (a L x : ℝ) (j : ℕ) : Prop :=
  0 < j ∧ Hits a L x j ∧ ∀ i : ℕ, 0 < i → i < j → ¬ Hits a L x i

private theorem hits_iff (a L x : ℝ) (j : ℕ) (m : ℤ)
    (hl : L - 1 ≤ x + (j : ℝ) * a - m)
    (hu : x + (j : ℝ) * a - m ≤ 1) :
    Hits a L x j ↔ (0 < x + (j : ℝ) * a - m ∧ x + (j : ℝ) * a - m < L) := by
  constructor
  · rintro ⟨k, hk, hk'⟩
    rcases lt_trichotomy k m with h | h | h
    · have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast (show k + 1 ≤ m by omega)
      exfalso
      linarith
    · subst k
      exact ⟨hk, hk'⟩
    · have hmk : (m : ℝ) + 1 ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
      exfalso
      linarith
  · exact fun h => ⟨m, h⟩

private theorem early_hit (a L x : ℝ) (ha : ABounds a) (hL : LBounds L)
    (hx : 0 < x) (hx' : x < L) (j : ℕ) (hj : 0 < j) (hj' : j ≤ 15) :
    Hits a L x j ↔ (j = 4 ∧ x < w a L) ∨ (j = 11 ∧ e a < x) ∨
      (j = 15 ∧ 0 < x + d a - e a ∧ x + d a - e a < L) := by
  rcases ha with ⟨ha,ha'⟩
  rcases hL with ⟨hL,hL'⟩
  simp only [w, d, e]
  interval_cases j <;> norm_num
  all_goals
    first
    | rw [hits_iff a L x _ 0 (by norm_num; linarith) (by norm_num; linarith)]
    | rw [hits_iff a L x _ 1 (by norm_num; linarith) (by norm_num; linarith)]
    | rw [hits_iff a L x _ 2 (by norm_num; linarith) (by norm_num; linarith)]
    | rw [hits_iff a L x _ 3 (by norm_num; linarith) (by norm_num; linarith)]
    | rw [hits_iff a L x _ 4 (by norm_num; linarith) (by norm_num; linarith)]
  all_goals norm_num
  all_goals first
    | intro h; linarith
    | constructor <;> (first | rintro ⟨h,h'⟩ | intro h) <;>
        (first | linarith | constructor <;> linarith)

theorem firstReturnFour (a L x : ℝ) (ha : ABounds a) (hL : LBounds L)
    (hx : 0 < x) (hx' : x < w a L) : FirstReturn a L x 4 := by
  have hxl : x < L := by unfold w d at hx'; rcases ha; linarith
  refine ⟨by decide, (early_hit a L x ha hL hx hxl 4 (by decide) (by decide)).2 ?_, ?_⟩
  · exact Or.inl ⟨rfl,hx'⟩
  · intro j hj hj' hjhit
    have h := (early_hit a L x ha hL hx hxl j hj (by omega)).1 hjhit
    rcases h with h | h | h <;> omega

theorem firstReturnFifteen (a L x : ℝ) (ha : ABounds a) (hL : LBounds L)
    (hx : w a L < x) (hx' : x < e a) : FirstReturn a L x 15 := by
  have hp : 0 < x := by unfold w d at hx; rcases ha; rcases hL; linarith
  have hxl : x < L := by unfold e at hx'; rcases ha; rcases hL; linarith
  refine ⟨by decide, (early_hit a L x ha hL hp hxl 15 (by decide) (by decide)).2 ?_, ?_⟩
  · right; right
    refine ⟨rfl, ?_, ?_⟩ <;> unfold d e w at * <;> rcases ha <;> rcases hL <;> linarith
  · intro j hj hj' hjhit
    have h := (early_hit a L x ha hL hp hxl j hj (by omega)).1 hjhit
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · linarith
    · linarith
    · omega

theorem firstReturnEleven (a L x : ℝ) (ha : ABounds a) (hL : LBounds L)
    (hx : e a < x) (hx' : x < L) : FirstReturn a L x 11 := by
  have hp : 0 < x := by unfold e at hx; rcases ha; linarith
  refine ⟨by decide, (early_hit a L x ha hL hp hx' 11 (by decide) (by decide)).2 ?_, ?_⟩
  · exact Or.inr (Or.inl ⟨rfl,hx⟩)
  · intro j hj hj' hjhit
    have h := (early_hit a L x ha hL hp hx' j hj (by omega)).1 hjhit
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · unfold w d e at *; rcases ha; rcases hL; linarith
    · omega
    · omega

/-- All regular positions have first return 4, 11, or 15. -/
theorem firstReturnExhaustive (a L x : ℝ) (ha : ABounds a) (hL : LBounds L)
    (hx : 0 < x) (hx' : x < L) (hw : x ≠ w a L) (he : x ≠ e a) :
    FirstReturn a L x 4 ∨ FirstReturn a L x 11 ∨ FirstReturn a L x 15 := by
  rcases lt_or_gt_of_ne hw with h | h
  · exact Or.inl (firstReturnFour a L x ha hL hx h)
  · rcases lt_or_gt_of_ne he with h' | h'
    · exact Or.inr (Or.inr (firstReturnFifteen a L x ha hL h h'))
    · exact Or.inr (Or.inl (firstReturnEleven a L x ha hL h' hx'))

/-- From immediately before a 4 through to immediately before the next 4.
For B the successive returns are 4,11,15,11 and the terminal 4 starts at y+u. -/
theorem blockB (a L y : ℝ) (ha : ABounds a) (hL : LBounds L)
    (hy : 0 < y) (hy' : y < w a L - u a) :
    FirstReturn a L y 4 ∧ FirstReturn a L (y + d a) 11 ∧
    FirstReturn a L (y + d a - e a) 15 ∧
    FirstReturn a L (y + 2*d a - 2*e a) 11 ∧
    FirstReturn a L (y + u a) 4 := by
  refine ⟨firstReturnFour a L y ha hL hy ?_,
    firstReturnEleven a L _ ha hL ?_ ?_,
    firstReturnFifteen a L _ ha hL ?_ ?_,
    firstReturnEleven a L _ ha hL ?_ ?_,
    firstReturnFour a L _ ha hL ?_ ?_⟩ <;>
    simp only [ABounds, LBounds, u, w, d, e] at * <;>
    rcases ha <;> rcases hL <;> linarith

/-- The A block, with terminal 4 starting at y+u-v. -/
theorem blockA (a L y : ℝ) (ha : ABounds a) (hL : LBounds L)
    (hy : w a L - u a < y) (hy' : y < v a) :
    FirstReturn a L y 4 ∧ FirstReturn a L (y + d a) 11 ∧
    FirstReturn a L (y + d a - e a) 15 ∧
    FirstReturn a L (y + 2*d a - 2*e a) 11 ∧
    FirstReturn a L (y + u a) 15 ∧
    FirstReturn a L (y + u a + d a - e a) 11 ∧
    FirstReturn a L (y + u a - v a) 4 := by
  refine ⟨firstReturnFour a L y ha hL ?_ ?_,
    firstReturnEleven a L _ ha hL ?_ ?_,
    firstReturnFifteen a L _ ha hL ?_ ?_,
    firstReturnEleven a L _ ha hL ?_ ?_,
    firstReturnFifteen a L _ ha hL ?_ ?_,
    firstReturnEleven a L _ ha hL ?_ ?_,
    firstReturnFour a L _ ha hL ?_ ?_⟩ <;>
    simp only [ABounds, LBounds, u, v, w, d, e] at * <;>
    rcases ha <;> rcases hL <;> linarith

/-- The C block, with terminal 4 starting at y-v. -/
theorem blockC (a L y : ℝ) (ha : ABounds a) (hL : LBounds L)
    (hy : v a < y) (hy' : y < w a L) :
    FirstReturn a L y 4 ∧ FirstReturn a L (y + d a) 11 ∧
    FirstReturn a L (y + d a - e a) 11 ∧
    FirstReturn a L (y - v a) 4 := by
  refine ⟨firstReturnFour a L y ha hL ?_ ?_,
    firstReturnEleven a L _ ha hL ?_ ?_,
    firstReturnEleven a L _ ha hL ?_ ?_,
    firstReturnFour a L _ ha hL ?_ ?_⟩ <;>
    simp only [ABounds, LBounds, v, w, d, e] at * <;>
    rcases ha <;> rcases hL <;> linarith

theorem blockBoundaries (a L : ℝ) (ha : ABounds a) (hL : LBounds L) :
    0 < w a L - u a ∧ w a L - u a < v a ∧ v a < w a L := by
  simp only [ABounds, LBounds, u, v, w, d, e] at *
  rcases ha; rcases hL
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Finite exact consequences of the dyadic bounds, using the centered arc. -/
def NonObtuseIndex (a L : ℝ) (n : ℕ) : Prop := Hits a L ((L-1)/2) n

theorem originalRow21Error (a L : ℝ) (ha : ABounds a) (hL : LBounds L) :
    ¬ NonObtuseIndex a L 1078 := by
  simp only [NonObtuseIndex, ABounds, LBounds] at *
  rcases ha; rcases hL
  rw [hits_iff a L _ 1078 289 (by norm_num; linarith) (by norm_num; linarith)]
  norm_num
  intro h
  linarith

theorem shift793Mismatch (a L : ℝ) (ha : ABounds a) (hL : LBounds L) :
    ¬ NonObtuseIndex a L 1145 ∧ NonObtuseIndex a L 1938 := by
  simp only [NonObtuseIndex, ABounds, LBounds] at *
  rcases ha; rcases hL
  constructor
  · rw [hits_iff a L _ 1145 307 (by norm_num; linarith) (by norm_num; linarith)]
    norm_num
    intro h
    linarith
  · refine ⟨520, ?_, ?_⟩ <;> norm_num <;> linarith

#print axioms firstReturnFour
#print axioms firstReturnEleven
#print axioms firstReturnFifteen
#print axioms firstReturnExhaustive
#print axioms blockA
#print axioms blockB
#print axioms blockC
#print axioms blockBoundaries
#print axioms originalRow21Error
#print axioms shift793Mismatch

end MO495186Review
