/-
A064107.  Credit: @xiaopengu114-lang (with OpenAI Codex).
The definitions and target follow Left to Solve's statement by @caprest.
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a064107.lean
The external theorem ExpOverLog.assembled is due to OpenAI (see README).
-/
import ExpInput
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace OMA.S_oeis_a064107

noncomputable def expansion : GenContFract ℝ := GenContFract.of (Real.exp (Real.exp 1))

/-- The integer part followed by the regular continued fraction's partial denominators. -/
noncomputable def quotient : ℕ → Option ℝ
  | 0 => some expansion.h
  | n + 1 => expansion.partDens.get? n

end OMA.S_oeis_a064107

noncomputable section
namespace A064107
open OMA.S_oeis_a064107
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Exponential
open GenContFract Polynomial

theorem logField_spec :
    logField = IntermediateField.adjoin qbar {z : ℂ | Complex.exp z ∈ qbar} := rfl

theorem expOverLog_spec :
    ExpOverLog = (∀ β : qbar, β ≠ 0 → Transcendental logField (Complex.exp β)) := rfl

/-- If exp(e) were algebraic then e would lie in the field of logarithms. -/
theorem tower_of_expOverLog (h : ExpOverLog) :
    Transcendental ℚ (Real.exp (Real.exp 1)) := by
  intro ha
  have hc : Complex.exp (Complex.exp 1) ∈ qbar := by
    rw [show Complex.exp (Complex.exp 1) = ((Real.exp (Real.exp 1) : ℝ) : ℂ) by
      simp only [Complex.ofReal_exp, Complex.ofReal_one]]
    exact mem_algebraicClosure_iff.mpr (ha.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))
  have he : Complex.exp 1 ∈ logField :=
    IntermediateField.subset_adjoin qbar {z : ℂ | Complex.exp z ∈ qbar} hc
  let e : logField := ⟨Complex.exp 1, he⟩
  exact h 1 one_ne_zero (show IsAlgebraic logField (e : ℂ) from isAlgebraic_algebraMap e)

def tail (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => (Int.fract (tail x n))⁻¹

variable {x : ℝ}

theorem tail_trans (hx : Transcendental ℚ x) (n : ℕ) : Transcendental ℚ (tail x n) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    intro ha
    rw [tail] at ha
    have hi := (algebraicClosure ℚ ℝ).inv_mem (mem_algebraicClosure_iff.mpr ha)
    rw [inv_inv] at hi
    apply ih
    rw [← Int.floor_add_fract (tail x n)]
    exact (isAlgebraic_intCast _).add (mem_algebraicClosure_iff.mp hi)

theorem fract_pos (hx : Transcendental ℚ x) (n : ℕ) : 0 < Int.fract (tail x n) := by
  refine lt_of_le_of_ne (Int.fract_nonneg _) ?_
  intro h
  have he := Int.floor_add_fract (tail x n)
  rw [← h, add_zero] at he
  exact tail_trans hx n (he ▸ (isAlgebraic_intCast ⌊tail x n⌋ : IsAlgebraic ℚ (⌊tail x n⌋ : ℝ)))

theorem positive_digit (hx : Transcendental ℚ x) {n : ℕ} (hn : 0 < n) :
    0 < ⌊tail x n⌋ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : 1 < tail x (k+1) := (one_lt_inv₀ (fract_pos hx k)).mpr (Int.fract_lt_one _)
  exact lt_of_lt_of_le Int.zero_lt_one (Int.le_floor.mpr (by simpa using h.le))

/-- The pair at offset k after the head of the nth complete quotient. -/
theorem nth_pair (hx : Transcendental ℚ x) (n k : ℕ) :
    (GenContFract.of (tail x n)).s.get? k =
      some ⟨1, (⌊tail x (n+k+1)⌋ : ℝ)⟩ := by
  induction k generalizing n with
  | zero => exact of_s_head (fract_pos hx n).ne'
  | succ k ih =>
    rw [of_s_succ, show n+k.succ+1 = n+1+k+1 by omega]
    exact ih (n+1)

theorem same_tail (hx : Transcendental ℚ x) (m n : ℕ)
    (h : ∀ k : ℕ, (⌊tail x (m+k)⌋ : ℝ) = (⌊tail x (n+k)⌋ : ℝ)) :
    tail x m = tail x n := by
  have he : GenContFract.of (tail x m) = GenContFract.of (tail x n) := by
    apply GenContFract.ext
    · exact h 0
    · apply Stream'.Seq.ext
      intro k
      rw [nth_pair hx, nth_pair hx, Nat.add_assoc m, Nat.add_assoc n, h (k+1)]
  have hm := of_convergence (tail x m)
  rw [he] at hm
  exact tendsto_nhds_unique hm (of_convergence (tail x n))

theorem step (hx : Transcendental ℚ x) (n : ℕ) :
    tail x n * tail x (n+1) = (⌊tail x n⌋ : ℝ) * tail x (n+1) + 1 := by
  have h := mul_inv_cancel₀ (fract_pos hx n).ne'
  rw [Int.fract, sub_mul] at h
  exact sub_eq_iff_eq_add'.mp h

/-- The lower-left coefficient of a nonempty block is strictly positive.
    This excludes a scalar matrix, including for a period of length one. -/
theorem block (hx : Transcendental ℚ x) (m k : ℕ) :
    ∃ a b c d : ℤ, 0 < c ∧ 0 ≤ d ∧
      tail x m * ((c : ℝ) * tail x (m+k+1) + d) =
        (a : ℝ) * tail x (m+k+1) + b := by
  induction k with
  | zero =>
    refine ⟨⌊tail x m⌋, 1, 1, 0, Int.zero_lt_one, le_rfl, ?_⟩
    simp only [Int.cast_one, Int.cast_zero, one_mul, add_zero]
    exact step hx m
  | succ k ih =>
    obtain ⟨a,b,c,d,hc,hd,h⟩ := ih
    let u := ⌊tail x (m+k+1)⌋
    have hu : 0 < u := positive_digit hx (Nat.succ_pos _)
    refine ⟨a*u+b,a,c*u+d,c,add_pos_of_pos_of_nonneg (mul_pos hc hu) hd,hc.le,?_⟩
    have e := step hx (m+k+1)
    simp only [Int.cast_add, Int.cast_mul, u]
    linear_combination tail x (m+k+1+1) * h + ((a : ℝ) - tail x m * c) * e

theorem no_return (hx : Transcendental ℚ x) (m k : ℕ) :
    tail x (m+k+1) ≠ tail x m := by
  intro he
  obtain ⟨a,b,c,d,hc,_,h⟩ := block hx m k
  rw [he] at h
  let P : ℚ[X] := C (c : ℚ) * X^2 + C ((d : ℚ) - a) * X - C (b : ℚ)
  have hv : aeval (tail x m) P = 0 := by
    simp only [P, map_sub, map_add, map_mul, map_pow, aeval_X,
      map_intCast]
    linear_combination h
  have hp : P = 0 := (transcendental_iff_injective.mp (tail_trans hx m))
    (hv.trans (map_zero _).symm)
  have ev (t : ℚ) : (c : ℚ) * t^2 + ((d : ℚ) - a) * t - b = 0 := by
    have hh := congrArg (fun p : ℚ[X] => p.eval t) hp
    simpa only [P, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_zero] using hh
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  apply hc'
  linear_combination (ev 1) / 2 + (ev (-1)) / 2 - ev 0

theorem digit (hx : Transcendental ℚ (Real.exp (Real.exp 1))) (n : ℕ) :
    quotient n = some (⌊tail (Real.exp (Real.exp 1)) n⌋ : ℝ) := by
  cases n with
  | zero => rfl
  | succ n =>
    change (GenContFract.of (tail (Real.exp (Real.exp 1)) 0)).partDens.get? n = _
    simp only [partDens, Stream'.Seq.map_get?, nth_pair hx, zero_add]
    rfl

theorem solution_of_expOverLog (h : ExpOverLog) :
    ¬ expansion.Terminates ∧
    ¬ ∃ N d : ℕ, 0 < d ∧ ∀ n ≥ N, quotient (n + d) = quotient n := by
  have hx := tower_of_expOverLog h
  constructor
  · intro ht
    obtain ⟨q,hq⟩ := exists_rat_eq_of_terminates ht
    apply hx
    rw [hq]
    exact isAlgebraic_ratCast ℚ q
  · rintro ⟨N,d,hd,hp⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    apply no_return hx N k
    apply same_tail hx
    intro i
    have e := hp (N+i) (Nat.le_add_right _ _)
    rw [digit hx, digit hx, show N+i+k.succ = N+k+1+i by omega] at e
    exact Option.some.inj e

end A064107
end
