/-
Copyright (c) 2022 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
/- Adapted from Mathlib.Analysis.Real.Pi.Irrational at 0df444a360eaa60ab8c11dca51a86af692955474.
   Changes by xiaopengu114-lang with OpenAI Codex: retain the integral recursion and
   estimates, evaluate the recurrence at the squared argument, and prove irrationality
   of π². Apache-2.0. -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Polynomial.SpecificDegree

import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # MO 311485 — partial results on reciprocal polynomial sums
The Cartwright section adapts the cited Mathlib proof. The subsequent sections
prove a general reduction, a reflection criterion and a quadratic pair theorem.
-/

namespace MO311485.Cartwright
noncomputable section

open intervalIntegral MeasureTheory.MeasureSpace Set Polynomial Real
open scoped Nat

/-- The sequence of integrals used for Cartwright's proof of irrationality of `π`. -/
private def I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

variable {n : ℕ} {θ : ℝ}

private lemma I_zero : I 0 θ * θ = 2 * sin θ := by
  rw [mul_comm, I]
  simp [mul_integral_comp_mul_right, two_mul]

/--
While it is most natural to give the recursive formula for `I (n + 2) θ`, as well as give the second
base case of `I 1 θ`, it is in fact more convenient to give the recursive formula for `I (n + 1) θ`
in terms of `I n θ` and `I (n - 1) θ` (note the natural subtraction!).
Despite the usually inconvenient subtraction, this in fact allows deducing both of the above facts
with significantly fewer analysis computations.
In addition, note the `0 ^ n` on the right-hand side - this is intentional, and again allows
combining the proof of the "usual" recursion formula and the base case `I 1 θ`.
-/
private lemma recursion' (n : ℕ) :
    I (n + 1) θ * θ ^ 2 = - (2 * 2 * ((n + 1) * (0 ^ n * cos θ))) +
      2 * (n + 1) * (2 * n + 1) * I n θ - 4 * (n + 1) * n * I (n - 1) θ := by
  rw [I]
  let f (x : ℝ) : ℝ := 1 - x ^ 2
  let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
  let u₁' (x : ℝ) : ℝ := - (2 * (n + 1) * x * f x ^ n)
  let v₁ (x : ℝ) : ℝ := sin (x * θ)
  let v₁' (x : ℝ) : ℝ := cos (x * θ) * θ
  let u₂ (x : ℝ) : ℝ := x * (f x) ^ n
  let u₂' (x : ℝ) : ℝ := (f x) ^ n - 2 * n * x ^ 2 * (f x) ^ (n - 1)
  let v₂ (x : ℝ) : ℝ := cos (x * θ)
  let v₂' (x : ℝ) : ℝ := -sin (x * θ) * θ
  have hfd : Continuous f := by fun_prop
  have hu₁d : Continuous u₁' := by fun_prop
  have hv₁d : Continuous v₁' := by fun_prop
  have hu₂d : Continuous u₂' := by fun_prop
  have hv₂d : Continuous v₂' := by fun_prop
  have hu₁_eval_one : u₁ 1 = 0 := by simp only [u₁, f]; simp
  have hu₁_eval_neg_one : u₁ (-1) = 0 := by simp only [u₁, f]; simp
  have t : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * cos θ) := by simp [u₂, v₂, f, ← two_mul]
  have hf (x) : HasDerivAt f (- 2 * x) x := by
    convert! (hasDerivAt_pow 2 x).const_sub 1 using 1
    simp
  have hu₁ (x) : HasDerivAt u₁ (u₁' x) x := by
    convert! (hf x).pow _ using 1
    simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]
    ring
  have hv₁ (x) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
  have hu₂ (x) : HasDerivAt u₂ (u₂' x) x := by
    convert! (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1
    simp only [u₂']
    ring
  have hv₂ (x) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
  convert_to (∫ (x : ℝ) in (-1)..1, u₁ x * v₁' x) * θ = _ using 1
  · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₁ x) (fun x _ => hv₁ x)
    (hu₁d.intervalIntegrable _ _) (hv₁d.intervalIntegrable _ _), hu₁_eval_one, hu₁_eval_neg_one,
    zero_mul, zero_mul, sub_zero, zero_sub, ← integral_neg, ← integral_mul_const]
  convert_to ((-2 : ℝ) * (n + 1)) * ∫ (x : ℝ) in (-1)..1, (u₂ x * v₂' x) = _ using 1
  · rw [← integral_const_mul]
    congr 1 with x
    dsimp [u₁', v₁, u₂, v₂']
    ring
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₂ x) (fun x _ => hv₂ x)
    (hu₂d.intervalIntegrable _ _) (hv₂d.intervalIntegrable _ _),
    mul_sub, t, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
  have (x : _) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
    cases n with
    | zero => simp [u₂']
    | succ n => ring!
  simp_rw [this, sub_mul, mul_assoc _ _ (v₂ _)]
  have : Continuous v₂ := by fun_prop
  rw [mul_mul_mul_comm, integral_sub, mul_sub, add_sub_assoc]
  · congr 1
    simp_rw [integral_const_mul]
    ring!
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/--
The recursive formula for `I (n + 2) θ * θ ^ 2` in terms of `I n θ` and `I (n + 1) θ`.
-/
private lemma recursion (n : ℕ) :
    I (n + 2) θ * θ ^ 2 =
      2 * (n + 2) * (2 * n + 3) * I (n + 1) θ - 4 * (n + 2) * (n + 1) * I n θ := by
  rw [recursion' (n + 1)]
  push_cast
  ring

/--
The second base case for the induction on `n`, giving an explicit formula for `I 1 θ`.
-/
private lemma I_one : I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
  rw [_root_.pow_succ, ← mul_assoc, recursion' 0, sub_mul, add_mul, mul_assoc _ (I 0 θ), I_zero]
  ring

private def P : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => C 4
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • P (n + 1) + monomial 1 (-4) * P n

private lemma degP : ∀ n : ℕ, (P n).natDegree ≤ n
  | 0
  | 1 => by simp [P]
  | n+2 => by
    rw [P]
    refine natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans ?_) ?_
    · exact (degP (n+1)).trans (by omega)
    apply natDegree_mul_le.trans
    have := degP n
    have h := natDegree_monomial_le (R := ℤ) (m := 1) (a := -4)
    omega

private lemma evalP : ∀ n : ℕ, I n (π/2) * (π/2) ^ (2*n+1) =
    n ! * (P n).eval₂ (Int.castRingHom ℝ) ((π/2)^2)
  | 0 => by simp [P, I_zero]
  | 1 => by simp [P, I_one]
  | n+2 => by
    let x := π / 2
    calc I (n+2) x * x ^ (2*(n+2)+1) = I (n+2) x * x ^ 2 * x ^ (2*n+3) := by ring
      _ = 2 * (n+2) * (2*n+3) * (I (n+1) x * x ^ (2*(n+1)+1)) -
          4 * (n+2) * (n+1) * x^2 * (I n x * x ^ (2*n+1)) := by rw [recursion]; ring
      _ = _ := by
        dsimp [x]
        rw [evalP (n+1), evalP n]
        simp [P, Nat.factorial_succ]
        ring

private lemma is_integer {p : ℤ[X]} (a b : ℤ) {k : ℕ} (hp : p.natDegree ≤ k) :
    ∃ z : ℤ, p.eval₂ (Int.castRingHom ℝ) (a / b) * b ^ k = z := by
  rcases eq_or_ne b 0 with rfl | hb
  · rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨p.coeff 0, by simp⟩
    exact ⟨0, by simp [hk.ne']⟩
  refine ⟨∑ i ∈ p.support, p.coeff i * a ^ i * b ^ (k - i), ?_⟩
  conv => lhs; rw [← sum_monomial_eq p]
  rw [eval₂_sum, sum, Finset.sum_mul, Int.cast_sum]
  simp only [eval₂_monomial, eq_intCast, div_pow, Int.cast_mul, Int.cast_pow]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have ik := (le_natDegree_of_mem_supp i hi).trans hp
  rw [mul_assoc, div_mul_comm, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_pow,
    ← pow_sub_mul_pow b ik, ← Int.cast_div_charZero, Int.mul_ediv_cancel _ (pow_ne_zero _ hb),
    ← mul_assoc, mul_right_comm, ← Int.cast_pow]
  exact dvd_mul_left _ _

open Filter

/--
The integrand in the definition of `I` is nonnegative and takes a positive value at least one point,
so the integral is positive.
-/
private lemma I_pos : 0 < I n (π / 2) := by
  refine integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
  refine fun x hx => mul_nonneg (pow_nonneg ?_ _) ?_
  · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
  nlinarith [hx.1, hx.2, pi_pos]

/--
The integrand in the definition of `I` is bounded by 1 and the interval has length 2, so the
integral is bounded above by `2`.
-/
private lemma I_le (n : ℕ) : I n (π / 2) ≤ 2 := by
  rw [← norm_of_nonneg I_pos.le]
  refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
  intro x hx
  simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
  rw [norm_eq_abs, abs_mul, abs_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) ?_) (abs_nonneg _)).trans ?_
  swap
  · rw [one_mul]; exact abs_cos_le_one _
  rw [abs_le]
  constructor <;> nlinarith

private lemma not_irrational_exists_rep {x : ℝ} :
    ¬Irrational x → ∃ (a : ℤ) (b : ℕ), 0 < b ∧ x = a / b := by
  rw [Irrational, not_not, mem_range]
  rintro ⟨q, rfl⟩
  exact ⟨q.num, q.den, q.pos, by exact_mod_cast (Rat.num_div_den _).symm⟩

theorem irrational_pi_sq : Irrational (π ^ 2) := by
  have main : Irrational ((π/2)^2) := by
    by_contra h'
    obtain ⟨a,b,hb,h⟩ := not_irrational_exists_rep h'
    have ha : (0 : ℝ) < a := by
      have hp : 0 < (a : ℝ) / b := h ▸ (by positivity : (0 : ℝ) < (π/2)^2)
      rwa [lt_div_iff₀ (by positivity), zero_mul] at hp
    have hj : ∀ᶠ n : ℕ in atTop,
        (π/2) * ((a : ℝ) ^ n / n !) * I n (π/2) < 1 := by
      have ht := (FloorSemiring.tendsto_pow_div_factorial_atTop (a : ℝ)).const_mul (π/2)
      rw [mul_zero] at ht
      filter_upwards [ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hn
      rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)] at hn
      exact hn.trans_le' (mul_le_mul_of_nonneg_left (I_le _) (by positivity))
    obtain ⟨n,hn⟩ := hj.exists
    have hpos : 0 < (π/2) * ((a : ℝ)^n / n !) * I n (π/2) := mul_pos (by positivity) I_pos
    obtain ⟨z,hz⟩ : ∃ z : ℤ, (P n).eval₂ (Int.castRingHom ℝ) (a/b) * (b:ℝ)^n = z :=
      is_integer a b (degP n)
    have he := evalP n
    rw [pow_add, pow_mul, pow_one, h, div_pow] at he
    have hh : (π/2) * ((a : ℝ)^n / n !) * I n (π/2) = (z : ℝ) := by
      rw [← hz]
      field_simp at he ⊢
      linear_combination he
    rw [hh] at hpos hn
    norm_cast at hpos hn
    omega
  rintro ⟨q,hq⟩
  apply main
  refine ⟨q/4, ?_⟩
  push_cast
  rw [hq]
  ring

end
end MO311485.Cartwright


/- MO 311485. xiaopengu114-lang with OpenAI Codex. -/
noncomputable section
namespace MO311485
open Polynomial Complex
open scoped Real
variable {f : ℤ[X]}

def pc (f : ℤ[X]) : ℂ[X] := f.map (Int.castRingHom ℂ)
def nodes (f : ℤ[X]) : Finset ℂ := (pc f).roots.toFinset
def weight (f : ℤ[X]) (z : ℂ) : ℂ :=
  (pc f).leadingCoeff⁻¹ * Lagrange.nodalWeight (nodes f) id z
def term (f : ℤ[X]) (m : ℤ) : ℂ := ((f.eval m : ℤ) : ℂ)⁻¹
def S (f : ℤ[X]) : ℝ := ∑' n : ℕ, 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ)
def D (z : ℂ) (n : ℕ) : ℂ := ((n : ℂ) + 1 - z)⁻¹ - ((n : ℂ) + 1)⁻¹
def kernel (z : ℂ) : ℂ := ∑' n : ℕ, D z n
def forward (f : ℤ[X]) : ℂ := ∑ z ∈ nodes f, weight f z * kernel z
def bilateral (f : ℤ[X]) : ℂ :=
  ∑ z ∈ nodes f, weight f z * (-(Real.pi : ℂ) * Complex.cot (Real.pi * z))

theorem pc_eval (f : ℤ[X]) (m : ℤ) :
    (pc f).eval (m : ℂ) = ((f.eval m : ℤ) : ℂ) := by
  change (f.map (Int.castRingHom ℂ)).eval (Int.castRingHom ℂ m) = Int.castRingHom ℂ (f.eval m)
  rw [eval_map, eval₂_at_apply]

theorem degree_pc (f : ℤ[X]) : (pc f).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (Int.cast_injective (α := ℂ)) f

theorem sep_pc (hf : Irreducible f) (hd : 2 ≤ f.natDegree) : (pc f).Separable := by
  have hp := hf.isPrimitive (by omega)
  have hq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp hf
  have h : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).Separable :=
    hq.separable.map
  rw [map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ by ext; simp] at h
  exact h

theorem size (hf : Irreducible f) (hd : 2 ≤ f.natDegree) : 2 ≤ (nodes f).card := by
  unfold nodes
  rw [Multiset.toFinset_card_of_nodup (nodup_roots (sep_pc hf hd)),
    ← (IsAlgClosed.splits (pc f)).natDegree_eq_card_roots, degree_pc]
  exact hd

theorem avoids (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {z : ℂ} (hz : z ∈ nodes f) : z ∈ integerComplement := by
  obtain ⟨_,h⟩ := mem_roots'.mp (Multiset.mem_toFinset.mp hz)
  rintro ⟨m,rfl⟩
  rw [IsRoot.def, pc_eval] at h
  apply hf.not_isRoot_of_natDegree_ne_one (by omega) (x := m)
  exact_mod_cast h

theorem weight_zero (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∑ z ∈ nodes f, weight f z = 0 := by
  have hs := size hf hd
  have hd' : (1 : ℂ[X]).degree < (nodes f).card := by
    rw [degree_one]; exact_mod_cast (show 0 < (nodes f).card by omega)
  have he := Lagrange.coeff_eq_sum (v := id) Function.injective_id.injOn hd'
  have hn : (nodes f).card - 1 ≠ 0 := by omega
  simp [coeff_one, hn, one_div] at he
  unfold weight Lagrange.nodalWeight
  rw [← Finset.mul_sum]
  simp only [id_eq, Finset.prod_inv_distrib, ← he, mul_zero]

theorem pf (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (m : ℤ) :
    term f m = ∑ z ∈ nodes f, weight f z * ((m : ℂ) - z)⁻¹ := by
  have hn : (nodes f).Nonempty := Finset.card_pos.mp (by have := size hf hd; omega)
  have hx : ∀ z ∈ nodes f, (m : ℂ) ≠ id z :=
    fun z hz hm => avoids hf hd hz ⟨m,hm⟩
  have he := Lagrange.eval_interpolate_not_at_node (1 : ℂ → ℂ) hx
  rw [Lagrange.interpolate_one Function.injective_id.injOn hn, eval_one] at he
  simp only [Pi.one_apply, mul_one, id_eq] at he
  have heq : pc f = C (pc f).leadingCoeff * Lagrange.nodal (nodes f) id := by
    conv_lhs => rw [(IsAlgClosed.splits (pc f)).eq_prod_roots]
    unfold Lagrange.nodal nodes
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots (sep_pc hf hd))]
    rfl
  unfold term
  rw [← pc_eval]
  conv => lhs; rw [heq, eval_mul, eval_C, mul_inv]
  simp only [weight, mul_assoc, ← Finset.mul_sum]
  rw [inv_eq_of_mul_eq_one_right he.symm]

theorem kernel_sum {z : ℂ} (hz : z ∈ integerComplement) :
    HasSum (D z) (kernel z) := by
  apply Summable.hasSum
  have hx := (EisensteinSeries.summable_linear_sub_mul_linear_add z 1 0).comp_injective
    (show Function.Injective (fun n : ℕ => (n : ℤ)) from Nat.cast_injective)
  have hy := (summable_nat_add_iff 1).mpr hx
  apply (hy.mul_left (-z)).congr
  intro n
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hzn : (n : ℂ) + 1 - z ≠ 0 := sub_ne_zero.mpr (fun e =>
    hz ⟨(n : ℤ) + 1, by push_cast; exact e⟩)
  simp only [D, Function.comp_apply, Int.cast_one, Int.cast_zero, Int.cast_add, Int.cast_natCast,
    Nat.cast_add, Nat.cast_one, one_mul, zero_mul, zero_add]
  rw [show z - ((n : ℂ) + 1) = -((n : ℂ) + 1 - z) by ring]
  field_simp
  ring

theorem has_forward (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    HasSum (fun n : ℕ => term f (n+1)) (forward f) := by
  have ha := hasSum_sum (s := nodes f)
    (f := fun z n => weight f z * D z n)
    (a := fun z => weight f z * kernel z)
    (fun z hz => (kernel_sum (avoids hf hd hz)).mul_left (weight f z))
  apply ha.congr_fun
  intro n
  rw [pf hf hd]
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, D, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, weight_zero hf hd, zero_mul, sub_zero]

theorem cast_S (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    (S f : ℂ) = forward f := by
  rw [S, Complex.ofReal_tsum, ← (has_forward hf hd).tsum_eq]
  simp only [term, one_div, ofReal_inv, ofReal_intCast]

theorem summable_S (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Summable (fun n : ℕ => 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ)) := by
  rw [← Complex.summable_ofReal]
  simp only [one_div, ofReal_inv, ofReal_intCast]
  exact (has_forward hf hd).summable

theorem has_pair (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    HasSum (fun n : ℕ => term f (n+1) + term f (-(n+1))) (bilateral f - term f 0) := by
  have hc (z : ℂ) (hz : z ∈ nodes f) :
      HasSum (fun n => -weight f z * cotTerm z n)
        (-weight f z * ((Real.pi : ℂ) * Complex.cot (Real.pi*z) - 1/z)) := by
    rw [cot_series_rep' (avoids hf hd hz)]
    exact (summable_cotTerm (avoids hf hd hz)).hasSum.mul_left _
  have ha := hasSum_sum (s := nodes f) hc
  have h0 : bilateral f - term f 0 =
      ∑ z ∈ nodes f, -weight f z * ((Real.pi : ℂ) * Complex.cot (Real.pi*z) - 1/z) := by
    rw [bilateral, pf hf hd, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    simp only [Int.cast_zero, zero_sub, inv_neg, one_div]
    ring
  rw [h0]
  apply ha.congr_fun
  intro n
  rw [pf hf hd, pf hf hd, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_neg, cotTerm, one_div]
  rw [show (n : ℂ) + 1 - z = -(z - (n+1)) by ring,
    show -((n : ℂ)+1) - z = -(z + (n+1)) by ring, inv_neg, inv_neg]
  ring

def RationalValue (z : ℂ) := ∃ q : ℚ, (q : ℂ) = z

theorem rat_S (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Irrational (S f) ↔ ¬ RationalValue (forward f) := by
  rw [← cast_S hf hd]
  apply not_congr
  change (∃ q : ℚ, (q : ℝ) = S f) ↔ ∃ q : ℚ, (q : ℂ) = (S f : ℂ)
  simp_rw [← Complex.ofReal_ratCast, Complex.ofReal_inj]

theorem exact_reduction :
    (∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
      Irrational (∑' n : ℕ, 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ))) ↔
    (∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree → ¬ RationalValue (forward f)) :=
  ⟨fun h f hf hd => (rat_S hf hd).mp (h f hf hd),
   fun h f hf hd => (rat_S hf hd).mpr (h f hf hd)⟩

theorem rat_term (f : ℤ[X]) (m : ℤ) : RationalValue (term f m) := by
  refine ⟨((f.eval m : ℤ) : ℚ)⁻¹, ?_⟩
  unfold term
  push_cast
  rfl

theorem rat_prefix (f : ℤ[X]) (g : ℕ → ℤ) (k : ℕ) :
    RationalValue (∑ i ∈ Finset.range k, term f (g i)) := by
  refine ⟨∑ i ∈ Finset.range k, ((f.eval (g i) : ℤ) : ℚ)⁻¹, ?_⟩
  unfold term
  push_cast
  rfl

def backward (f : ℤ[X]) : ℂ := ∑' n : ℕ, term f (-(n+1))

theorem decomposition (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Summable (fun n : ℕ => term f (-(n+1))) ∧
    bilateral f = forward f + backward f + term f 0 := by
  have h := (has_pair hf hd).sub (has_forward hf hd)
  simp only [add_sub_cancel_left] at h
  exact ⟨h.summable, by rw [backward, h.tsum_eq]; ring⟩

theorem shift (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (a : ℤ) (ha : ∀ m : ℤ, f.eval (a-m) = f.eval m) :
    RationalValue (backward f - forward f) := by
  have he (i : ℤ) : term f (a-i) = term f i := by simp [term, ha]
  cases a with
  | ofNat k =>
    have H := (has_forward hf hd).summable.sum_add_tsum_nat_add k
    have eq : (fun i : ℕ => term f ((↑(i+k) : ℤ)+1)) =
        (fun i : ℕ => term f (-(i+1))) := by
      funext i
      convert he (-(i+1)) using 2
      change (↑(i+k) : ℤ) + 1 = (k : ℤ) - -(i+1)
      omega
    rw [eq, (has_forward hf hd).tsum_eq] at H
    obtain ⟨q,hq⟩ := rat_prefix f (fun n => n+1) k
    refine ⟨-q, ?_⟩
    rw [Rat.cast_neg, hq, backward, ← H]
    ring
  | negSucc k =>
    have H := (decomposition hf hd).1.sum_add_tsum_nat_add (k+1)
    have eq : (fun i : ℕ => term f (-((↑(i+(k+1)) : ℤ)+1))) =
        (fun i : ℕ => term f (i+1)) := by
      funext i
      convert he (i+1) using 2
      omega
    rw [eq, (has_forward hf hd).tsum_eq] at H
    obtain ⟨q,hq⟩ := rat_prefix f (fun n => -(n+1)) (k+1)
    refine ⟨q, ?_⟩
    rw [hq, backward, ← H]
    ring

theorem reflection_iff (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (a : ℤ) (ha : ∀ m : ℤ, f.eval (a-m) = f.eval m) :
    Irrational (S f) ↔ ¬ RationalValue (bilateral f) := by
  rw [rat_S hf hd]
  apply not_congr
  obtain ⟨r,hr⟩ := shift hf hd a ha
  obtain ⟨p,hp⟩ := rat_term f 0
  have he := (decomposition hf hd).2
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q+q+r+p,?_⟩
    push_cast
    rw [hr,hp,hq,he]
    ring
  · rintro ⟨q,hq⟩
    refine ⟨(q-r-p)/2,?_⟩
    push_cast
    rw [hr,hp,hq,he]
    ring

end MO311485
end

noncomputable section
namespace MO311485
open Polynomial Complex
open scoped Real

def quad (d : ℤ) : ℤ[X] := X ^ 2 - C d
def R (d : ℤ) : ℝ := 1 - 2 * (d : ℝ) * S (quad d)

theorem degree_quad (d : ℤ) : (quad d).natDegree = 2 :=
  natDegree_X_pow_sub_C

lemma scale {d k : ℤ} (hd : ¬ IsSquare d) (hk : k ≠ 0) : ¬ IsSquare (k^2*d) := by
  rintro ⟨m,hm⟩
  apply hd
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(m : ℚ) / k, ?_⟩
  have hh : (k : ℚ)^2 * d = (m : ℚ) * m := by exact_mod_cast hm
  have h : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  field_simp
  linear_combination hh

lemma scale_four {d : ℤ} (hd : ¬ IsSquare d) : ¬ IsSquare (4*d) := by
  simpa using scale hd (k := 2) (by decide)

theorem irr_quad {d : ℤ} (hd : ¬ IsSquare d) : Irreducible (quad d) := by
  have h : (quad d).Monic := monic_X_pow_sub_C _ (by decide)
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast h.isPrimitive).mpr
  simp only [quad, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, Int.coe_castRingHom]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_sub_C]
    decide
  · intro x hx
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
    exact hd (Rat.isSquare_intCast_iff.mp ⟨x, by rw [← hx, sq]⟩)

lemma square_avoid {z : ℂ} {d : ℤ} (hd : ¬ IsSquare d) (hz : z^2 = (d : ℂ)) :
    z ∈ integerComplement := by
  rintro ⟨m,rfl⟩
  apply hd
  refine ⟨m, ?_⟩
  rw [sq] at hz
  exact_mod_cast hz.symm

theorem R_cot {z : ℂ} {d : ℤ} (hd : ¬ IsSquare d) (hz : z^2 = (d : ℂ)) :
    (R d : ℂ) = (Real.pi : ℂ) * z * cot (Real.pi*z) := by
  have hn := square_avoid hd hz
  have h0 := integerComplement.ne_zero hn
  have hseries : (Real.pi : ℂ) * cot (Real.pi*z) - 1/z =
      (-2*z) * (S (quad d) : ℂ) := by
    rw [cot_series_rep' hn, S, Complex.ofReal_tsum, ← tsum_mul_left]
    apply tsum_congr
    intro n
    change cotTerm z n = _
    rw [cotTerm_identity hn]
    simp only [quad, eval_sub, eval_pow, eval_X, eval_C]
    push_cast
    rw [show (z + (n+1)) * (z - (n+1)) = -(((n : ℂ)+1)^2 - d) by
      linear_combination hz]
    rw [one_div, inv_neg]
    ring
  unfold R
  push_cast
  have hh : z * ((Real.pi : ℂ) * cot (Real.pi*z) - 1/z) =
      z * ((-2*z) * (S (quad d) : ℂ)) := congrArg (z * ·) hseries
  rw [mul_sub, mul_one_div, div_self h0] at hh
  linear_combination -hh + 2 * (S (quad d) : ℂ) * hz

/-- A separate criterion for a single quadratic. The exponential exclusion
is a hypothesis here. It is not used by the unconditional pair theorem. -/
theorem outside_field (K : Subfield ℂ) {z : ℂ} {d : ℤ}
    (hd : ¬ IsSquare d) (hz : z^2 = (d : ℂ))
    (hp : (Real.pi : ℂ) ∈ K) (hi : I ∈ K) (hk : z ∈ K)
    (he : exp (2 * Real.pi * I * z) ∉ K) :
    (S (quad d) : ℂ) ∉ K := by
  intro h
  have hr : (R d : ℂ) ∈ K := by
    unfold R
    push_cast
    exact K.sub_mem K.one_mem (K.mul_mem (K.mul_mem (by norm_num) (K.intCast_mem d)) h)
  rw [R_cot hd hz] at hr
  have hn := integerComplement.ne_zero (square_avoid hd hz)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc := K.div_mem hr (K.mul_mem hp hk)
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hpi hn)] at hc
  let E := exp (2 * Real.pi * I * z)
  have hE : 1 - E ≠ 0 := sub_ne_zero.mpr (fun e => he (e ▸ K.one_mem : E ∈ K))
  let t := cot (Real.pi * z) * I + 1
  have ht : t ∈ K := K.add_mem (K.mul_mem hc hi) K.one_mem
  have heq : t * (1 - E) = 2 := by
    unfold t
    rw [add_mul, mul_assoc, cot_pi_eq_exp_ratio, div_mul_cancel₀ _ (mul_ne_zero I_ne_zero hE)]
    unfold E
    ring
  have htn : t ≠ 0 := by intro h0; rw [h0, zero_mul] at heq; norm_num at heq
  have h2 : (2 : ℂ) ∈ K := by norm_num
  have he' := K.div_mem h2 ht
  rw [← heq, mul_div_cancel_left₀ _ htn] at he'
  have hm := K.sub_mem K.one_mem he'
  rw [sub_sub_cancel] at hm
  exact he hm

theorem double_cot {x : ℂ} (hs : sin x ≠ 0) (hd : sin (2*x) ≠ 0) :
    (x * cot x) * (2*x * cot (2*x)) = (x * cot x)^2 - x^2 := by
  have hc : cos x ≠ 0 := by
    intro h
    apply hd
    rw [sin_two_mul, h, mul_zero]
  simp only [cot_eq_cos_div_sin, cos_two_mul', sin_two_mul]
  field_simp

theorem doubling {d : ℤ} (hd : ¬ IsSquare d) :
    R d * R (4*d) = (R d)^2 - d * Real.pi^2 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (d : ℂ) (show 0 < 2 by decide)
  have hz' : (2*z)^2 = ((4*d : ℤ) : ℂ) := by
    rw [mul_pow, hz]
    push_cast
    ring
  have hd' := scale_four hd
  have hp := sin_pi_mul_ne_zero (square_avoid hd hz)
  have hp' := sin_pi_mul_ne_zero (square_avoid hd' hz')
  have e : (Real.pi : ℂ) * (2*z) = 2 * (Real.pi*z) := by ring
  rw [e] at hp'
  apply Complex.ofReal_injective
  push_cast
  rw [R_cot hd hz, R_cot hd' hz', e, double_cot hp hp', mul_pow (Real.pi : ℂ) z, hz]
  ring

theorem pair {d : ℤ} (hd : ¬ IsSquare d) :
    Irrational (S (quad d)) ∨ Irrational (S (quad (4*d))) := by
  have h0 : d ≠ 0 := fun h => hd (by rw [h]; exact ⟨0,by simp⟩)
  by_contra h
  have h' := not_or.mp h
  obtain ⟨a,ha⟩ := not_not.mp h'.1
  obtain ⟨b,hb⟩ := not_not.mp h'.2
  apply Cartwright.irrational_pi_sq
  let u : ℚ := 1-2*d*a
  let v : ℚ := 1-2*(4*d)*b
  have hu : (u : ℝ) = R d := by unfold u R; push_cast; rw [ha]
  have hv : (v : ℝ) = R (4*d) := by unfold v R; push_cast; rw [hb]
  refine ⟨(u^2-u*v)/d, ?_⟩
  push_cast
  rw [hu,hv,div_eq_iff (by exact_mod_cast h0 : (d : ℝ) ≠ 0)]
  linarith [doubling hd]

theorem two_or_eight : Irrational (S (quad 2)) ∨ Irrational (S (quad 8)) := by
  apply pair (d := 2)
  rintro ⟨a,ha⟩
  rcases le_or_gt a (-2) with h|h
  · nlinarith
  rcases le_or_gt 2 a with h'|h'
  · nlinarith
  interval_cases a <;> norm_num at ha

theorem arbitrarily_large (N : ℕ) :
    ∃ d : ℤ, (N : ℤ) < d ∧ Irreducible (quad d) ∧ (quad d).natDegree = 2 ∧
      Irrational (∑' n : ℕ, 1 / (((quad d).eval ((n : ℤ) + 1) : ℤ) : ℝ)) := by
  have h2 : ¬ IsSquare (2 : ℤ) := by
    rintro ⟨a,ha⟩
    rcases le_or_gt a (-2) with h|h
    · nlinarith
    rcases le_or_gt 2 a with h'|h'
    · nlinarith
    interval_cases a <;> norm_num at ha
  let d : ℤ := ((N : ℤ)+1)^2 * 2
  have hd : ¬ IsSquare d := scale h2 (by omega)
  have hN : (N : ℤ) < d := by unfold d; nlinarith
  rcases pair hd with h|h
  · exact ⟨d,hN,irr_quad hd,degree_quad _,h⟩
  · exact ⟨4*d, by omega, irr_quad (scale_four hd),degree_quad _,h⟩
end MO311485
end
