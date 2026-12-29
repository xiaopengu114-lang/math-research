import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.WellQuasiOrder
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# OEIS A245046 — conditional reduction, Lean 4.34.1
The final declaration A245046.conditional_main takes TWO unproved arithmetic
estimates as explicit arguments. This is not an unconditional solution.
The set of solutions is copied from the Left to Solve problem statement
(credit Sudharsan Rajendiran, https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a245046.lean).
For the intended mathematical inputs see OpenAI, Vojta's conjecture and strong
Bombieri–Lang, Theorem A. No external proof library is imported here.
-/

/-! ## 1. FibCase -/

namespace A245046

private theorem fibAddInt (i h : ℕ) :
    (Nat.fib (i + h + 1) : ℤ) = (Nat.fib i : ℤ) * Nat.fib h +
      (Nat.fib (i + 1) : ℤ) * Nat.fib (h + 1) := by
  exact_mod_cast Nat.fib_add i h

/-- Cassini's identity, written in terms of two consecutive Fibonacci numbers. -/
theorem fibCassini (i : ℕ) :
    (Nat.fib i : ℤ)^2 + (Nat.fib i : ℤ) * Nat.fib (i + 1) -
      (Nat.fib (i + 1) : ℤ)^2 = -((-1 : ℤ)^i) := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    change (Nat.fib (i + 1) : ℤ)^2 + (Nat.fib (i + 1) : ℤ) * Nat.fib (i + 2) -
      (Nat.fib (i + 2) : ℤ)^2 = -((-1 : ℤ)^(i + 1))
    calc
      _ = -((Nat.fib i : ℤ)^2 + (Nat.fib i : ℤ) * Nat.fib (i + 1) -
          (Nat.fib (i + 1) : ℤ)^2) := by rw [Nat.fib_add_two, Nat.cast_add]; ring
      _ = _ := by rw [ih, pow_succ]; ring

/-- Catalan's identity in the form needed for a fixed even index gap. -/
theorem fibCatalan (i h : ℕ) :
    (Nat.fib i : ℤ) * Nat.fib (i + 2 * h) - (Nat.fib (i + h) : ℤ)^2 =
      -((-1 : ℤ)^i) * (Nat.fib h : ℤ)^2 := by
  cases h with
  | zero => simp; ring
  | succ h =>
    have h₁ := fibAddInt i h
    have h₂ := fibAddInt (i + 1) h
    have h₃ := fibAddInt (i + h + 1) h
    rw [show i + h + 1 + h + 1 = i + 2 * (h + 1) by omega,
      show i + h + 1 + 1 = i + 1 + h + 1 by omega] at h₃
    rw [h₁, h₂] at h₃
    change (Nat.fib i : ℤ) * Nat.fib (i + 2 * (h + 1)) -
      (Nat.fib (i + (h + 1)) : ℤ)^2 = -((-1 : ℤ)^i) * (Nat.fib (h + 1) : ℤ)^2
    rw [h₃, ← add_assoc i h 1, h₁]
    rw [show i + 1 + 1 = i + 2 by omega, Nat.fib_add_two (n := i), Nat.cast_add]
    calc
      _ = ((Nat.fib i : ℤ)^2 + (Nat.fib i : ℤ) * Nat.fib (i + 1) -
          (Nat.fib (i + 1) : ℤ)^2) * (Nat.fib (h + 1) : ℤ)^2 := by ring
      _ = _ := by rw [fibCassini]

/-- Non-Fibonacci square roots at a fixed even index gap are explicitly bounded. -/
theorem equalGapBound (B h k i : ℕ) (hnonfib : ¬ ∃ m, Nat.fib m = k)
    (heq : k^2 + B = Nat.fib i * Nat.fib (i + 2*h)) :
    k ≤ B + (Nat.fib h)^2 := by
  have heq' : (k : ℤ)^2 + B = (Nat.fib i : ℤ) * Nat.fib (i + 2*h) := by
    exact_mod_cast heq
  let a := (Nat.fib (i + h) : ℤ)
  have hapos : 0 ≤ a := by dsimp [a]; positivity
  have hkpos : 0 ≤ (k : ℤ) := by positivity
  have hab : (k : ℤ) ≠ a := by
    intro hab
    apply hnonfib
    refine ⟨i+h, ?_⟩
    dsimp [a] at hab
    exact_mod_cast hab.symm
  have hcat := fibCatalan i h
  change (Nat.fib i : ℤ) * Nat.fib (i + 2*h) - a^2 =
    -((-1 : ℤ)^i) * (Nat.fib h : ℤ)^2 at hcat
  have hsign (m : ℕ) : (-1 : ℤ)^m = 1 ∨ (-1 : ℤ)^m = -1 := by
    induction m with
    | zero => simp
    | succ m ih => rcases ih with h | h <;> simp [pow_succ, h]
  have hdifference :
      -((B : ℤ) + (Nat.fib h : ℤ)^2) ≤ (k : ℤ)^2 - a^2 ∧
      (k : ℤ)^2 - a^2 ≤ (B : ℤ) + (Nat.fib h : ℤ)^2 := by
    have hBpos : 0 ≤ (B : ℤ) := by positivity
    rcases hsign i with heven | hodd
    · rw [heven] at hcat
      constructor <;> nlinarith [sq_nonneg (Nat.fib h : ℤ)]
    · rw [hodd] at hcat
      constructor <;> nlinarith [sq_nonneg (Nat.fib h : ℤ)]
  have hsum : 0 ≤ (k : ℤ) + a := by omega
  have hbound : (k : ℤ) ≤ (B : ℤ) + (Nat.fib h : ℤ)^2 := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hdiff : 1 ≤ a - (k : ℤ) := by omega
      have hmul := mul_le_mul_of_nonneg_right hdiff hsum
      nlinarith [hdifference.1]
    · have hdiff : 1 ≤ (k : ℤ) - a := by omega
      have hmul := mul_le_mul_of_nonneg_right hdiff hsum
      nlinarith [hdifference.2]
  exact_mod_cast hbound

/-- The fixed even index gap case of A245046. -/
theorem equalGap (B h : ℕ) (_hB : 0 < B) :
    {k : ℕ | (¬ ∃ m, Nat.fib m = k) ∧ ∃ i : ℕ,
      k^2+B = Nat.fib i * Nat.fib (i+2*h)}.Finite := by
  apply (Finset.range (B + (Nat.fib h)^2 + 1)).finite_toSet.subset
  intro k hk
  obtain ⟨hnonfib, i, heq⟩ := hk
  have hbound := equalGapBound B h k i hnonfib heq
  simpa only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] using hbound

section Binet

variable {K : Type*} [CommRing K]

private theorem powRecurrence (x : K) (hx : x^2 = x + 1) (n : ℕ) :
    x^(n+2) = x^n + x^(n+1) := by
  calc
    _ = x^n * x^2 := by rw [pow_add]
    _ = x^n * (x + 1) := by rw [hx]
    _ = _ := by rw [pow_succ x n]; ring

/-- Binet's formula without division, valid for a root of `X²-X-1`. -/
theorem fibBinet (x : K) (hx : x^2 = x + 1) (n : ℕ) :
    (2*x-1) * (Nat.fib n : K) = x^n - (1-x)^n := by
  have hy : (1-x)^2 = (1-x) + 1 := by
    calc
      _ = x^2 - 2*x + 1 := by ring
      _ = _ := by rw [hx]; ring
  have h (n : ℕ) : (2*x-1) * (Nat.fib n : K) = x^n - (1-x)^n ∧
      (2*x-1) * (Nat.fib (n+1) : K) = x^(n+1) - (1-x)^(n+1) := by
    induction n with
    | zero =>
      constructor
      · simp
      · simp
        ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change (2*x-1) * (Nat.fib (n+2) : K) = x^(n+2) - (1-x)^(n+2)
      rw [Nat.fib_add_two, Nat.cast_add, mul_add, ih.1, ih.2,
        powRecurrence x hx n, powRecurrence (1-x) hy n]
      ring
  exact (h n).1

/-- Multiplying Binet's formula by a power of its root. -/
theorem fibBinetUnit (x : K) (hx : x^2 = x + 1) (n : ℕ) :
    (2*x-1)*x^n*(Nat.fib n : K) = (x^n)^2 - (-1 : K)^n := by
  have hxy : x * (1-x) = -1 := by
    calc
      _ = x - x^2 := by ring
      _ = _ := by rw [hx]; ring
  calc
    _ = x^n * ((2*x-1) * (Nat.fib n : K)) := by ring
    _ = x^n * (x^n - (1-x)^n) := by rw [fibBinet x hx n]
    _ = (x^n)^2 - (x * (1-x))^n := by rw [mul_pow]; ring
    _ = _ := by rw [hxy]

/-- The product identity used to define the curve in A245046. -/
theorem binetProduct (x : K) (hx : x^2 = x + 1) (i j : ℕ) :
    ((x^i)^2 - (-1 : K)^i) * ((x^j)^2 - (-1 : K)^j) =
      5 * x^i * x^j * ((Nat.fib i : K) * (Nat.fib j : K)) := by
  have hdisc : (2*x-1)^2 = 5 := by
    calc
      _ = 4*x^2 - 4*x + 1 := by ring
      _ = _ := by rw [hx]; ring
  rw [← fibBinetUnit x hx i, ← fibBinetUnit x hx j]
  calc
    _ = (2*x-1)^2 * x^i * x^j * ((Nat.fib i : K) * (Nat.fib j : K)) := by ring
    _ = _ := by rw [hdisc]

/-- Equation (1), taking `X = x^i` and `Y = x^j`. -/
theorem binetEquation (x : K) (hx : x^2 = x + 1) (i j : ℕ) (B k : K)
    (heq : k^2+B = (Nat.fib i : K) * (Nat.fib j : K)) :
    ((x^i)^2 - (-1 : K)^i) * ((x^j)^2 - (-1 : K)^j) - 5*B*x^i*x^j =
      5*x^i*x^j*k^2 := by
  rw [binetProduct x hx i j, ← heq]
  ring

end Binet

end A245046

/-! ## 2. RayIdentities -/

namespace A245046

section RayIdentities

variable {K : Type*} [Field K] [CharZero K]

private theorem rayRoot_ne_zero (x : K) (hx : x^2 = x + 1) : x ≠ 0 := by
  intro h
  rw [h] at hx
  norm_num at hx

omit [CharZero K] in
private theorem rayPower (x : K) (i r t : ℕ) :
    x^(i+2*r*t) = x^i * (x^t)^(2*r) := by
  rw [pow_add, Nat.mul_comm (2*r) t, pow_mul]

omit [CharZero K] in
private theorem raySign (i r t : ℕ) :
    (-1 : K)^(i+2*r*t) = (-1 : K)^i := by
  rw [pow_add, mul_assoc 2 r t, pow_mul]
  norm_num

omit [CharZero K] in
private theorem rayPowerSquare (z : K) (r : ℕ) :
    z^(4*r) = (z^(2*r))^2 := by
  rw [← pow_mul]
  congr 1
  omega

omit [CharZero K] in
private theorem rayPowerProduct (z : K) (r s : ℕ) :
    z^(2*(r+s)) = z^(2*r)*z^(2*s) := by
  rw [Nat.mul_add, pow_add]

/-- Equation (1) after restriction to `i+2rt, j+2st` and division by the
constant leading coefficient. This is the identity for the two moving indices. -/
theorem rayIdentity (x : K) (hx : x^2 = x + 1) (B i j r s t k : ℕ)
    (heq : k^2+B = Nat.fib (i+2*r*t)*Nat.fib (j+2*s*t)) :
    ((x^t)^(4*r)-(-1 : K)^i/(x^i)^2)*((x^t)^(4*s)-(-1 : K)^j/(x^j)^2) -
        (5*(B : K)/(x^i*x^j))*(x^t)^(2*(r+s)) =
      (5/(x^i*x^j))*(x^t)^(2*(r+s))*(k : K)^2 := by
  have hcast : (k : K)^2+B =
      (Nat.fib (i+2*r*t) : K)*(Nat.fib (j+2*s*t) : K) := by exact_mod_cast heq
  have h := binetEquation x hx (i+2*r*t) (j+2*s*t) (B : K) (k : K) hcast
  rw [rayPower x i r t, rayPower x j s t, raySign i r t, raySign j s t] at h
  let c := x^i
  let d := x^j
  let z := x^t
  have hc : c ≠ 0 := pow_ne_zero _ (rayRoot_ne_zero x hx)
  have hd : d ≠ 0 := pow_ne_zero _ (rayRoot_ne_zero x hx)
  change ((c*z^(2*r))^2-(-1 : K)^i)*((d*z^(2*s))^2-(-1 : K)^j) -
    5*(B : K)*(c*z^(2*r))*(d*z^(2*s)) =
      5*(c*z^(2*r))*(d*z^(2*s))*(k : K)^2 at h
  change (z^(4*r)-(-1 : K)^i/c^2)*(z^(4*s)-(-1 : K)^j/d^2) -
      (5*(B : K)/(c*d))*z^(2*(r+s)) = (5/(c*d))*z^(2*(r+s))*(k : K)^2
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 hd))
  calc
    _ = ((c*z^(2*r))^2-(-1 : K)^i)*((d*z^(2*s))^2-(-1 : K)^j) -
        5*(B : K)*(c*z^(2*r))*(d*z^(2*s)) := by
      rw [rayPowerSquare z r, rayPowerSquare z s, rayPowerProduct z r s]
      field_simp [hc, hd]
    _ = 5*(c*z^(2*r))*(d*z^(2*s))*(k : K)^2 := h
    _ = _ := by rw [rayPowerProduct z r s]; field_simp [hc, hd]

/-- The monic ray identity when the first Fibonacci index is fixed. -/
theorem verticalRayIdentity (x : K) (hx : x^2 = x + 1) (B i j s t k : ℕ)
    (hi : 0 < i) (heq : k^2+B = Nat.fib i * Nat.fib (j+2*s*t)) :
    (x^t)^(4*s)-((2*x-1)*(B : K)/((Nat.fib i : K)*x^j))*(x^t)^(2*s) -
        (-1 : K)^j/(x^j)^2 =
      ((2*x-1)/((Nat.fib i : K)*x^j))*(x^t)^(2*s)*(k : K)^2 := by
  let f := (Nat.fib i : K)
  let d := x^j
  let z := x^t
  have hf : f ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.fib_pos.mpr hi))
  have hd : d ≠ 0 := pow_ne_zero _ (rayRoot_ne_zero x hx)
  have hcast : (k : K)^2+B = f * (Nat.fib (j+2*s*t) : K) := by
    dsimp [f]
    exact_mod_cast heq
  have hunit := fibBinetUnit x hx (j+2*s*t)
  rw [rayPower x j s t, raySign j s t] at hunit
  change (2*x-1)*(d*z^(2*s))*(Nat.fib (j+2*s*t) : K) =
    (d*z^(2*s))^2-(-1 : K)^j at hunit
  have h : f * ((d*z^(2*s))^2-(-1 : K)^j) =
      (2*x-1)*(d*z^(2*s))*((k : K)^2+B) := by
    calc
      _ = f * ((2*x-1)*(d*z^(2*s))*(Nat.fib (j+2*s*t) : K)) := by rw [hunit]
      _ = (2*x-1)*(d*z^(2*s))*(f*(Nat.fib (j+2*s*t) : K)) := by ring
      _ = _ := by rw [← hcast]
  change z^(4*s)-((2*x-1)*(B : K)/(f*d))*z^(2*s) - (-1 : K)^j/d^2 =
    ((2*x-1)/(f*d))*z^(2*s)*(k : K)^2
  apply mul_left_cancel₀ (mul_ne_zero hf (pow_ne_zero 2 hd))
  calc
    _ = f*((d*z^(2*s))^2-(-1 : K)^j) - (2*x-1)*(B : K)*d*z^(2*s) := by
      rw [rayPowerSquare z s]
      field_simp [hf, hd]
      ring
    _ = (2*x-1)*d*z^(2*s)*(k : K)^2 := by rw [h]; ring
    _ = _ := by field_simp [hf, hd]

end RayIdentities

end A245046

/-! ## 3. Lines -/

namespace A245046

open scoped BigOperators

/-- At a zero of a finite exponential sum, two distinct exponents differ by at
most a fixed natural number. The bound is independent of the evaluation point. -/
theorem exponential_zero_gap (S : Finset (ℕ × ℕ)) (hS : S.Nonempty)
    (f : ℕ × ℕ → ℝ) (hf : ∀ p ∈ S, f p ≠ 0) (x : ℝ) (hx : 1 < x) :
    ∃ B : ℕ, ∀ i j : ℕ, (∑ p ∈ S, f p * x ^ (p.1 * i + p.2 * j)) = 0 →
      ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧
        q.1 * i + q.2 * j ≤ p.1 * i + p.2 * j ∧
        p.1 * i + p.2 * j ≤ q.1 * i + q.2 * j + B := by
  classical
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  let A : ℝ := ∑ p ∈ S, |f p|
  obtain ⟨u, hu, hu_le⟩ := S.exists_min_image (fun p => |f p|) hS
  have hu_pos : 0 < |f u| := abs_pos.mpr (hf u hu)
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt (A / |f u|) hx
  have hB' : A < x ^ B * |f u| := (div_lt_iff₀ hu_pos).mp hB
  refine ⟨B, fun i j hz => ?_⟩
  let E : ℕ × ℕ → ℕ := fun p => p.1 * i + p.2 * j
  obtain ⟨p, hp, hp_max⟩ := S.exists_max_image E hS
  suffices ∃ q ∈ S.erase p, E p ≤ E q + B by
    obtain ⟨q, hq, hgap⟩ := this
    have hq' := Finset.mem_erase.mp hq
    exact ⟨p, hp, q, hq'.2, Ne.symm hq'.1, hp_max q hq'.2, hgap⟩
  by_contra hn
  have hsum : (∑ q ∈ S.erase p, f q * x ^ E q) = -(f p * x ^ E p) := by
    have h := Finset.sum_erase_add S (fun q => f q * x ^ E q) hp
    change (∑ q ∈ S, f q * x ^ E q) = 0 at hz
    rw [hz] at h
    linarith
  have htriangle : |f p| * x ^ E p ≤ ∑ q ∈ S.erase p, |f q| * x ^ E q := by
    have h := Finset.abs_sum_le_sum_abs (fun q => f q * x ^ E q) (S.erase p)
    simpa only [hsum, abs_neg, abs_mul, abs_pow, abs_of_pos hx0] using h
  have hterm : ∀ q ∈ S.erase p, x ^ (E q + B) ≤ x ^ E p := by
    intro q hq
    apply pow_le_pow_right₀ hx.le
    exact Nat.le_of_lt (Nat.lt_of_not_ge (fun h => hn ⟨q, hq, h⟩))
  have htotal : |f p| * x ^ E p * x ^ B ≤ A * x ^ E p := by
    calc
      |f p| * x ^ E p * x ^ B ≤ (∑ q ∈ S.erase p, |f q| * x ^ E q) * x ^ B :=
        mul_le_mul_of_nonneg_right htriangle (pow_nonneg hx0.le B)
      _ = ∑ q ∈ S.erase p, |f q| * x ^ (E q + B) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        simp only [E, pow_add, mul_assoc]
      _ ≤ ∑ q ∈ S.erase p, |f q| * x ^ E p := by
        exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hterm q hq) (abs_nonneg _)
      _ ≤ ∑ q ∈ S, |f q| * x ^ E p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p S)
        intro q _ _
        exact mul_nonneg (abs_nonneg _) (pow_nonneg hx0.le _)
      _ = A * x ^ E p := by simp only [A, Finset.sum_mul]
  have hstrict : A * x ^ E p < |f p| * x ^ E p * x ^ B := by
    have h := lt_of_lt_of_le hB' (mul_le_mul_of_nonneg_left (hu_le p hp) (pow_nonneg hx0.le B))
    have h' := mul_lt_mul_of_pos_right h (pow_pos hx0 (E p))
    convert h' using 1
    ring
  exact (not_lt_of_ge htotal) hstrict

/-- Zeros of a nonzero polynomial evaluated on powers of a fixed real number
greater than one are contained in finitely many affine lines in the exponent
lattice. Each line has a nonzero normal. -/
theorem exponential_zeros_finite_lines (S : Finset (ℕ × ℕ)) (hS : S.Nonempty)
    (f : ℕ × ℕ → ℝ) (hf : ∀ p ∈ S, f p ≠ 0) (x : ℝ) (hx : 1 < x) :
    ∃ L : Finset (ℤ × ℤ × ℤ), ∀ i j : ℕ,
      (∑ p ∈ S, f p * x ^ (p.1 * i + p.2 * j)) = 0 →
      ∃ l ∈ L, (l.1 ≠ 0 ∨ l.2.1 ≠ 0) ∧
        l.1 * (i : ℤ) + l.2.1 * (j : ℤ) = l.2.2 := by
  classical
  obtain ⟨B, hB⟩ := exponential_zero_gap S hS f hf x hx
  let toLine : (ℕ × ℕ) × (ℕ × ℕ) × ℕ → ℤ × ℤ × ℤ := fun t =>
    ((t.1.1 : ℤ) - (t.2.1.1 : ℤ), (t.1.2 : ℤ) - (t.2.1.2 : ℤ), t.2.2)
  let L := (S ×ˢ (S ×ˢ Finset.range (B + 1))).image toLine
  refine ⟨L, fun i j hz => ?_⟩
  obtain ⟨p, hp, q, hq, hneq, hle, hgap⟩ := hB i j hz
  let d := p.1 * i + p.2 * j - (q.1 * i + q.2 * j)
  have hd : d ≤ B := by dsimp [d]; omega
  have hline : (p.1 * i + p.2 * j : ℕ) = d + (q.1 * i + q.2 * j) := by
    dsimp [d]
    omega
  refine ⟨toLine (p, q, d), ?_, ?_, ?_⟩
  · apply Finset.mem_image.mpr
    exact ⟨(p, q, d), Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hd)⟩⟩, rfl⟩
  · dsimp [toLine]
    by_contra hn
    push Not at hn
    have h1 : p.1 = q.1 := by omega
    have h2 : p.2 = q.2 := by omega
    exact hneq (Prod.ext h1 h2)
  · dsimp [toLine]
    have hcast : (p.1 : ℤ) * (i : ℤ) + (p.2 : ℤ) * (j : ℤ) =
        (d : ℤ) + ((q.1 : ℤ) * (i : ℤ) + (q.2 : ℤ) * (j : ℤ)) := by
      exact_mod_cast hline
    linarith [hcast]

end A245046

/-! ## 4. Param -/

namespace A245046

def Hit (B k i j : ℕ) : Prop :=
  0 < i ∧ i < j ∧ (¬ ∃ m, Nat.fib m = k) ∧ k^2+B = Nat.fib i * Nat.fib j

def Ray (B i j r s : ℕ) : Set ℕ :=
  {k | ∃ t : ℕ, Hit B k (i + 2*r*t) (j + 2*s*t)}

theorem finite_line (B : ℕ)
    (hray : ∀ i j r s : ℕ, 0 < i → i < j → r ≤ s → 0 < s → (Ray B i j r s).Finite)
    (a b c : ℤ) (hne : a ≠ 0 ∨ b ≠ 0) :
    {k : ℕ | ∃ i j, Hit B k i j ∧ a*i + b*j = c}.Finite := by
  classical
  let S := {k : ℕ | ∃ i j, Hit B k i j ∧ a*i + b*j = c}
  change S.Finite
  by_contra hInf
  let e : ℕ ↪ S := Set.Infinite.natEmbedding S hInf
  have sel : ∀ n, ∃ i j, Hit B (e n).val i j ∧ a*i + b*j = c := fun n => (e n).property
  choose I J H using sel
  obtain ⟨u,v,huv,hle⟩ := wellQuasiOrdered_le (fun n => (I n, J n - I n))
  have hi : I u ≤ I v := hle.1
  have hg : J u - I u ≤ J v - I v := hle.2
  obtain ⟨⟨_,hu,_,eu⟩,lu⟩ := H u
  obtain ⟨⟨_,hv,_,ev⟩,lv⟩ := H v
  have hj : J u < J v := by
    by_contra! h
    have eqI : I u = I v := by omega
    have eqJ : J u = J v := by omega
    rw [eqI, eqJ] at eu
    have eqK : (e u).val = (e v).val :=
      Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.add_right_cancel (eu.trans ev.symm))
    exact huv.ne (e.injective (Subtype.ext eqK))
  let r := I v - I u
  let s := J v - J u
  have hs : 0 < s := by unfold s; omega
  have hrs : r ≤ s := by unfold r s; omega
  have hdir : a * (r:ℤ) + b * (s:ℤ) = 0 := by
    dsimp [r,s]
    rw [Nat.cast_sub hi, Nat.cast_sub hj.le]
    linarith
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_add] at hdir
    exact (mul_ne_zero (hne.resolve_left (not_not.mpr h)) (by omega)) hdir
  let F (d : Fin (2*s)) := {k : ℕ | ∃ i j, Hit B k i j ∧ a*i + b*j = c ∧ j % (2*s) = d.val}
  have hf : ∀ d, (F d).Finite := by
    intro d
    by_cases h : ∃ j : ℕ, ∃ i k, Hit B k i j ∧ a*i + b*j = c ∧ j % (2*s) = d.val
    · let j₀ := Nat.find h
      obtain ⟨i₀,k₀,h₀,l₀,m₀⟩ := Nat.find_spec h
      change a*i₀ + b*(j₀:ℤ) = c at l₀
      change j₀ % (2*s) = d.val at m₀
      refine (hray i₀ j₀ r s h₀.1 h₀.2.1 hrs hs).subset ?_
      rintro k ⟨i,j,hk,lk,mk⟩
      have hle' : j₀ ≤ j := Nat.find_min' h ⟨i,k,hk,lk,mk⟩
      have hdiv : j₀/(2*s) ≤ j/(2*s) := Nat.div_le_div_right hle'
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hdiv
      have eqj : j = j₀ + 2*s*t := by
        have e1 := Nat.mod_add_div j (2*s)
        have e2 := Nat.mod_add_div j₀ (2*s)
        rw [ht, mk, Nat.mul_add] at e1
        rw [m₀] at e2
        omega
      have eqi : i = i₀ + 2*r*t := by
        apply Int.natCast_inj.mp
        apply mul_left_cancel₀ ha
        rw [eqj] at lk
        push_cast at lk ⊢
        linear_combination lk - l₀ - 2 * (t:ℤ) * hdir
      exact ⟨t, by rw [← eqi, ← eqj]; exact hk⟩
    · refine Set.finite_empty.subset ?_
      rintro k ⟨i,j,hk,lk,mk⟩
      exact (h ⟨j,i,k,hk,lk,mk⟩).elim
  apply hInf
  refine (Set.finite_iUnion hf).subset ?_
  rintro k ⟨i,j,hk,l⟩
  exact Set.mem_iUnion.mpr ⟨⟨j%(2*s), Nat.mod_lt _ (by omega)⟩, i,j,hk,l,rfl⟩

end A245046

/-! ## 5. Geometry -/

namespace A245046
section Geometry

variable {K : Type*} [Field K] [CharZero K]

/-- On the open torus the two partial derivatives of the cleared
bidegree (2,2) equation cannot both vanish on the curve. -/
theorem torus_gradient (B : ℕ) (hB : 0 < B) (a b x y : K)
    (ha : a^2 = 1) (hb : b^2 = 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hg : (x^2-a)*(y^2-b) = 5*(B:K)*x*y) :
    2*x*(y^2-b) ≠ 5*(B:K)*y ∨ 2*y*(x^2-a) ≠ 5*(B:K)*x := by
  by_contra! h
  obtain ⟨dx,dy⟩ := h
  have hB' : (B:K) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hn : (x^2-a)*(y^2-b) ≠ 0 := by
    rw [hg]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hB') hx) hy
  have h1 : (x^2+a)*(y^2-b) = 0 := by linear_combination x*dx - hg
  have h2 : (y^2+b)*(x^2-a) = 0 := by linear_combination y*dy - hg
  have ex : x^2 = -a := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp h1).resolve_right (right_ne_zero_of_mul hn))
  have ey : y^2 = -b := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp h2).resolve_right (left_ne_zero_of_mul hn))
  have hxy : (4:K)*x*y = 5*(B:K) := by
    apply mul_right_cancel₀ hy
    linear_combination dx + 2*x*ey
  have hp := congrArg (fun u : K => u^2) hxy
  rw [mul_pow, mul_pow, ex, ey, mul_pow] at hp
  have hp' := congrArg (fun u : K => u^2) hp
  simp only [mul_pow, neg_sq, ha, hb, mul_one] at hp'
  have hh : (4^2 : ℕ)^2 = (5^2:ℕ)^2 * (B^2)^2 := by exact_mod_cast hp'
  have h1B : 1 ≤ (B^2)^2 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

/-- Boundary restrictions are simple at both roots, away from the corners. -/
theorem boundary_simple (a t : K) (ha : a^2 = 1) (ht : t^2=a) :
    t ≠ 0 ∧ 2*t ≠ 0 := by
  have h : t ≠ 0 := by
    rintro rfl
    rw [← ht] at ha
    norm_num at ha
  exact ⟨h,mul_ne_zero (by norm_num) h⟩

end Geometry
end A245046

/-! ## 6. Surface -/

namespace A245046

open scoped BigOperators

/-- The arithmetic form of the surface estimate. The exceptional set is
represented on the torus by a single nonzero polynomial, whose exponential
sum may include the exceptional polynomials for all four parity choices.
The inequality must hold on all indicated Fibonacci-product points outside
this set. -/
def SurfaceEstimate (x : ℝ) (B : ℕ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), S.Nonempty ∧ ∃ f : ℕ × ℕ → ℝ,
    (∀ p ∈ S, f p ≠ 0) ∧ ∃ C : ℝ, ∀ k i j : ℕ,
    0 < k → 0 < i → i < j →
    ((x^i)^2 - (-1 : ℝ)^i) * ((x^j)^2 - (-1 : ℝ)^j) - 5*(B : ℝ)*x^i*x^j =
      5*x^i*x^j*(k : ℝ)^2 →
    (∑ p ∈ S, f p * x ^ (p.1 * i + p.2 * j)) ≠ 0 →
    (3/4 : ℝ)*((i : ℝ)+(j : ℝ))*Real.log x ≤ Real.log (k : ℝ)+C

/-- All sufficiently large solutions lie on the zero set of a nonzero
exponential polynomial. -/
def Surface (x : ℝ) (B : ℕ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), S.Nonempty ∧ ∃ f : ℕ × ℕ → ℝ,
    (∀ p ∈ S, f p ≠ 0) ∧ ∃ N : ℕ, ∀ k i j : ℕ,
    Hit B k i j → N < k → (∑ p ∈ S, f p * x ^ (p.1 * i + p.2 * j)) = 0

/-- Fibonacci numbers grow at most as fast as powers of the positive root
of `X²-X-1`. -/
theorem fib_le_golden_power (x : ℝ) (hx : x^2 = x+1) (hx1 : 1 < x) (n : ℕ) :
    (Nat.fib n : ℝ) ≤ x^n := by
  have h (n : ℕ) : (Nat.fib n : ℝ) ≤ x^n ∧ (Nat.fib (n+1) : ℝ) ≤ x^(n+1) := by
    induction n with
    | zero =>
      constructor
      · simp
      · simpa using hx1.le
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change (Nat.fib (n+2) : ℝ) ≤ x^(n+2)
      rw [Nat.fib_add_two, Nat.cast_add, pow_add x n 2, hx, mul_add, mul_one, ← pow_succ]
      linarith [ih.1, ih.2]
  exact (h n).1

/-- Section 1's logarithmic inequality bounds every solution outside the
exceptional polynomial by a constant. -/
theorem surface_of_estimate (x : ℝ) (hx : x^2=x+1) (hx1 : 1<x)
    (B : ℕ) (hB : 0<B) (he : SurfaceEstimate x B) : Surface x B := by
  obtain ⟨S, hS, f, hf, C, hEstimate⟩ := he
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2*C))
  refine ⟨S, hS, f, hf, N, ?_⟩
  intro k i j hHit hlarge
  by_contra hnonzero
  obtain ⟨hi, hij, _, heq⟩ := hHit
  have hkpos : 0 < k := by omega
  have hkcastpos : 0 < (k : ℝ) := by exact_mod_cast hkpos
  have hBcastpos : 0 < (B : ℝ) := by exact_mod_cast hB
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hcast : (k : ℝ)^2+B = (Nat.fib i : ℝ)*(Nat.fib j : ℝ) := by exact_mod_cast heq
  have hEquation := binetEquation x hx i j (B : ℝ) (k : ℝ) hcast
  have hest := hEstimate k i j hkpos hi hij hEquation hnonzero
  have hprod : (Nat.fib i : ℝ)*(Nat.fib j : ℝ) ≤ x^(i+j) := by
    calc
      _ ≤ x^i*x^j :=
        mul_le_mul (fib_le_golden_power x hx hx1 i) (fib_le_golden_power x hx hx1 j)
          (by positivity) (pow_nonneg hxpos.le _)
      _ = _ := (pow_add x i j).symm
  have hkpow : (k : ℝ)^2 < x^(i+j) := by linarith
  have hlog := Real.log_lt_log (show 0 < (k : ℝ)^2 by positivity) hkpow
  rw [Real.log_pow, Real.log_pow, Nat.cast_add] at hlog
  norm_num at hlog
  have hNk : (N : ℝ) < (k : ℝ) := by exact_mod_cast hlarge
  have hloglarge := Real.log_lt_log (Real.exp_pos _) (hN.trans hNk)
  rw [Real.log_exp] at hloglarge
  linarith

end A245046

/-! ## 7. Curve -/

namespace A245046
open Polynomial

/-- The remaining one-variable input. U collects all even multiplicities. -/
def CurveEstimate (x : ℝ) : Prop :=
  ∀ (U Q : ℝ[X]), Squarefree Q → 0 < Q.natDegree → Q.eval 0 ≠ 0 →
  ∀ (c : ℝ), 0 < c → ∀ m : ℕ, ∃ N : ℕ, ∀ t k : ℕ, 0 < k →
    (U.eval (x^t))^2 * Q.eval (x^t) = c * (x^t)^m * (k:ℝ)^2 → t ≤ N

theorem hit_pos {B k i j : ℕ} (h : Hit B k i j) : 0 < k := by
  by_contra! hk
  exact h.2.2.1 ⟨0, by simp [show k = 0 by omega]⟩

theorem ray_finite_of_bounded (B i j r s N : ℕ)
    (h : ∀ t k, Hit B k (i+2*r*t) (j+2*s*t) → t ≤ N) :
    (Ray B i j r s).Finite := by
  let F (t : ℕ) := {k | Hit B k (i+2*r*t) (j+2*s*t)}
  have hF (t : ℕ) : (F t).Subsingleton := by
    intro a ha b hb
    exact Nat.pow_left_injective (by decide : 2 ≠ 0)
      (Nat.add_right_cancel (ha.2.2.2.trans hb.2.2.2.symm))
  refine ((Set.finite_Iic N).biUnion (t := F) (fun t _ => (hF t).finite)).subset ?_
  rintro k ⟨t,hk⟩
  exact Set.mem_biUnion (h t k hk) hk

theorem ray_square (x : ℝ) (hx : 1 < x) (hc : CurveEstimate x)
    (B i j r s : ℕ) (p : ℝ[X]) (hp : p.eval 0 ≠ 0)
    (c : ℝ) (hcpos : 0 < c) (m : ℕ)
    (hid : ∀ t k, Hit B k (i+2*r*t) (j+2*s*t) →
      p.eval (x^t) = c * (x^t)^m * (k:ℝ)^2)
    (hinf : (Ray B i j r s).Infinite) :
    ∃ q : ℝ[X], q^2 = p := by
  obtain ⟨U,Q,he,hQ⟩ := exists_sq_mul_squarefree p
  have evalp (z : ℝ) : p.eval z = (U.eval z)^2 * Q.eval z := by
    rw [← he, eval_mul, eval_pow]
  have hQ0 : Q.eval 0 ≠ 0 := by
    intro h
    exact hp (by rw [evalp, h, mul_zero])
  have hd : Q.natDegree = 0 := by
    by_contra h
    obtain ⟨N,hN⟩ := hc U Q hQ (Nat.pos_of_ne_zero h) hQ0 c hcpos m
    apply hinf
    refine ray_finite_of_bounded B i j r s N ?_
    intro t k hk
    exact hN t k (hit_pos hk) ((evalp _).symm.trans (hid t k hk))
  obtain ⟨k,t,hk⟩ := hinf.nonempty
  have hkp := hit_pos hk
  have hx0 : 0 < x := by linarith
  have hpos : 0 < p.eval (x^t) := by rw [hid t k hk]; positivity
  have hconst : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hd
  rw [evalp, hconst, eval_C] at hpos
  have hcoeff := pos_of_mul_pos_right hpos (sq_nonneg _)
  refine ⟨U * C (Real.sqrt (Q.coeff 0)), ?_⟩
  rw [mul_pow, ← map_pow, Real.sq_sqrt hcoeff.le, ← hconst, he]

end A245046

/-! ## 8. EqualOdd -/

namespace A245046

open Polynomial

/-- The sign of the constant term of a square forces the two indices to
have the same parity. -/
theorem equal_direction_even_gap (x : ℝ) (hx : 1 < x) (i j s B : ℕ)
    (hs : 0 < s) (hij : i < j)
    (h : ∃ q : ℝ[X], q ^ 2 =
      (X ^ (4*s) - C ((-1 : ℝ)^i / (x^i)^2)) *
      (X ^ (4*s) - C ((-1 : ℝ)^j / (x^j)^2)) -
      C (5*(B : ℝ)/(x^i*x^j)) * X ^ (2*(s+s))) :
    ∃ h : ℕ, j = i + 2*h := by
  obtain ⟨q, hq⟩ := h
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have h4 : 4*s ≠ 0 := by omega
  have h2 : 2*(s+s) ≠ 0 := by omega
  have hval := congrArg (Polynomial.eval (0 : ℝ)) hq
  simp [zero_pow h4, zero_pow h2] at hval
  have hpos := sq_nonneg (q.eval 0)
  rw [hval, div_mul_div_comm, ← pow_add] at hpos
  have hden : 0 < (x^i)^2 * (x^j)^2 := by positivity
  have hnum : 0 ≤ (-1 : ℝ)^(i+j) := by
    simpa using (le_div_iff₀ hden).mp hpos
  have he : Even (i+j) := by
    by_contra hn
    have ho := Nat.not_even_iff_odd.mp hn
    rw [ho.neg_one_pow] at hnum
    norm_num at hnum
  obtain ⟨u, hu⟩ := he
  exact ⟨u-i, by omega⟩

/-- A quadratic in a positive power of X with a nonzero discriminant
cannot be a polynomial square. Completing the square would factor a
nonzero constant into polynomials whose sum has positive degree. -/
theorem polynomial_three_term_not_square (n : ℕ) (hn : 0 < n)
    (a b : ℝ) (hdisc : (a/2)^2 + b ≠ 0) :
    ¬ ∃ q : ℝ[X], q^2 = X^(2*n) - C a * X^n - C b := by
  rintro ⟨q, hq⟩
  let A : ℝ[X] := X^n - C (a/2)
  let U := A-q
  let V := A+q
  have ha : C (a/2) + C (a/2) = C a := by
    rw [← map_add]
    congr 1
    ring
  have hpow : (X : ℝ[X])^(2*n) = (X^n)^2 := by rw [mul_comm 2 n, pow_mul]
  have hprod : U*V = C ((a/2)^2 + b) := by
    calc
      U*V = A^2 - q^2 := by dsimp [U, V]; ring
      _ = C ((a/2)^2 + b) := by
        rw [hq, hpow, map_add, map_pow, ← ha]
        dsimp [A]
        ring
  have hUV : U*V ≠ 0 := by
    rw [hprod]
    exact C_ne_zero.mpr hdisc
  have hU : U ≠ 0 := fun h => hUV (by simp [h])
  have hV : V ≠ 0 := fun h => hUV (by simp [h])
  have hdeg := natDegree_mul hU hV
  rw [hprod, natDegree_C] at hdeg
  have hcU : U.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hcV : V.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hsum : U+V = X^n + X^n - C a := by
    rw [← ha]
    dsimp [U,V,A]
    ring
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff n) hsum
  norm_num [coeff_add, coeff_sub, coeff_C_of_ne_zero hn.ne', hcU, hcV] at hcoeff

/-- The fixed-index line has nonzero discriminant. The odd parity case
would make the integer 5 a rational square. -/
theorem fixed_factor_discriminant (x : ℝ) (hx : 1 < x) (hxq : x^2 = x+1)
    (i j B : ℕ) (hi : 0 < i) (hB : 0 < B) :
    ((2*x-1)*(B : ℝ)/((Nat.fib i : ℝ)*x^j)/2)^2 +
      (-1 : ℝ)^j/(x^j)^2 ≠ 0 := by
  let f : ℝ := Nat.fib i
  let v : ℝ := x^j
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hf : 0 < f := by
    dsimp [f]
    exact_mod_cast Nat.fib_pos.mpr hi
  have hv : 0 < v := pow_pos hx0 j
  have hBr : 0 < (B : ℝ) := by exact_mod_cast hB
  have hsq : (2*x-1)^2 = 5 := by nlinarith
  intro hd
  change ((2*x-1)*(B : ℝ)/(f*v)/2)^2 + (-1 : ℝ)^j/v^2 = 0 at hd
  have hscaled : (2*x-1)^2*(B : ℝ)^2 + 4*(-1 : ℝ)^j*f^2 = 0 := by
    calc
      _ = (((2*x-1)*(B : ℝ)/(f*v)/2)^2 + (-1 : ℝ)^j/v^2) * (4*f^2*v^2) := by
        field_simp [hf.ne', hv.ne']
        ring
      _ = 0 := by rw [hd, zero_mul]
  rw [hsq] at hscaled
  by_cases he : Even j
  · rw [he.neg_one_pow] at hscaled
    nlinarith
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow] at hscaled
    have hreal : (5 : ℝ)*(B : ℝ)^2 = 4*(Nat.fib i : ℝ)^2 := by
      change (5 : ℝ)*(B : ℝ)^2 = 4*f^2
      nlinarith
    have hrat : (5 : ℚ)*(B : ℚ)^2 = 4*(Nat.fib i : ℚ)^2 := by
      exact_mod_cast hreal
    have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
    have hratSq : IsSquare (5 : ℚ) := by
      refine (isSquare_iff_exists_sq _).mpr ⟨2*(Nat.fib i : ℚ)/B, ?_⟩
      field_simp [hBq]
      nlinarith
    have hnatSq : IsSquare (5 : ℕ) := Rat.isSquare_natCast_iff.mp hratSq
    obtain ⟨z, hz⟩ := hnatSq
    have hsmall : z ≤ 2 := by nlinarith
    interval_cases z <;> norm_num at hz

/-- Exclusion of the line with the first index fixed. -/
theorem fixed_factor_not_square (x : ℝ) (hx : 1 < x) (hxq : x^2 = x+1)
    (i j s B : ℕ) (hi : 0 < i) (hs : 0 < s) (hB : 0 < B) :
    ¬ ∃ q : ℝ[X], q^2 =
      X^(4*s) - C ((2*x-1)*(B : ℝ)/((Nat.fib i : ℝ)*x^j))*X^(2*s) -
        C ((-1 : ℝ)^j/(x^j)^2) := by
  have h := polynomial_three_term_not_square (2*s) (by omega)
    ((2*x-1)*(B : ℝ)/((Nat.fib i : ℝ)*x^j)) ((-1 : ℝ)^j/(x^j)^2)
    (fixed_factor_discriminant x hx hxq i j B hi hB)
  simpa [← Nat.mul_assoc] using h

end A245046

/-! ## 9. PolyCase -/

open Polynomial

namespace A245046

section Domain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A monic square has even second nonzero coefficient whenever two is nonzero. -/
theorem two_dvd_secondCoeff_of_monic_square
    (hTwo : (2 : R) ≠ 0) (q : R[X]) (hq : q.Monic) :
    (2 : R) ∣ (q ^ 2 - X ^ (q ^ 2).natDegree).leadingCoeff := by
  have hdeg : q.degree = (X ^ q.natDegree : R[X]).degree := by
    rw [degree_eq_natDegree hq.ne_zero, degree_X_pow]
  have hplus : (q + X ^ q.natDegree).leadingCoeff = (2 : R) := by
    rw [leadingCoeff_add_of_degree_eq hdeg, hq.leadingCoeff, leadingCoeff_X_pow]
    · ring
    · simpa [hq.leadingCoeff, one_add_one_eq_two] using hTwo
  have hfactor : q ^ 2 - X ^ (q ^ 2).natDegree =
      (q - X ^ q.natDegree) * (q + X ^ q.natDegree) := by
    rw [natDegree_pow, two_mul, pow_add]
    ring
  rw [hfactor, leadingCoeff_mul, hplus]
  exact ⟨_, mul_comm _ _⟩

/-- No monic polynomial with unit second highest nonzero coefficient can be
    a square over a domain in which two is nonzero and is not a unit. -/
theorem not_monic_square_of_secondCoeff_isUnit
    (hTwo : (2 : R) ≠ 0) (hN : ¬ IsUnit (2 : R)) (p : R[X])
    (hp : p.Monic) (hu : IsUnit (p - X ^ p.natDegree).leadingCoeff) :
    ¬ ∃ q : R[X], q ^ 2 = p := by
  rintro ⟨q, rfl⟩
  have hl : q.leadingCoeff ^ 2 = 1 := by
    rw [← leadingCoeff_pow, hp.leadingCoeff]
  have hdiv : (2 : R) ∣ (q ^ 2 - X ^ (q ^ 2).natDegree).leadingCoeff := by
    rcases sq_eq_one_iff.mp hl with h | h
    · exact two_dvd_secondCoeff_of_monic_square hTwo q h
    · have hq' : (-q).Monic := by simp [Monic, h]
      simpa using two_dvd_secondCoeff_of_monic_square hTwo (-q) hq'
  rcases hdiv with ⟨z, hz⟩
  rw [hz] at hu
  exact hN ((Commute.all _ _).isUnit_mul_iff.mp hu).1

end Domain

section Fraction

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsIntegrallyClosedIn R K]

/-- A monic polynomial over an integrally closed domain that is a square
    over the fraction field already has a square root over the domain. -/
theorem monic_square_of_fraction_square (p : R[X]) (hp : p.Monic)
    (q : K[X]) (hq : q.Monic) (heq : q ^ 2 = p.map (algebraMap R K)) :
    ∃ q' : R[X], q' ^ 2 = p := by
  have hdvd : q ∣ p.map (algebraMap R K) := ⟨q, by rw [← heq, pow_two]⟩
  have hlift : q ∈ (mapRingHom (algebraMap R K)).range := by
    rw [mem_map_range]
    intro i
    exact IsIntegrallyClosedIn.algebraMap_eq_of_integral (isIntegral_coeff_of_dvd p q hp hq hdvd i)
  obtain ⟨q', hq'⟩ := hlift
  have hqmap : q'.map (algebraMap R K) = q := hq'
  refine ⟨q', map_injective _ (IsIntegralClosure.algebraMap_injective R R K) ?_⟩
  simpa [Polynomial.map_pow, hqmap] using heq

variable [IsDomain R] in
/-- The obstruction also applies to square roots in the fraction field. -/
theorem not_fraction_square_of_secondCoeff_isUnit
    (hTwo : (2 : R) ≠ 0) (hN : ¬ IsUnit (2 : R)) (p : R[X])
    (hp : p.Monic) (hu : IsUnit (p - X ^ p.natDegree).leadingCoeff) :
    ¬ ∃ q : K[X], q ^ 2 = p.map (algebraMap R K) := by
  rintro ⟨q, heq⟩
  have hpK := hp.map (algebraMap R K)
  have hl : q.leadingCoeff ^ 2 = 1 := by
    rw [← leadingCoeff_pow, heq, hpK.leadingCoeff]
  have hex : ∃ q' : R[X], q' ^ 2 = p := by
    rcases sq_eq_one_iff.mp hl with h | h
    · exact monic_square_of_fraction_square p hp q h heq
    · have hq' : (-q).Monic := by simp [Monic, h]
      exact monic_square_of_fraction_square p hp (-q) hq' (by simpa using heq)
  exact not_monic_square_of_secondCoeff_isUnit hTwo hN p hp hu hex

/-- The line polynomial in the unequal positive slope case. -/
noncomputable def linePoly (r s : ℕ) (u v w : R) : R[X] :=
  (X ^ (2*r) - C u) * (X ^ (2*s) - C v) - C w * X ^ (r+s)

variable [IsDomain R] in
/-- This line polynomial cannot be a square, because the coefficient at
    degree `2*s` is the unit `-u` and all intervening coefficients vanish. -/
theorem unequalSlope_not_square (r s : ℕ) (hr : 0 < r) (hrs : r < s)
    (u v w : R) (hu : IsUnit u) (hTwo : (2 : R) ≠ 0) (hN : ¬ IsUnit (2 : R)) :
    ¬ ∃ q : K[X], q ^ 2 = (linePoly r s u v w).map (algebraMap R K) := by
  let tail : R[X] := C (-w) * X ^ (r+s) + (C (-v) * X ^ (2*r) + C (u*v))
  let lead2 : R[X] := C (-u) * X ^ (2*s)
  let top : R[X] := X ^ (2*(r+s))
  have hExpand : linePoly r s u v w = top + (lead2 + tail) := by
    dsimp [linePoly, top, lead2, tail]
    rw [show 2 * (r + s) = 2*r + 2*s by omega, pow_add]
    simp only [map_neg, map_mul]
    ring
  have htLe : tail.natDegree ≤ r+s := by
    dsimp only [tail]
    have hvle : (C (-v) * X ^ (2*r)).natDegree ≤ r+s :=
      (natDegree_C_mul_X_pow_le (-v) (2*r)).trans (by omega)
    have hcle : (C (u*v)).natDegree ≤ r+s := by rw [natDegree_C]; omega
    have htail2 : (C (-v) * X ^ (2*r) + C (u*v)).natDegree ≤ r+s :=
      (natDegree_add_le_of_le hvle hcle).trans (max_le le_rfl le_rfl)
    exact (natDegree_add_le_of_le (natDegree_C_mul_X_pow_le (-w) (r+s)) htail2).trans (max_le le_rfl le_rfl)
  have ht : tail.natDegree < 2*s := by omega
  have h2nd : lead2.natDegree = 2*s := by
    exact natDegree_C_mul_X_pow _ _ (neg_ne_zero.mpr hu.ne_zero)
  have h2tail : tail.natDegree < lead2.natDegree := by omega
  have h2deg : (lead2 + tail).natDegree = 2*s := by rw [natDegree_add_eq_left_of_natDegree_lt h2tail, h2nd]
  have h2lc : (lead2 + tail).leadingCoeff = -u := by
    rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree h2tail)]
    exact leadingCoeff_C_mul_X_pow _ _
  have htopdeg : top.natDegree = 2*(r+s) := natDegree_X_pow _
  have hTopLt : (lead2 + tail).natDegree < top.natDegree := by omega
  have hdeg : (linePoly r s u v w).natDegree = 2*(r+s) := by
    rw [hExpand, natDegree_add_eq_left_of_natDegree_lt hTopLt, htopdeg]
  have hmonic : (linePoly r s u v w).Monic := by
    rw [Monic, hExpand, leadingCoeff_add_of_degree_lt' (degree_lt_degree hTopLt)]
    exact leadingCoeff_X_pow _
  have hus : IsUnit (linePoly r s u v w - X ^ (linePoly r s u v w).natDegree).leadingCoeff := by
    rw [hdeg, hExpand, show top + (lead2 + tail) - X^(2*(r+s)) = lead2 + tail by
      change top + (lead2 + tail) - top = _
      ring, h2lc]
    exact hu.neg
  exact not_fraction_square_of_secondCoeff_isUnit hTwo hN _ hmonic hus

end Fraction

section GoldenRatio

variable {K : Type*} [Field K] [CharZero K]

/-- The algebraic integers in a characteristic-zero field do not contain `1/2`. -/
theorem two_not_unit_integralClosure : ¬ IsUnit (2 : integralClosure ℤ K) := by
  intro h
  obtain ⟨y, hy⟩ := h.exists_right_inv
  have hm : (2 : K) * (y : K) = 1 := by
    change (2 : K) * algebraMap (integralClosure ℤ K) K y = 1
    simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap (integralClosure ℤ K) K) hy
  have hy' : (y : K) = (2 : K)⁻¹ := eq_inv_of_mul_eq_one_right hm
  have hi : IsIntegral ℤ (2 : K)⁻¹ := hy' ▸ y.property
  let f : ℚ →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ ℚ K
  have hiQ : IsIntegral ℤ (2 : ℚ)⁻¹ := by
    apply (isIntegral_algHom_iff f f.injective).mp
    simpa only [map_inv₀, map_ofNat] using hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hiQ
  have hzQ : (z : ℚ) = (2 : ℚ)⁻¹ := hz
  have hmul := congrArg (fun v : ℚ => v * 2) hzQ
  norm_num at hmul
  have hZ : z * 2 = 1 := by exact_mod_cast hmul
  omega

omit [CharZero K] in
/-- The golden ratio is an algebraic integer. -/
theorem golden_isIntegral (x : K) (hx : x^2 = x + 1) : IsIntegral ℤ x := by
  refine ⟨X^2 - (X + 1), monic_X_pow_sub ?_, ?_⟩
  · have hd : (X + 1 : ℤ[X]).degree = 1 := by simpa only [map_one] using degree_X_add_C (1 : ℤ)
    rw [hd]; decide
  · simp [hx]

/-- The unequal positive-slope polynomial of the Fibonacci argument is not a
    square, even over the real field. The only field property used is characteristic zero. -/
theorem golden_unequalSlope_not_square (x : K) (hx : x^2 = x + 1)
    (i j r s B : ℕ) (hr : 0 < r) (hrs : r < s) :
    ¬ ∃ q : K[X], q ^ 2 =
      (X^(4*r) - C ((-1:K)^i/(x^i)^2)) * (X^(4*s) - C ((-1:K)^j/(x^j)^2))
        - C (5*(B:K)/(x^i*x^j)) * X^(2*(r+s)) := by
  have hxi : IsIntegral ℤ x := golden_isIntegral x hx
  have hInv : x * (x - 1) = 1 := by
    calc
      x*(x-1) = x^2-x := by ring
      _ = 1 := by rw [hx]; ring
  let a : integralClosure ℤ K := ⟨x, hxi⟩
  let b : integralClosure ℤ K := ⟨x-1, hxi.sub isIntegral_one⟩
  have hbUnit : IsUnit b := by
    apply IsUnit.of_mul_eq_one_right a
    apply Subtype.ext
    exact hInv
  let u : integralClosure ℤ K := (-1)^i * (b^i)^2
  let v : integralClosure ℤ K := (-1)^j * (b^j)^2
  let w : integralClosure ℤ K := 5 * B * (b^i*b^j)
  have huUnit : IsUnit u := (isUnit_one.neg.pow i).mul ((hbUnit.pow i).pow 2)
  have hb : (b : K) = x⁻¹ := eq_inv_of_mul_eq_one_right hInv
  have huMap : algebraMap (integralClosure ℤ K) K u = (-1:K)^i/(x^i)^2 := by
    change (u : K) = _
    simp [u, hb, div_eq_mul_inv, inv_pow]
  have hvMap : algebraMap (integralClosure ℤ K) K v = (-1:K)^j/(x^j)^2 := by
    change (v : K) = _
    simp [v, hb, div_eq_mul_inv, inv_pow]
  have hwMap : algebraMap (integralClosure ℤ K) K w = 5*(B:K)/(x^i*x^j) := by
    dsimp only [w]
    rw [map_mul, map_mul, map_mul, map_ofNat, map_natCast, map_pow, map_pow]
    change 5 * (B:K)*((b:K)^i*(b:K)^j) = _
    rw [hb, div_eq_mul_inv, mul_inv_rev, inv_pow, inv_pow]
    rw [mul_comm (x^j)⁻¹ (x^i)⁻¹]
  have hn := unequalSlope_not_square (R := integralClosure ℤ K) (K := K) (2*r) (2*s)
    (by omega) (by omega) u v w huUnit (by norm_num) two_not_unit_integralClosure
  simpa only [linePoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, huMap, hvMap, hwMap,
    show 2*(2*r) = 4*r by omega, show 2*(2*s) = 4*s by omega,
    show 2*r+2*s = 2*(r+s) by omega] using hn

end GoldenRatio

end A245046

/-! ## 10. Main -/

namespace A245046
open Polynomial

theorem finite_rays (x : ℝ) (hx : 1 < x) (hxq : x^2=x+1)
    (hc : CurveEstimate x) (B : ℕ) (hB : 0 < B) (i j r s : ℕ)
    (hi : 0 < i) (hij : i < j) (hrs : r ≤ s) (hs : 0 < s) :
    (Ray B i j r s).Finite := by
  have hx0 : 0 < x := by linarith
  have hx2 : 0 < 2*x - 1 := by linarith
  have hfi : 0 < (Nat.fib i : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hi
  by_contra hinf
  by_cases hr : r = 0
  · subst r
    apply fixed_factor_not_square x hx hxq i j s B hi hs hB
    refine ray_square x hx hc B i j 0 s _ ?_ ((2*x-1)/((Nat.fib i:ℝ)*x^j))
      (by positivity) (2*s) ?_ hinf
    · simp [zero_pow (show 4*s ≠ 0 by omega), zero_pow (show 2*s ≠ 0 by omega),
        hx0.ne']
    · intro t k h
      have he := h.2.2.2
      simp only [mul_zero, zero_mul, add_zero] at he
      simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      exact verticalRayIdentity x hxq B i j s t k hi he
  have hsq : ∃ q : ℝ[X], q^2 =
      (X^(4*r)-C ((-1:ℝ)^i/(x^i)^2))*(X^(4*s)-C ((-1:ℝ)^j/(x^j)^2)) -
        C (5*(B:ℝ)/(x^i*x^j))*X^(2*(r+s)) := by
    refine ray_square x hx hc B i j r s _ ?_ (5/(x^i*x^j)) (by positivity) (2*(r+s)) ?_ hinf
    · simp [zero_pow (show 4*r ≠ 0 by omega), zero_pow (show 4*s ≠ 0 by omega),
        zero_pow (show 2*(r+s) ≠ 0 by omega), hx0.ne']
    · intro t k h
      simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      exact rayIdentity x hxq B i j r s t k h.2.2.2
  rcases hrs.eq_or_lt with h | h
  · subst r
    obtain ⟨d,hd⟩ := equal_direction_even_gap x hx i j s B hs hij hsq
    apply hinf
    refine (equalGap B d hB).subset ?_
    rintro k ⟨t,hk⟩
    refine ⟨hk.2.2.1,i+2*s*t,?_⟩
    rw [show i+2*s*t+2*d = j+2*s*t by omega]
    exact hk.2.2.2
  · exact golden_unequalSlope_not_square x hxq i j r s B (Nat.pos_of_ne_zero hr) h hsq

/-- Definition reproduced from the Left to Solve statement, credited to
Sudharsan Rajendiran (statements/oeis-a245046.lean). -/
def solutions (n : ℕ) : Set ℕ :=
  {k | (¬ ∃ m, Nat.fib m = k) ∧
    ∃ i j : ℕ, Nat.fib i ≠ Nat.fib j ∧ k ^ 2 + Nat.fib n ^ 2 = Nat.fib i * Nat.fib j}

theorem fixed_index_reduction (x : ℝ) (hx : 1 < x) (hxq : x^2=x+1)
    (hc : CurveEstimate x) (n : ℕ) (hn : 1 ≤ n)
    (he : SurfaceEstimate x (Nat.fib n ^ 2)) : (solutions n).Finite := by
  let B := Nat.fib n ^ 2
  have hB : 0 < B := pow_pos (Nat.fib_pos.mpr hn) _
  obtain ⟨S,hS,f,hf,N,hN⟩ := surface_of_estimate x hxq hx B hB he
  obtain ⟨L,hL⟩ := exponential_zeros_finite_lines S hS f hf x hx
  let F (l : ℤ × ℤ × ℤ) := {k : ℕ | (l.1 ≠ 0 ∨ l.2.1 ≠ 0) ∧
    ∃ i j, Hit B k i j ∧ l.1*(i:ℤ)+l.2.1*(j:ℤ) = l.2.2}
  have hF (l : ℤ × ℤ × ℤ) : (F l).Finite := by
    by_cases h : l.1 ≠ 0 ∨ l.2.1 ≠ 0
    · exact (finite_line B (finite_rays x hx hxq hc B hB) l.1 l.2.1 l.2.2 h).subset
        (fun _ hk => hk.2)
    · exact Set.finite_empty.subset (fun _ hk => (h hk.1).elim)
  refine ((Set.finite_Iic N).union (L.finite_toSet.biUnion (t := F) (fun l _ => hF l))).subset ?_
  rintro k ⟨hnot,i,j,hne,hk⟩
  by_cases h : k ≤ N
  · exact Or.inl h
  have hit : ∃ u v, Hit B k u v := by
    have hi : 0 < i := by
      by_contra! hz
      rw [show i = 0 by omega, Nat.fib_zero, zero_mul] at hk
      change k^2 + B = 0 at hk
      omega
    have hj : 0 < j := by
      by_contra! hz
      rw [show j = 0 by omega, Nat.fib_zero, mul_zero] at hk
      change k^2 + B = 0 at hk
      omega
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => hne (congrArg Nat.fib e)) with hij | hij
    · exact ⟨i,j,hi,hij,hnot,hk⟩
    · exact ⟨j,i,hj,hij,hnot,hk.trans (Nat.mul_comm _ _)⟩
  obtain ⟨u,v,huv⟩ := hit
  obtain ⟨l,hl,hne',heq⟩ := hL u v (hN k u v huv (Nat.lt_of_not_ge h))
  exact Or.inr (Set.mem_biUnion (show l ∈ (L : Set _) from hl)
    (show k ∈ F l from ⟨hne',u,v,huv,heq⟩))

/-- This is a conditional reduction. Both arithmetic inputs are explicit. -/
theorem conditional_main
    (hc : CurveEstimate ((1 + Real.sqrt 5)/2))
    (he : ∀ n : ℕ, 1 ≤ n → SurfaceEstimate ((1 + Real.sqrt 5)/2) (Nat.fib n ^ 2)) :
    ∀ n : ℕ, 1 ≤ n → (solutions n).Finite := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hx : 1 < (1 + Real.sqrt 5)/2 := by nlinarith [Real.sqrt_nonneg 5]
  have hq : ((1 + Real.sqrt 5)/2)^2 = (1 + Real.sqrt 5)/2+1 := by nlinarith
  exact fun n hn => fixed_index_reduction _ hx hq hc n hn (he n hn)

end A245046
