/-
MO 401719. Proof and generalization for the Lagarias ratio.
Credit: @xiaopengu114-lang (with OpenAI Codex, GPT-6).
The definition of L and the target are adapted from the Left to Solve
statement by @deepqntm. The statement's proof placeholder is omitted.
Source: https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/statements/mo-401719.lean
Apache-2.0. See LICENSE.txt and the accompanying proof notes.
-/
import ExpInput
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_401719

/-- `L(n) = (σ(n) - H_n) / (exp(H_n) log(H_n))`, with `σ` the sum of divisors and `H_n` the `n`-th
harmonic number. -/
noncomputable def L (n : ℕ) : ℝ :=
  (((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) - (harmonic n : ℝ)) /
    (Real.exp (harmonic n : ℝ) * Real.log (harmonic n : ℝ))

end OMA.S_mo_401719

noncomputable section
namespace MO401719
open OMA.S_mo_401719
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Exponential
open ArithmeticFunction

/-- Signatures retained for the kernel to compare with the external definitions. -/
theorem logField_spec :
    logField = IntermediateField.adjoin qbar {z : ℂ | Complex.exp z ∈ qbar} := rfl

theorem expOverLog_spec :
    ExpOverLog = (∀ β : qbar, β ≠ 0 → Transcendental logField (Complex.exp β)) := rfl

theorem harmonic_strict : StrictMono harmonic := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [harmonic_succ]
  have hp : (0 : ℚ) < ((↑(n + 1) : ℚ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  simpa only [Rat.add_zero] using (Rat.add_lt_add_left (c := harmonic n)).mpr hp

theorem harmonic_above_one {n : ℕ} (hn : 2 ≤ n) : 1 < (harmonic n : ℝ) := by
  have h : harmonic 1 < harmonic n := harmonic_strict (show 1 < n from hn)
  have h1 : harmonic 1 = 1 := by rw [harmonic_succ, harmonic_zero]; simp
  rw [h1] at h
  exact_mod_cast h

theorem harmonic_bound (n : ℕ) : harmonic n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, Nat.cast_succ]
    have hp : ((↑(n+1) : ℚ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.succ_pos n))
    rw [Nat.cast_succ] at hp
    exact le_trans (Rat.add_le_add_right.mpr ih) (Rat.add_le_add_left.mpr hp)

theorem sigma_above {n : ℕ} (hn : 2 ≤ n) : (harmonic n : ℝ) < (sigma 1 n : ℝ) := by
  have h : 1 < n := hn
  have hn0 : n ≠ 0 := (lt_trans Nat.one_pos h).ne'
  have inc : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro a ha
    rcases Finset.mem_insert.mp ha with e | e
    · rw [e]; exact Nat.one_mem_divisors.mpr hn0
    · rw [Finset.mem_singleton.mp e]; exact Nat.mem_divisors_self n hn0
  have hσ : n < sigma 1 n := by
    rw [sigma_one_apply]
    have hsum := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) inc
    rw [Finset.sum_pair h.ne] at hsum
    rw [Nat.add_comm 1 n] at hsum
    exact lt_of_lt_of_le (Nat.lt_succ_self n) hsum
  have hq : harmonic n < (sigma 1 n : ℚ) := lt_of_le_of_lt (harmonic_bound n) (Nat.cast_lt.mpr hσ)
  exact_mod_cast hq

/-! ## A general independence lemma -/

open Polynomial
theorem powers_independent {F E : Type} [Field F] [Field E] [Algebra F E]
    {x : E} (hx : Transcendental F x) :
    LinearIndependent F (fun k : ℕ => x ^ k) := by
  have hinj := (transcendental_iff_injective.mp hx)
  have hker : LinearMap.ker (aeval (R := F) x).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  have h := (basisMonomials F).linearIndependent.map' (aeval x).toLinearMap hker
  simpa only [Function.comp_def, coe_basisMonomials, AlgHom.toLinearMap_apply,
    aeval_monomial, map_one, one_mul] using h

theorem common_numer {y : ℚ} (hy : 0 ≤ y) {D : ℕ} (hD : y.den ∣ D) :
    ∃ m : ℕ, y * (D : ℚ) = (m : ℚ) := by
  obtain ⟨k,hk⟩ := hD
  refine ⟨y.num.toNat * k, ?_⟩
  have hnum : 0 ≤ y.num := Rat.num_nonneg.mpr hy
  rw [hk, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, mul_comm y,
    Rat.den_mul_eq_num, ← Int.cast_natCast y.num.toNat, Int.toNat_of_nonneg hnum]

/-- Rational, nonnegative and pairwise distinct exponents suffice. -/
theorem rational_exp_independent (h : ExpOverLog) {ι : Type}
    (r : ι → ℚ) (hr : ∀ i, 0 ≤ r i) (hi : Function.Injective r) :
    LinearIndependent logField (fun i => Complex.exp (-(r i : ℂ))) := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let D := ∏ i ∈ s, (r i).den
  have hd : 0 < D := Finset.prod_pos fun i _ => (r i).den_pos
  have hdq : (D : ℚ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hdc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have existsM : ∀ i : s, ∃ m : ℕ, r i.val * D = (m : ℚ) := by
    intro i
    exact common_numer (hr i.val) (Finset.dvd_prod_of_mem (fun j => (r j).den) i.property)
  obtain ⟨m, hm⟩ := Classical.axiomOfChoice existsM
  have inj : Function.Injective m := by
    intro i j eq
    apply Subtype.ext
    apply hi
    exact mul_right_cancel₀ hdq ((hm i).trans ((congrArg (Nat.cast : ℕ → ℚ) eq).trans (hm j).symm))
  let β : qbar := ⟨-(1 / (D : ℂ)), qbar.neg_mem (qbar.div_mem qbar.one_mem (qbar.natCast_mem D))⟩
  have hb : β ≠ 0 := fun e =>
    neg_ne_zero.mpr (div_ne_zero one_ne_zero hdc) (congrArg Subtype.val e)
  have li := (powers_independent (h β hb)).comp m inj
  have eq : (fun k : ℕ => Complex.exp (β : ℂ) ^ k) ∘ m =
      (fun i => Complex.exp (-(r i : ℂ))) ∘ (Subtype.val : s → ι) := by
    funext i
    dsimp only [Function.comp_apply, β]
    rw [← Complex.exp_nat_mul, mul_neg, ← div_eq_mul_one_div]
    have hmi : (m i : ℂ) / D = (r i.val : ℂ) :=
      (div_eq_iff hdc).mpr (by exact_mod_cast (hm i).symm)
    rw [hmi]
  exact eq ▸ li

/-! ## Application to the Lagarias ratio -/

def coeff (n : ℕ) : ℂ :=
  ((sigma 1 n : ℂ) - (harmonic n : ℂ)) / (Real.log (harmonic n : ℝ) : ℂ)

theorem coeff_mem (n : ℕ) (hn : 2 ≤ n) : coeff n ∈ logField := by
  have hlog : (Real.log (harmonic n : ℝ) : ℂ) ∈ logField := by
    apply IntermediateField.subset_adjoin qbar {z | Complex.exp z ∈ qbar}
    change Complex.exp (Real.log (harmonic n : ℝ) : ℂ) ∈ qbar
    have hp := lt_trans zero_lt_one (harmonic_above_one hn)
    rw [← Complex.ofReal_exp, Real.exp_log hp, Complex.ofReal_ratCast]
    exact SubfieldClass.ratCast_mem qbar (harmonic n)
  exact logField.div_mem (logField.sub_mem (logField.natCast_mem _)
    (SubfieldClass.ratCast_mem logField _)) hlog

theorem coeff_ne (n : ℕ) (hn : 2 ≤ n) : coeff n ≠ 0 := by
  have hnum : (sigma 1 n : ℂ) ≠ (harmonic n : ℂ) := by
    simpa only [Complex.ofReal_natCast, Complex.ofReal_ratCast] using
      Complex.ofReal_injective.ne (sigma_above hn).ne'
  exact div_ne_zero (sub_ne_zero.mpr hnum)
    (Complex.ofReal_ne_zero.mpr (Real.log_pos (harmonic_above_one hn)).ne')

theorem factor (n : ℕ) :
    (L n : ℂ) = coeff n * Complex.exp (-(harmonic n : ℂ)) := by
  rw [L, coeff, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_ratCast, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_ratCast, Complex.exp_neg, ← div_eq_mul_inv, div_div, mul_comm (Real.log _ : ℂ)]

/-- Linear independence over the field of all logarithms of algebraic numbers. -/
theorem independent_of_expOverLog (h : ExpOverLog) :
    LinearIndependent logField (fun n : {n : ℕ // 2 ≤ n} => (L n.val : ℂ)) := by
  let I := {n : ℕ // 2 ≤ n}
  let r : I → ℚ := fun n => harmonic n.val
  have hi : Function.Injective r := harmonic_strict.injective.comp Subtype.val_injective
  have hp (n : I) : 0 ≤ r n := by
    have h1 : (0 : ℝ) < (harmonic n.val : ℝ) := lt_trans zero_lt_one (harmonic_above_one n.property)
    exact_mod_cast h1.le
  let c (n : I) : logField := ⟨coeff n.val, coeff_mem n.val n.property⟩
  have hc (n : I) : c n ≠ 0 := fun e => coeff_ne n.val n.property (congrArg Subtype.val e)
  let u (n : I) := Units.mk0 (c n) (hc n)
  have li := (rational_exp_independent h r hp hi).units_smul u
  have hfun : (u • (fun n : I => Complex.exp (-(r n : ℂ)))) =
      (fun n : I => (L n.val : ℂ)) := by
    funext n
    rw [factor]
    rfl
  exact hfun ▸ li

/-- In particular the same family is independent over all algebraic numbers. -/
theorem independent_qbar_of_expOverLog (h : ExpOverLog) :
    LinearIndependent qbar (fun n : {n : ℕ // 2 ≤ n} => (L n.val : ℂ)) :=
  (independent_of_expOverLog h).restrict_scalars' qbar

/-- The exact Left to Solve target. -/
theorem injective_of_expOverLog (h : ExpOverLog) :
    ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → L m = L n → m = n := by
  intro m n hm hn heq
  have hij := (independent_of_expOverLog h).injective
  have hsub : (⟨m, hm⟩ : {n : ℕ // 2 ≤ n}) = ⟨n, hn⟩ :=
    hij (congrArg Complex.ofReal heq)
  exact congrArg Subtype.val hsub

/-- Step R2.H2 follows without comparing the two divisor sums. -/
theorem step_of_expOverLog (h : ExpOverLog) :
    ∀ m n : ℕ, 2 ≤ m → m < n →
    ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 n → L m ≠ L n := by
  intro m n hm hmn _ he
  exact hmn.ne (injective_of_expOverLog h m n hm (hm.trans hmn.le) he)

/-- Even a quotient of two distinct values is transcendental over logField. -/
theorem quotient_of_expOverLog (h : ExpOverLog) :
    ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → m ≠ n →
      Transcendental logField ((L m : ℂ) / (L n : ℂ)) := by
  intro m n hm hn hmn
  have hd : harmonic n ≠ harmonic m := harmonic_strict.injective.ne hmn.symm
  let β : qbar := ⟨(harmonic n : ℂ) - (harmonic m : ℂ),
    qbar.sub_mem (SubfieldClass.ratCast_mem _ _) (SubfieldClass.ratCast_mem _ _)⟩
  have hb : β ≠ 0 := fun he =>
    sub_ne_zero.mpr (Rat.cast_injective.ne hd) (congrArg Subtype.val he)
  have ht := h β hb
  let a : logField := ⟨coeff m / coeff n, logField.div_mem (coeff_mem m hm) (coeff_mem n hn)⟩
  have ha : (a : ℂ) ≠ 0 := div_ne_zero (coeff_ne m hm) (coeff_ne n hn)
  have eq : (L m : ℂ) / (L n : ℂ) = (a : ℂ) * Complex.exp (β : ℂ) := by
    change (L m : ℂ) / (L n : ℂ) = coeff m / coeff n *
      Complex.exp ((harmonic n : ℂ) - (harmonic m : ℂ))
    rw [factor, factor, mul_div_mul_comm, ← Complex.exp_sub, neg_sub_neg]
  rw [eq]
  intro hbad
  have ha' : IsAlgebraic logField (a : ℂ) := isAlgebraic_algebraMap a
  have hprod := ha'.inv.mul hbad
  rw [inv_mul_cancel_left₀ ha] at hprod
  exact ht hprod

end MO401719
end

#print axioms MO401719.injective_of_expOverLog
#print axioms MO401719.independent_of_expOverLog
#print axioms MO401719.independent_qbar_of_expOverLog
#print axioms MO401719.quotient_of_expOverLog
#print axioms MO401719.step_of_expOverLog
