import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two analytic steps in the proposed reduction of MO 311485

The statements H1, H2 and the arithmetic target come from the proposal
by @para1lel in lefttosolve2/open-math-agents#256383. This file is
self-contained over Mathlib. The proofs are by xiaopengu114-lang with
OpenAI Codex. The partial fractions use our MO 311485 v1 argument.
-/

noncomputable section
namespace MO311485.ReductionR1
open Polynomial Complex Filter

/-- H1 includes positive integral z. There is at most one exceptional term. -/
theorem summable_regularized :
  ∀ z c : ℂ, Summable fun n : ℕ =>
    (c * (1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1))).re := by
  intro z c
  have havoid : ∀ᶠ n : ℕ in atTop, (n : ℂ) + 1 ≠ z := by
    by_cases hz : ∃ k : ℕ, (k : ℂ) + 1 = z
    · obtain ⟨k,rfl⟩ := hz
      filter_upwards [eventually_gt_atTop k] with n hn
      exact fun h => hn.ne' (Nat.cast_injective (add_right_cancel h))
    exact Eventually.of_forall (fun n h => hz ⟨n,h⟩)
  have hx := (EisensteinSeries.summable_linear_sub_mul_linear_add z 1 0).comp_injective
    (show Function.Injective (fun n : ℕ => (n : ℤ)) from Nat.cast_injective)
  have hy := (summable_nat_add_iff 1).mpr hx
  have hs : Summable fun n : ℕ => 1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1) := by
    refine (summable_congr_atTop ?_).mp (hy.mul_left (-z))
    filter_upwards [havoid] with n hz
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hzn := sub_ne_zero.mpr hz
    simp only [Function.comp_apply, Int.cast_one, Int.cast_zero, Int.cast_add,
      Int.cast_natCast, Nat.cast_add, Nat.cast_one, one_mul, zero_mul, zero_add]
    rw [show z - ((n : ℂ) + 1) = -((n : ℂ) + 1 - z) by ring]
    field_simp
    ring
  exact (Complex.hasSum_re (hs.mul_left c).hasSum).summable

variable {f : ℤ[X]}

def pc (f : ℤ[X]) : ℂ[X] := f.map (Int.castRingHom ℂ)
def nodes (f : ℤ[X]) : Finset ℂ := (pc f).roots.toFinset
def weight (f : ℤ[X]) (z : ℂ) : ℂ :=
  (pc f).leadingCoeff⁻¹ * Lagrange.nodalWeight (nodes f) id z
def term (f : ℤ[X]) (m : ℤ) : ℂ := ((f.eval m : ℤ) : ℂ)⁻¹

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
  rw [Polynomial.map_map, show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ by ext; simp] at h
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

theorem factored (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    pc f = C (pc f).leadingCoeff * Lagrange.nodal (nodes f) id := by
  conv_lhs => rw [(IsAlgClosed.splits (pc f)).eq_prod_roots]
  unfold Lagrange.nodal nodes
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots (sep_pc hf hd))]
  rfl

theorem derivative_weight (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {z : ℂ} (hz : z ∈ nodes f) : weight f z = ((pc f).derivative.eval z)⁻¹ := by
  rw [weight,Lagrange.nodalWeight_eq_eval_derivative_nodal hz]
  conv_rhs => rw [factored hf hd,derivative_C_mul,eval_mul,eval_C,mul_inv]
  rfl

theorem pf (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (m : ℤ) :
    term f m = ∑ z ∈ nodes f, weight f z * ((m : ℂ) - z)⁻¹ := by
  have hn : (nodes f).Nonempty := Finset.card_pos.mp (by have := size hf hd; omega)
  have hx : ∀ z ∈ nodes f, (m : ℂ) ≠ id z :=
    fun z hz hm => avoids hf hd hz ⟨m,hm⟩
  have he := Lagrange.eval_interpolate_not_at_node (1 : ℂ → ℂ) hx
  rw [Lagrange.interpolate_one Function.injective_id.injOn hn, eval_one] at he
  simp only [Pi.one_apply, mul_one, id_eq] at he
  have heq := factored hf hd
  unfold term
  rw [← pc_eval]
  conv => lhs; rw [heq, eval_mul, eval_C, mul_inv]
  simp only [weight, mul_assoc, ← Finset.mul_sum]
  rw [inv_eq_of_mul_eq_one_right he.symm]

/-- H2 with the derivative weights as stated in the proposed reduction. -/
theorem partial_fractions :
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    let p := f.map (Int.castRingHom ℂ)
    ∀ n : ℕ, 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ) =
      ∑ z ∈ p.roots.toFinset,
        ((p.derivative.eval z)⁻¹ * (1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1))).re := by
  intro f hf hd p n
  have h : term f (n+1) = ∑ z ∈ nodes f,
      ((pc f).derivative.eval z)⁻¹ * (1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1)) := by
    calc
      _ = ∑ z ∈ nodes f,
          weight f z * (1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1)) := by
        rw [pf hf hd]
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, one_div, mul_sub,
          Finset.sum_sub_distrib, ← Finset.sum_mul, weight_zero hf hd, zero_mul, sub_zero]
      _ = _ := Finset.sum_congr rfl (fun z hz => by rw [derivative_weight hf hd hz])
  have hre := congrArg Complex.re h
  rw [Complex.re_sum,term,← ofReal_intCast,← ofReal_inv,ofReal_re,← one_div] at hre
  exact hre

/-- The real-part weighted series in the proposed H3. -/
def digammaSum (f : ℤ[X]) : ℝ :=
  let p := f.map (Int.castRingHom ℂ)
  ∑ z ∈ p.roots.toFinset, ∑' n : ℕ,
    ((p.derivative.eval z)⁻¹ * (1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1))).re

theorem digamma_eq (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    digammaSum f = ∑' n : ℕ, 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ) := by
  simp_rw [partial_fractions f hf hd]
  rw [Summable.tsum_finsetSum (fun z _ => summable_regularized z _)]
  rfl

/-- After H1 and H2 the proposed H3 is equivalent to the entire question. -/
theorem arithmetic_iff :
    (∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree → Irrational (digammaSum f)) ↔
    (∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
      Irrational (∑' n : ℕ, 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ))) := by
  constructor
  · intro p f hf hd
    rw [← digamma_eq hf hd]
    exact p f hf hd
  · intro p f hf hd
    rw [digamma_eq hf hd]
    exact p f hf hd

end MO311485.ReductionR1
