import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FunProp

/-!
Source: MO 236296, https://mathoverflow.net/questions/236296/
Exact walkLaw definition and Target proposition adapted from
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-236296.lean
(blob 043c7a14f24cbac38e972617d39578a1bea53845; credit @i-kacba).
The upstream placeholder theorem is replaced by a definition of its type.

The auxiliary branch, mass, squareIntegrable and balance lemmas below
are reproduced from the Apache-2.0 licensed reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-236296.R1.lean
(blob f5ce4258508f1a2b093123cd2e991b927dccadb8; credit @Oceanswave).
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
New lemmas are marked separately.
-/
namespace OMA.S_mo_236296

open MeasureTheory ProbabilityTheory

/-- The law of the source's X_(n+1), starting at a point mass at zero. -/
noncomputable def walkLaw (μA μB : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 =>
      let μ := walkLaw μA μB n
      Measure.map (fun p : ℝ × ℝ => p.1 + p.2) ((μ.restrict (Set.Ici 0)).prod μA) +
      Measure.map (fun p : ℝ × ℝ => p.1 + p.2) ((μ.restrict (Set.Iio 0)).prod μB)

def Target : Prop :=
    ∀ (μA μB : ProbabilityMeasure ℝ) (α σ : ℝ), 0 < α → 0 ≤ σ →
      MemLp (fun x : ℝ => x) 2 (μA : Measure ℝ) →
      MemLp (fun x : ℝ => x) 2 (μB : Measure ℝ) →
      (∫ x, x ∂(μA : Measure ℝ)) = -α →
      (∫ x, x ∂(μB : Measure ℝ)) = α →
      variance (fun x : ℝ => x) (μA : Measure ℝ) = σ ^ 2 →
      variance (fun x : ℝ => x) (μB : Measure ℝ) = σ ^ 2 →
      ∀ n : ℕ, (∫ x, |x| ∂walkLaw μA μB n) ≤ (α ^ 2 + σ ^ 2) / α

end OMA.S_mo_236296

namespace MO236296
open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_236296
open scoped ENNReal

/-- Each transition adds the increment to an independent draw from a restricted law. -/
lemma branch (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hx : MemLp (fun x : ℝ => x) 2 μ) (hy : MemLp (fun y : ℝ => y) 2 ν) :
    let T := Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν)
    Integrable (fun x : ℝ => x ^ 2) T ∧
      (∫ z, z^2 ∂T) = (∫ x, x^2 ∂μ) + 2*(∫ x, x ∂μ)*(∫ y, y ∂ν) +
        μ.real univ * (∫ y, y^2 ∂ν) := by
  dsimp only
  have hx2 := (memLp_two_iff_integrable_sq hx.1).mp hx
  have hy2 := (memLp_two_iff_integrable_sq hy.1).mp hy
  have hi := (hx.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).mul_prod
    (hy.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have ha := hx2.comp_fst ν
  have hb := hy2.comp_snd μ
  have he : (fun q : ℝ × ℝ => (q.1+q.2)^2) =
      fun q => (q.1^2 + 2 * (q.1*q.2)) + q.2^2 := by funext q; ring
  have hi2 := hi.const_mul 2
  have hp : Integrable (fun q : ℝ × ℝ => (q.1+q.2)^2) (μ.prod ν) := by
    rw [he]
    exact (ha.add hi2).add hb
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).mpr hp, ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop)]
  change (∫ q : ℝ × ℝ, (q.1 + q.2)^2 ∂μ.prod ν) = _
  have hadd := integral_add (ha.add hi2) hb
  simp only [Pi.add_apply] at hadd
  rw [he,hadd,integral_add ha hi2,integral_const_mul,
    integral_prod_mul (μ := μ) (ν := ν) (fun x : ℝ => x) (fun y : ℝ => y),
    integral_fun_fst (fun x : ℝ => x^2),integral_fun_snd (fun y : ℝ => y^2)]
  simp [smul_eq_mul]
  ring

lemma mass (A B : ProbabilityMeasure ℝ) (n : ℕ) :
    IsProbabilityMeasure (walkLaw A B n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac (0 : ℝ)); infer_instance
  | succ n ih =>
    let := ih
    constructor
    simp only [walkLaw,Measure.add_apply,
      Measure.map_apply (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1+p.2)) MeasurableSet.univ,
      preimage_univ]
    rw [← univ_prod_univ,Measure.prod_prod,Measure.prod_prod]
    simp only [measure_univ,mul_one,Measure.restrict_apply_univ]
    rw [← compl_Ici,measure_add_measure_compl measurableSet_Ici,measure_univ]

lemma squareIntegrable (A B : ProbabilityMeasure ℝ)
    (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ)) (n : ℕ) :
    MemLp (fun x : ℝ => x) 2 (walkLaw A B n) := by
  induction n with
  | zero =>
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    exact integrable_dirac (by simp)
  | succ n ih =>
    let := mass A B n
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    rw [walkLaw,integrable_add_measure]
    exact ⟨(branch _ _ (ih.mono_measure Measure.restrict_le_self) hA).1,
      (branch _ _ (ih.mono_measure Measure.restrict_le_self) hB).1⟩


/-- Second moment lost to the drift is exactly twice the mean absolute displacement times α. -/
lemma balance (A B : ProbabilityMeasure ℝ) (α σ : ℝ)
    (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ))
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A = σ^2) (vb : variance (fun x : ℝ => x) B = σ^2)
    (n : ℕ) :
    (∫ x, x^2 ∂walkLaw A B (n+1)) =
      (∫ x, x^2 ∂walkLaw A B n) + (α^2+σ^2) - 2*α*(∫ x, |x| ∂walkLaw A B n) := by
  let μ := walkLaw A B n
  let := mass A B n
  have hx := squareIntegrable A B hA hB n
  have hi : Integrable (fun x : ℝ => x) μ := hx.integrable (by norm_num)
  have hsq : Integrable (fun x : ℝ => x^2) μ := (memLp_two_iff_integrable_sq hx.1).mp hx
  have ha := branch (μ.restrict (Ici 0)) A (hx.mono_measure Measure.restrict_le_self) hA
  have hb := branch (μ.restrict (Iio 0)) B (hx.mono_measure Measure.restrict_le_self) hB
  have eA : (∫ x, x^2 ∂(A : Measure ℝ)) = α^2 + σ^2 := by
    rw [variance_eq_sub hA] at va
    change (∫ x, x^2 ∂(A : Measure ℝ)) - (∫ x, x ∂(A : Measure ℝ))^2 = _ at va
    rw [a] at va
    linarith
  have eB : (∫ x, x^2 ∂(B : Measure ℝ)) = α^2 + σ^2 := by
    rw [variance_eq_sub hB] at vb
    change (∫ x, x^2 ∂(B : Measure ℝ)) - (∫ x, x ∂(B : Measure ℝ))^2 = _ at vb
    rw [b] at vb
    linarith
  have htotal := integral_add_compl measurableSet_Ici hsq (s := Ici 0)
  rw [compl_Ici] at htotal
  have hweight := measureReal_add_measureReal_compl (μ := μ) (s := Ici 0) measurableSet_Ici
  rw [compl_Ici,probReal_univ] at hweight
  have hpos : (∫ x in Ici 0, |x| ∂μ) = ∫ x in Ici 0, x ∂μ :=
    setIntegral_congr_fun measurableSet_Ici (fun x hx => abs_of_nonneg hx)
  have hneg : (∫ x in Iio 0, |x| ∂μ) = -(∫ x in Iio 0, x ∂μ) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Iio (fun x hx => abs_of_neg hx)
  have habs := integral_add_compl (s := Ici 0) measurableSet_Ici hi.abs
  rw [compl_Ici,hpos,hneg] at habs
  rw [walkLaw,integral_add_measure ha.1 hb.1,ha.2,hb.2,a,b,eA,eB]
  simp only [measureReal_restrict_apply_univ]
  change (∫ x in Ici 0, x^2 ∂μ) + 2 * (∫ x in Ici 0, x ∂μ) * -α + μ.real (Ici 0) * _ +
      ((∫ x in Iio 0, x^2 ∂μ) + 2 * (∫ x in Iio 0, x ∂μ) * α + μ.real (Iio 0) * _) = _
  change _ = (∫ x, x^2 ∂μ) + (α^2+σ^2) - 2*α*(∫ x, |x| ∂μ)
  rw [← htotal,← habs,show μ.real (Iio 0) = 1-μ.real (Ici 0) by linarith]
  ring



-- New formalization starts here.
/-- Integrability and first moment of a branch. -/
lemma branchMean (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hx : Integrable (fun x : ℝ => x) μ) (hy : Integrable (fun y : ℝ => y) ν) :
    let T := Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν)
    Integrable (fun x : ℝ => x) T ∧
      (∫ z, z ∂T) = (∫ x, x ∂μ) + μ.real univ * (∫ y, y ∂ν) := by
  dsimp only
  have ha := hx.comp_fst ν
  have hb := hy.comp_snd μ
  have hab := ha.add hb
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).mpr hab, ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop)]
  change (∫ q : ℝ × ℝ, q.1 + q.2 ∂μ.prod ν) = _
  rw [integral_add ha hb, integral_fun_fst (fun x : ℝ => x), integral_fun_snd (fun y : ℝ => y)]
  simp [smul_eq_mul]

/-- The nonnegative-side occupation probability is p_n.
This is the paper's signed mean identity, on the original measure recursion. -/
theorem signed_mean_balance (A B : ProbabilityMeasure ℝ) (α : ℝ)
    (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ))
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α)
    (b : (∫ x, x ∂(B : Measure ℝ)) = α) (n : ℕ) :
    α*(2*(walkLaw A B n).real (Ici 0)-1) =
      (∫ x, x ∂walkLaw A B n) - (∫ x, x ∂walkLaw A B (n+1)) := by
  let μ := walkLaw A B n
  let := mass A B n
  have hx := (squareIntegrable A B hA hB n).integrable (by norm_num)
  have ha := branchMean (μ.restrict (Ici 0)) A
    (hx.mono_measure Measure.restrict_le_self) (hA.integrable (by norm_num))
  have hb := branchMean (μ.restrict (Iio 0)) B
    (hx.mono_measure Measure.restrict_le_self) (hB.integrable (by norm_num))
  have htotal := integral_add_compl measurableSet_Ici hx (s := Ici 0)
  rw [compl_Ici] at htotal
  have hweight := measureReal_add_measureReal_compl (μ := μ) (s := Ici 0) measurableSet_Ici
  rw [compl_Ici,probReal_univ] at hweight
  rw [walkLaw, integral_add_measure ha.1 hb.1,ha.2,hb.2,a,b]
  simp only [measureReal_restrict_apply_univ]
  change α*(2*μ.real (Ici 0)-1) = (∫ x, x ∂μ) -
    ((∫ x in Ici 0, x ∂μ) + μ.real (Ici 0)*(-α) +
      ((∫ x in Iio 0, x ∂μ) + μ.real (Iio 0)*α))
  rw [← htotal]
  have hw := congrArg (fun x : ℝ => α*x) hweight
  nlinarith only [hw]

/-- Jensen for the absolute moment, at every finite time. -/
theorem first_moment_sq_le_second (A B : ProbabilityMeasure ℝ)
    (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ)) (n : ℕ) :
    (∫ x, |x| ∂walkLaw A B n)^2 ≤ ∫ x, x^2 ∂walkLaw A B n := by
  let := mass A B n
  have hLp : MemLp (fun x : ℝ => |x|) 2 (walkLaw A B n) := (squareIntegrable A B hA hB n).abs
  have h := variance_nonneg (fun x : ℝ => |x|) (walkLaw A B n)
  rw [variance_eq_sub hLp] at h
  change 0 ≤ (∫ x, |x|^2 ∂walkLaw A B n) - (∫ x, |x| ∂walkLaw A B n)^2 at h
  simpa only [sq_abs,sub_nonneg] using h

/-- Both first and second noninitial positions obey a coefficient of 1/2.
The proof combines the exact mean and second-moment drifts with Jensen. -/
theorem first_two_steps (A B : ProbabilityMeasure ℝ) (α σ : ℝ)
    (hα : 0 < α)
    (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ))
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α)
    (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A = σ^2)
    (vb : variance (fun x : ℝ => x) B = σ^2)
    (n : ℕ) (hn : n ≤ 2) :
    (∫ x, |x| ∂walkLaw A B n) ≤ α + σ^2/(2*α) := by
  let H := fun n => ∫ x, |x| ∂walkLaw A B n
  let V := fun n => ∫ x, x^2 ∂walkLaw A B n
  have H0 : H 0 = 0 := by simp [H,walkLaw]
  have V0 : V 0 = 0 := by simp [V,walkLaw]
  have b0 : (∫ x, x ∂walkLaw A B 0) = 0 := by simp [walkLaw]
  have p0 : (walkLaw A B 0).real (Ici 0)=1 := by simp [walkLaw,Measure.real]
  have m1 := signed_mean_balance A B α hA hB a b 0
  rw [p0,b0] at m1
  have mean1 : (∫ x, x ∂walkLaw A B 1) = -α := by linarith
  have Hj1 : α ≤ H 1 := by
    have h := abs_integral_le_integral_abs (μ := walkLaw A B 1) (f := fun x : ℝ => x)
    rw [mean1,abs_neg,abs_of_pos hα] at h
    exact h
  have hs0 : V 1 = α^2+σ^2 := by
    have h := balance A B α σ hA hB a b va vb 0
    change V 1 = V 0+(α^2+σ^2)-2*α*H 0 at h
    rw [H0,V0] at h
    linarith
  have hs1 : V 2 ≤ 2*σ^2 := by
    have h := balance A B α σ hA hB a b va vb 1
    change V 2 = V 1+(α^2+σ^2)-2*α*H 1 at h
    rw [hs0] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left Hj1 hα.le]
  have hs : 0 ≤ σ^2 := sq_nonneg σ
  have hdiv : 0 ≤ σ^2/(2*α) := by positivity
  have hprod : (α+σ^2/(2*α))* (2*α) = 2*α^2+σ^2 := by
    field_simp
    <;> ring
  have hbound1 : α^2+σ^2 ≤ (α+σ^2/(2*α))^2 := by
    have h := sq_nonneg (σ^2/(2*α))
    nlinarith only [h,hprod]
  have hbound2 : 2*σ^2 ≤ (α+σ^2/(2*α))^2 := by
    have h := sq_nonneg (α-σ^2/(2*α))
    nlinarith only [h,hprod]
  change H n ≤ α+σ^2/(2*α)
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn' with rfl|rfl|rfl
  · rw [H0]; positivity
  · have hJ : (H 1)^2 ≤ V 1 := first_moment_sq_le_second A B hA hB 1
    rw [hs0] at hJ
    have hN : 0 ≤ H 1 := integral_nonneg (fun _ => abs_nonneg _)
    nlinarith only [hJ,hbound1,hN,hα,hdiv]
  · have hJ : (H 2)^2 ≤ V 2 := first_moment_sq_le_second A B hA hB 2
    have hN : 0 ≤ H 2 := integral_nonneg (fun _ => abs_nonneg _)
    nlinarith only [hJ,hs1,hbound2,hN,hα,hdiv]

#print axioms signed_mean_balance
#print axioms first_moment_sq_le_second
#print axioms first_two_steps

end MO236296
