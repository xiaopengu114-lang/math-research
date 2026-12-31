import SpatialPosition
import LargeVariance

set_option pp.fullNames true
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000

/-! Final declarations. The law and original proposition are in WalkLaw.
The full position audit is proved in SpatialPosition by ordinary
kernel checks. No upper bound on time or support appears here. -/
open MeasureTheory ProbabilityTheory OMA.S_mo_236296

namespace MO236296

theorem all_times (A B : ProbabilityMeasure ℝ) (α σ : ℝ)
    (hα : 0 < α) (hσ : 0 ≤ σ)
    (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ))
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A ≤ σ^2) (vb : variance (fun x : ℝ => x) B ≤ σ^2)
    (n : ℕ) : (∫ x, |x| ∂walkLaw A B n) ≤ α+(999/1000)*(σ^2/α) :=
  Verified.bounded Verified.passed A B α σ hα hσ hA hB a b va vb n

theorem strict (A B : ProbabilityMeasure ℝ) (α σ : ℝ)
    (hα : 0 < α) (hσ : 0 < σ)
    (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ))
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A ≤ σ^2) (vb : variance (fun x : ℝ => x) B ≤ σ^2)
    (n : ℕ) : (∫ x, |x| ∂walkLaw A B n) < (α^2+σ^2)/α := by
  have h := all_times A B α σ hα hσ.le hA hB a b va vb n
  rw [show (α^2+σ^2)/α = α+σ^2/α by field_simp]
  linarith only [h,show 0 < σ^2/α by positivity]

theorem loss : LossBound (499/500) := Verified.loss Verified.passed

theorem improved (A B : ProbabilityMeasure ℝ) (α σ : ℝ)
    (hα : 0 < α) (hσ : 0 ≤ σ)
    (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ))
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A ≤ σ^2) (vb : variance (fun x : ℝ => x) B ≤ σ^2)
    (n : ℕ) :
    (∫ x, |x| ∂walkLaw A B n) ≤ α+(998716/1000000)*(σ^2/α) := by
  exact Verified.refined Verified.passed A B α σ hα hσ hA hB a b va vb n

theorem high_chart (A B : ProbabilityMeasure ℝ) (α σ : ℝ)
    (hα : 0 < α)
    (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ))
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A ≤ σ^2) (vb : variance (fun x : ℝ => x) B ≤ σ^2)
    {k : ℕ} (hb : Blend.InBand k (1/(1+σ^2/α^2))) (n : ℕ) :
    (∫ x, |x| ∂walkLaw A B n) ≤ Blend.bandRate k * (α+σ^2/α) :=
  Blend.high_at (Verified.profiles Verified.passed) A B α σ hα hA hB a b va vb hb n

theorem improved_loss : LossBound (997432/1000000) :=
  Verified.refined_loss Verified.passed

/-- The least admissible coefficient exists. Its exact value is left open. -/
theorem coefficient_bounds :
    IsLeast {c : ℝ | Lower.Uniform c} Lower.best ∧
      3/4 ≤ Lower.best ∧ Lower.best ≤ 998716/1000000 :=
  Lower.optimal (c := 998716/1000000) improved

#print axioms coefficient_bounds
#print axioms improved
#print axioms improved_loss
#print axioms high_chart

#print axioms loss
#print axioms all_times
#print axioms strict
end MO236296

namespace OMA.S_mo_236296
theorem main (μA μB : ProbabilityMeasure ℝ) (α σ : ℝ) (hα : 0 < α) (hσ : 0 ≤ σ)
    (hA : MemLp (fun x : ℝ => x) 2 (μA : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (μB : Measure ℝ))
    (a : (∫ x, x ∂(μA : Measure ℝ)) = -α) (b : (∫ x, x ∂(μB : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) (μA : Measure ℝ) = σ^2)
    (vb : variance (fun x : ℝ => x) (μB : Measure ℝ) = σ^2) :
    ∀ n : ℕ, (∫ x, |x| ∂walkLaw μA μB n) ≤ (α^2 + σ^2)/α :=
  MO236296.Verified.original MO236296.Verified.passed μA μB α σ hα hσ hA hB a b va vb

example : Target := main
#print axioms main
end OMA.S_mo_236296

namespace OMA.R_mo_236296_R1
theorem solved_H2 : H2 := (both_of_target OMA.S_mo_236296.main).2
#print axioms solved_H2
end OMA.R_mo_236296_R1

/-- The public problem interface. The proof uses the reduction directly. -/
theorem OMA.solution : type_of% @OMA.S_mo_236296.main :=
  MO236296.Verified.original MO236296.Verified.passed
example : OMA.S_mo_236296.Target := OMA.solution
#print axioms OMA.solution
