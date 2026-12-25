import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic

namespace OMA.S_mo_156846

/-- The constant as printed in the question, with the harmonic sum through `n`. -/
noncomputable def constant (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1 - ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1)) /
    ((n : ℝ) * ((n : ℝ) + 1))

/-- The right-hand side in zero-based indexing. -/
noncomputable def forcing (n i : ℕ) : ℝ :=
  1 / ((i : ℝ) + 2) - constant n

/-- The rows of the linear system and the weighted normalization. -/
def Solves (n : ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ i : ℕ, i < n →
    w i - (∑ j ∈ Finset.range (i + 1), w (n - (i + 1) + j)) /
      ((i : ℝ) + 1) = forcing n i) ∧
  (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * w i) = 0

/-- Existence of a solution to the system posed in the question. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ w : ℕ → ℝ, Solves n w := by
  sorry

end OMA.S_mo_156846

/-!
## Editorial target for the corrected constant

The preceding declaration records the question as printed, as refuted in #40091.
The asker's weighted average uses `H_(n+1)` after simplification. See #201128
for the correction, #293285 (chalu72) for corrected existence, and #221141 for
the explicit coordinate formula. The target below concerns this corrected system.
-/
namespace OMA.S_mo_156846.Corrected
open Finset

noncomputable section
/-- The sum at `lo, lo + 1, …, lo + count - 1`. -/
def segment (f : ℕ → ℝ) (lo count : ℕ) : ℝ :=
  ∑ j ∈ range count, f (lo + j)

/-- The harmonic number `H_m`, with `H_0 = 0`. -/
def harmonic (m : ℕ) : ℝ := segment (fun j => 1 / (j : ℝ)) 1 m

/-- The compatible constant, using `H_(n+1)`. -/
def constant (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1 - harmonic (n + 1)) / ((n : ℝ) * ((n : ℝ) + 1))

/-- The forcing at one-based index `i`. -/
def forcing (n i : ℕ) : ℝ := 1 / ((i : ℝ) + 1) - constant n

/-- The centered harmonic number `h_i` from the formula. -/
def centered (n i : ℕ) : ℝ :=
  harmonic i - (i : ℝ) / ((n : ℝ) + 1) * harmonic (n + 1)

/-- The increment `u_k` of the formula, used for `2 ≤ k ≤ n`. -/
def increment (n k : ℕ) : ℝ :=
  let q := n + 1 - k
  (forcing n q + (centered n k - centered n q) / ((k : ℝ) * (q : ℝ))) / ((k : ℝ) - 1)

private def incrementWeight (n k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) - 1) * increment n k

/-- The explicit solution at one-based index `1 ≤ i ≤ n`. -/
def coordinate (n i : ℕ) : ℝ :=
  forcing n i + segment (incrementWeight n) 2 (n - 1) / ((n : ℝ) * ((n : ℝ) + 1))
    - segment (increment n) (i + 1) (n - i)

/-- The closed form viewed as an `n`-dimensional vector. -/
def closedForm (n : ℕ) (i : Fin n) : ℝ := coordinate n ((i : ℕ) + 1)


/-- Read a finite vector at a zero-based index. The equations only use indices below `n`. -/
def extend {n : ℕ} (w : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then w ⟨i, h⟩ else 0

/-- The original row and weight layout, with the compatible forcing. -/
def Solves (n : ℕ) (w : Fin n → ℝ) : Prop :=
  (∀ i : ℕ, i < n →
    extend w i - (∑ j ∈ range (i + 1), extend w (n - (i + 1) + j)) /
      ((i : ℝ) + 1) = forcing n (i + 1)) ∧
  (∑ i ∈ range n, ((i : ℝ) + 1) * extend w i) = 0

/-- In every positive dimension, the displayed coordinate formula is the unique
normalized solution to the corrected system. -/
def ClosedFormClaim : Prop :=
  ∀ n : ℕ, 0 < n →
    Solves n (closedForm n) ∧ ∀ w : Fin n → ℝ, Solves n w → w = closedForm n

end
end OMA.S_mo_156846.Corrected
