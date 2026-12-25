import MO156846Statement
import MO156846Current

/-!
Type-checked bridge from the archived MO 156846 certificate to the exact
editorial target proposed for the Left to Solve statement. The old printed
claim is deliberately independent of the declarations in this module.
-/

namespace MO156846Editorial
open Finset
open OMA.S_mo_156846.Corrected

@[simp] private theorem extend_fin {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    extend w i.val = w i := by
  simp [extend, i.isLt]

private theorem window {n i : ℕ} (hi : i < n) (f : ℕ → ℝ) :
    (∑ j ∈ range n, if n ≤ i + j + 1 then f j else 0) =
      ∑ j ∈ range (i + 1), f (n - (i + 1) + j) := by
  let q := n - (i + 1)
  let g : ℕ → ℝ := fun j => if n ≤ i + j + 1 then f j else 0
  have hq : n = q + (i + 1) := by dsimp [q]; omega
  have hs : ∑ j ∈ range n, g j =
      (∑ j ∈ range q, g j) + ∑ j ∈ range (i + 1), g (q + j) := by
    exact (congrArg (fun m => ∑ j ∈ range m, g j) hq).trans (sum_range_add g q (i + 1))
  change ∑ j ∈ range n, g j = ∑ j ∈ range (i + 1), f (q + j)
  have hz : ∑ j ∈ range q, g j = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    dsimp [g]
    rw [if_neg (by omega)]
  rw [hs, hz, zero_add]
  apply sum_congr rfl
  intro j _
  dsimp [g]
  rw [if_pos (by omega)]

private theorem transition_sum {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, MO156846.transition n i j * w j) =
      (∑ j ∈ range (i.val + 1), extend w (n - (i.val + 1) + j)) /
        ((i.val : ℝ) + 1) := by
  let c : ℝ := 1 / ((i.val : ℝ) + 1)
  calc
    _ = ∑ j ∈ range n, if n ≤ i.val + j + 1 then c * extend w j else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => if n ≤ i.val + j + 1 then c * extend w j else 0) n]
      apply sum_congr rfl
      intro j _
      simp only [MO156846.transition, extend_fin]
      split_ifs <;> simp [c]
    _ = _ := by
      rw [window i.isLt, ← mul_sum]
      dsimp [c]
      ring

/-- The upstream row layout and the certificate's matrix-vector layout are equivalent. -/
theorem rowForm_equiv {n : ℕ} (w : Fin n → ℝ) :
    MO156846.Solves n w ↔ Solves n w := by
  unfold MO156846.Solves Solves
  have hnorm :
      (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * w i) =
        ∑ i ∈ range n, ((i : ℝ) + 1) * extend w i := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ((j : ℝ) + 1) * extend w j) n]
    simp only [extend_fin]
  rw [← hnorm]
  apply and_congr_left'
  constructor
  · intro h i hi
    let k : Fin n := ⟨i, hi⟩
    have hh := h k
    rw [transition_sum] at hh
    change extend w i - _ = _
    rw [show extend w i = w k from extend_fin w k]
    exact hh
  · intro h i
    rw [transition_sum]
    change _ = forcing n (i.val + 1)
    simpa only [extend_fin] using h i.val i.isLt

/-- The archived certificate proves the exact proposed editorial target. -/
theorem corrected_closed_form_certificate : ClosedFormClaim := by
  intro n hn
  refine ⟨?_, ?_⟩
  · exact (rowForm_equiv _).mp (MO156846.closedForm_solves hn)
  · intro w hw
    exact MO156846.solution_eq_closedForm hn ((rowForm_equiv w).mpr hw)

#print axioms MO156846Editorial.rowForm_equiv
#print axioms MO156846Editorial.corrected_closed_form_certificate
end MO156846Editorial
