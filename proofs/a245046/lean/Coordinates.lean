import Archimedean
import Golden
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
open OAI.NumberTheory.Transcendence.Arith NumberField
noncomputable section
namespace A245046

theorem normalized_power (t : ℕ) :
    height (alpha ^ t) = t * Real.log phi / 2 := by
  have hu (v : FinitePlace goldenField) : v alpha ≤ 1 := by
    have hv := v.add_le alpha 1
    rw [← alpha_sq,map_pow,map_one] at hv
    by_contra! hh
    rw [max_eq_left hh.le] at hv
    nlinarith
  have hf : (∏ᶠ v : FinitePlace goldenField, max (v (alpha^t)) 1) = 1 :=
    finprod_eq_one_of_forall_eq_one fun v => by
      rw [map_pow]
      exact max_eq_right (pow_le_one₀ (v.val.nonneg alpha) (hu v))
  rw [height_eq,Height.logHeight₁_eq_log_mulHeight₁,NumberField.mulHeight₁_eq,hf,mul_one]
  have h := power_height alphaInt alpha_unit alpha_sq t
  rw [show (alphaInt : goldenField) = alpha from rfl] at h
  simpa only [max_comm] using h

def two (x : goldenField) (b : Bool) : goldenField := if b then x else 1

theorem two_height (x : goldenField) : projectiveHeight (two x) = height x := by
  change _ = projectiveHeight (fun o : Option Unit => o.elim 1 (fun _ => x))
  apply projectiveHeight_congr
  ext a
  simp [Set.mem_range, two, Option.exists, or_comm, eq_comm]

def grid (x y : goldenField) (p : Bool × Bool) := two x p.1 * two y p.2

theorem grid_height (x y : goldenField) : projectiveHeight (grid x y) ≤ height x + height y := by
  have h (z : goldenField) : affineHeight (two z) = height z :=
    (affineHeight_of_one ⟨false,rfl⟩).trans (two_height z)
  refine (projectiveHeight_le_affineHeight _).trans ?_
  have e₁ := affineHeight_comp_le (Set.finite_range (two x)) (Prod.fst : Bool × Bool → Bool)
  have e₂ := affineHeight_comp_le (Set.finite_range (two y)) (Prod.snd : Bool × Bool → Bool)
  rw [h] at e₁ e₂
  exact (affineHeight_mul_le (Set.finite_range (two x ∘ Prod.fst))
    (Set.finite_range (two y ∘ Prod.snd))).trans (add_le_add e₁ e₂)

end A245046
#print axioms A245046.normalized_power
#print axioms A245046.grid_height
