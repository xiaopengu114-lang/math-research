import R1Analytic
import Results

/-!
# What the v2 arithmetic results prove about the proposed H3

This module uses the checked v2 inputs. The arithmetic target is stated
with the real-part expression used in the proposed reduction.
-/

noncomputable section
namespace MO311485.ReductionR1
open Polynomial
variable {f : ℤ[X]}

theorem eq_tail (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    digammaSum f = S f := digamma_eq hf hd

def reverseX : ℤ[X] ≃* ℤ[X] where
  toFun g := g.comp (-X)
  invFun g := g.comp (-X)
  left_inv := comp_neg_X_comp_neg_X
  right_inv := comp_neg_X_comp_neg_X
  map_mul' := mul_comp_neg_X

theorem reverse_irreducible (hf : Irreducible f) :
    Irreducible (f.comp (-X)) :=
  (MulEquiv.irreducible_iff reverseX).mpr hf

theorem reverse_degree (f : ℤ[X]) :
    (f.comp (-X)).natDegree = f.natDegree :=
  natDegree_eq_of_degree_eq degree_comp_neg_X

theorem eq_reverse (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    (digammaSum (f.comp (-X)) : ℂ) = backward f := by
  rw [eq_tail (reverse_irreducible hf) (by rwa [reverse_degree]),← backward_real]
  simp [S,eval_comp]

/-- One of the two actual H3 expressions is transcendental over Q(π). -/
theorem arithmetic_pair (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Transcendental PiField (digammaSum f : ℂ) ∨
      Transcendental PiField (digammaSum (f.comp (-X)) : ℂ) := by
  rw [eq_tail hf hd,eq_reverse hf hd]
  exact Results.at_least_one_over_pi hf hd

theorem h3_pair (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Irrational (digammaSum f) ∨ Irrational (digammaSum (f.comp (-X))) :=
  (arithmetic_pair hf hd).imp
    (fun h => (real_transcendental h).irrational)
    (fun h => (real_transcendental h).irrational)

/-- Integral reflection gives H3 with its original positive direction. -/
theorem h3_reflected (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (a : ℤ) (ha : ∀ m : ℤ, f.eval (a-m) = f.eval m) :
    let p := f.map (Int.castRingHom ℂ)
    Irrational (∑ z ∈ p.roots.toFinset, ∑' n : ℕ,
      ((p.derivative.eval z)⁻¹ * (1 / ((n : ℂ) + 1 - z) - 1 / ((n : ℂ) + 1))).re) := by
  change Irrational (digammaSum f)
  rw [eq_tail hf hd]
  exact Results.reflected hf hd a ha

/-- The signed squarefree array is a simultaneous H3 result with π adjoined. -/
theorem h3_array_and_pi :
    AlgebraicIndependent ℚ (Sum.elim
      (fun i => (digammaSum (Radical.polynomial i) : ℂ))
      (fun _ : Unit => (Real.pi : ℂ))) := by
  simp_rw [fun i => eq_tail (Radical.irred i) (Radical.large i)]
  exact Results.signed_array_and_pi

/-- The information lost in passing to the bilateral value. -/
def imbalance (f : ℤ[X]) : ℂ :=
  (digammaSum f : ℂ) - (digammaSum (f.comp (-X)) : ℂ)

/-- An algebraic difference suffices even without specifying a reflection. -/
theorem algebraic_difference (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (h : IsAlgebraic PiField (imbalance f)) :
    Transcendental PiField (digammaSum f : ℂ) ∧
      Transcendental PiField (digammaSum (f.comp (-X)) : ℂ) := by
  unfold imbalance at h
  constructor
  · intro ha
    rcases arithmetic_pair hf hd with hx | hy
    · exact hx ha
    exact hy (by simpa only [sub_sub_cancel] using ha.sub h)
  · intro ha
    rcases arithmetic_pair hf hd with hx | hy
    · exact hx (by simpa only [sub_add_cancel] using h.add ha)
    exact hy ha

theorem reflected_difference (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (a : ℤ) (ha : ∀ m : ℤ, f.eval (a-m) = f.eval m) :
    IsAlgebraic PiField (imbalance f) := by
  obtain ⟨q,hq⟩ := shift hf hd a ha
  rw [imbalance,eq_tail hf hd,eq_reverse hf hd,cast_S hf hd,← neg_sub (backward f) (forward f),← hq]
  exact (isAlgebraic_ratCast PiField q).neg

/-- It suffices to treat polynomials with a transcendental imbalance.
All integral reflections are automatically excluded from that class. -/
theorem remaining_iff :
    (∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
       Irrational (∑' n : ℕ, 1 / ((f.eval ((n : ℤ) + 1) : ℤ) : ℝ))) ↔
    (∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
       Transcendental PiField (imbalance f) → Irrational (digammaSum f)) := by
  rw [← arithmetic_iff]
  constructor
  · exact fun H f hf hd _ => H f hf hd
  · intro H f hf hd
    by_cases ha : IsAlgebraic PiField (imbalance f)
    · exact (real_transcendental (algebraic_difference hf hd ha).1).irrational
    exact H f hf hd ha

end MO311485.ReductionR1

#print axioms MO311485.ReductionR1.reverse_irreducible
#print axioms MO311485.ReductionR1.eq_reverse
#print axioms MO311485.ReductionR1.arithmetic_pair
#print axioms MO311485.ReductionR1.h3_pair
#print axioms MO311485.ReductionR1.h3_reflected
#print axioms MO311485.ReductionR1.h3_array_and_pi
#print axioms MO311485.ReductionR1.algebraic_difference
#print axioms MO311485.ReductionR1.reflected_difference
#print axioms MO311485.ReductionR1.remaining_iff
