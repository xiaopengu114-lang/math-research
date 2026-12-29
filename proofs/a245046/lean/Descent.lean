import A245046
import Mathlib.LinearAlgebra.Lagrange

/-!
The real coefficients in the curve estimate need not be algebraic.
If unboundedly many powers work, descend the normalized product by interpolation.
-/
open Polynomial
namespace A245046
variable {K : Type} [Field K]

theorem descent_at_powers (ι : K →+* ℝ) (a : K) (ha : 1 < ι a) (P : ℝ[X])
    (h : {t : ℕ | ∃ y : K, P.eval ((ι a)^t) = ι y}.Infinite) :
    ∃ R : K[X], R.map ι = P := by
  classical
  obtain ⟨s, hs, ns⟩ := h.exists_subset_card_eq (P.natDegree + 1)
  have hv : Set.InjOn (fun t : ℕ => (ι a)^t) (s : Set ℕ) :=
    (pow_right_strictMono₀ ha).injective.injOn
  have hw : Set.InjOn (fun t : ℕ => a^t) (s : Set ℕ) := by
    intro i hi j hj e
    apply hv hi hj
    simpa only [map_pow] using congrArg ι e
  have all : ∀ t : ℕ, ∃ y : K, t ∈ s → P.eval ((ι a)^t) = ι y := by
    intro t
    by_cases ht : t ∈ s
    · obtain ⟨y, hy⟩ := hs ht
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun e => (ht e).elim⟩
  choose r hr using all
  refine ⟨Lagrange.interpolate s (fun t => a^t) r, ?_⟩
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq s hv
  · exact degree_map_le.trans_lt (Lagrange.degree_interpolate_lt r hw)
  · apply degree_le_natDegree.trans_lt
    rw [ns, Nat.cast_withBot, Nat.cast_withBot, WithBot.coe_lt_coe]
    exact Nat.lt_succ_self _
  · intro t ht
    change eval ((ι a)^t) _ = _
    rw [← map_pow, eval_map_apply, Lagrange.eval_interpolate_at_node r hw ht]
    simpa only [map_pow] using (hr t ht).symm

/-- A number-field-only input suffices for the real-coefficient version. -/
def CurveOver (ι : K →+* ℝ) (a : K) : Prop :=
  ∀ R : K[X], ∀ U Q : ℝ[X], Squarefree Q → 0 < Q.natDegree → Q.eval 0 ≠ 0 →
    ∀ c : ℝ, 0 < c → R.map ι = C c⁻¹ * U^2 * Q →
    ∀ m : ℕ, ∃ N : ℕ, ∀ t k : ℕ, 0 < k →
      R.eval (a^t) = (a^t)^m * (k : K)^2 → t ≤ N

theorem curve_of_descent (ι : K →+* ℝ) (a : K) (ha : 1 < ι a)
    (h : CurveOver ι a) : CurveEstimate (ι a) := by
  intro U Q hq hd hz c hc m
  let P : ℝ[X] := C c⁻¹ * U^2 * Q
  let S := {t : ℕ | ∃ y : K, P.eval ((ι a)^t) = ι y}
  have aux (t k : ℕ)
      (he : (U.eval ((ι a)^t))^2 * Q.eval ((ι a)^t) = c * ((ι a)^t)^m * (k:ℝ)^2) :
      P.eval ((ι a)^t) = ι ((a^t)^m * (k : K)^2) := by
    simp only [P, eval_mul, eval_C, eval_pow, map_mul, map_pow, map_natCast]
    rw [mul_assoc, he]
    field_simp
  by_cases hf : S.Finite
  · obtain ⟨N,hN⟩ := hf.bddAbove
    exact ⟨N, fun t k _ he => hN (show t ∈ S from ⟨_, aux t k he⟩)⟩
  obtain ⟨R,hR⟩ := descent_at_powers ι a ha P hf
  obtain ⟨N,hN⟩ := h R U Q hq hd hz c hc hR m
  refine ⟨N, fun t k hk he => hN t k hk (ι.injective ?_)⟩
  rw [← eval_map_apply, hR, map_pow]
  exact aux t k he

end A245046
#print axioms A245046.curve_of_descent
