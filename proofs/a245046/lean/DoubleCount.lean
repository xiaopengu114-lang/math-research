import Counting
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open scoped Classical

namespace A245046
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] {X : Scheme.{0}} {π : X ⟶ sp K}

/-- When each prime of contact divides the evaluation ideal at least twice,
the normalized logarithmic norm pays for twice the truncated count. -/
theorem count_double (M : CountingModel π) (D : Set X) (x : Pt π F)
    (J : Ideal (𝓞 F)) (hj : J ≠ ⊥)
    (hit : ∀ w : Primes F, Hit M D x w → J ≤ w.asIdeal^2) :
    2 * count M D x ≤ Real.log (J.absNorm : ℝ) / Module.finrank ℚ F := by
  let f : Primes F → ℝ := fun w => if Hit M D x w then logAbsoluteNorm w else 0
  change 2 * ((∑ᶠ w, f w) / (Module.finrank ℚ F : ℝ)) ≤ _
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hnJ : 0 < J.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hj)
  by_cases hs : (Function.support f).Finite
  · let s := hs.toFinset
    have sh (w : Primes F) (hw : w ∈ s) : Hit M D x w := by
      have h : f w ≠ 0 := hs.mem_toFinset.mp hw
      exact of_not_not (fun e => h (ite_eq_right e))
    have hle : J ≤ ∏ w ∈ s, w.asIdeal^2 := by
      rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
      · exact le_iInf fun w => le_iInf fun hw => hit w (sh w hw)
      · intro a _ b _ h
        exact a.isCoprime_pow_of_ne b h 2 2
    have hd := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [Finset.prod_pow, map_pow, map_prod] at hd
    have hn := Nat.le_of_dvd hnJ hd
    have hnz (w : Primes F) (_ : w ∈ s) : (w.asIdeal.absNorm : ℝ) ≠ 0 := by
      exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot)
    have hp : (0 : ℝ) < ∏ w ∈ s, (w.asIdeal.absNorm : ℝ) :=
      Finset.prod_pos fun w hw => lt_of_le_of_ne (by positivity) (hnz w hw).symm
    have hb : (∏ w ∈ s, (w.asIdeal.absNorm : ℝ))^2 ≤ (J.absNorm : ℝ) := by
      exact_mod_cast hn
    have hu := Real.log_le_log (pow_pos hp 2) hb
    rw [Real.log_pow, Real.log_prod hnz] at hu
    norm_num only [Nat.cast_ofNat] at hu
    rw [finsum_eq_sum_of_support_subset f (s := s) (fun _ hw => hs.mem_toFinset.mpr hw)]
    refine le_trans (le_of_eq (congrArg (fun r : ℝ => 2*r) (Finset.sum_congr rfl ?_))) hu
    intro w hw
    exact ite_eq_left (sh w hw)
  · rw [finsum_of_infinite_support hs, mul_zero]
    exact Real.log_nonneg (by exact_mod_cast hnJ)

end A245046
#print axioms A245046.count_double
