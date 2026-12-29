import HeightTransfer
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField
open scoped Classical

namespace A245046
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] {X : Scheme.{0}} {π : X ⟶ sp K}

/-- Every prime of contact at this point lies over a prime dividing k.
Counting each contact once therefore costs at most log k. -/
theorem count_le_log_of_hits (M : CountingModel π) (D : Set X) (x : Pt π F)
    (k : ℕ) (hk : 0 < k)
    (hit : ∀ w : Primes F, Hit M D x w → (k : 𝓞 F) ∈ w.asIdeal) :
    count M D x ≤ Real.log k := by
  let f : Primes F → ℝ := fun w => if Hit M D x w then logAbsoluteNorm w else 0
  change (∑ᶠ w, f w) / (Module.finrank ℚ F : ℝ) ≤ Real.log k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hs : (Function.support f).Finite
  · let s := hs.toFinset
    have sh (w : Primes F) (hw : w ∈ s) : Hit M D x w := by
      have h : f w ≠ 0 := hs.mem_toFinset.mp hw
      exact of_not_not (fun e => h (ite_eq_right e))
    have hle : Ideal.span {(k : 𝓞 F)} ≤ ∏ w ∈ s, w.asIdeal := by
      rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
      · exact le_iInf fun w => le_iInf fun hw => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hit w (sh w hw)))
      · intro a _ b _ h
        exact a.isCoprime_of_ne b h
    have hd := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, map_prod] at hd
    have hn := Nat.le_of_dvd (pow_pos hk _) hd
    have hnz (w : Primes F) (_ : w ∈ s) : (w.asIdeal.absNorm : ℝ) ≠ 0 := by
      exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot)
    have hp : (0 : ℝ) < ∏ w ∈ s, (w.asIdeal.absNorm : ℝ) :=
      Finset.prod_pos fun w hw => lt_of_le_of_ne (by positivity) (hnz w hw).symm
    have hb : (∏ w ∈ s, (w.asIdeal.absNorm : ℝ)) ≤ (k : ℝ)^Module.finrank ℚ F := by
      exact_mod_cast hn
    have hu := Real.log_le_log hp hb
    rw [Real.log_prod hnz, Real.log_pow] at hu
    rw [finsum_eq_sum_of_support_subset f (s := s) (fun _ hw => hs.mem_toFinset.mpr hw)]
    have hdpos : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    apply (div_le_iff₀ hdpos).mpr
    rw [mul_comm]
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hu
    intro w hw
    exact ite_eq_left (sh w hw)
  · rw [finsum_of_infinite_support hs, zero_div]
    exact Real.log_nonneg hk1

end A245046
#print axioms A245046.count_le_log_of_hits
