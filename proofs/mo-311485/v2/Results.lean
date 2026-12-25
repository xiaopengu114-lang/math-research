import DegreeTowers
import SignedArray
import ProofInputs

/-!
# MO 311485 — results with the two OpenAI inputs discharged

The inputs are proofs in the OAI solution library at commit
0a7d702ba75db81ba09de7600adeefcd637588c1. The alternative replay procedure
checks the corresponding exported proof terms with the kernel.
-/

noncomputable section
namespace MO311485.Results
open Polynomial Filter Topology

theorem schanuel : SchanuelStatement :=
  OAI.NumberTheory.Transcendence.schanuel

theorem discrepancy : DiscrepancyStatement :=
  OAI.NumberTheory.Transcendence.Schanuel.exists_derivation_discrepancy_eq

/-- Each individual nonsquare integer parameter, of either sign. -/
theorem quadratic_over_pi {d : ℤ} (hd : ¬ IsSquare d) :
    Transcendental PiField (S (quad d) : ℂ) :=
  quad_over_pi schanuel hd

theorem quadratic {d : ℤ} (hd : ¬ IsSquare d) :
    Transcendental ℚ (∑' n : ℕ, 1 / ((((n : ℤ)+1)^2 - d : ℤ) : ℝ)) := by
  simpa only [S,quad,eval_sub,eval_pow,eval_X,eval_C] using quad_real schanuel hd

theorem parameter_two : Transcendental ℚ (S (quad 2)) :=
  quad_real schanuel (by
    intro h
    exact (Nat.prime_iff.mp Nat.prime_two).not_isSquare (Int.isSquare_natCast_iff.mp h))

/-- Both orientations together, with no symmetry hypothesis. -/
theorem bilateral_transcendental {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Transcendental PiField (bilateral f) :=
  bilateral_over_pi discrepancy hf hd

theorem at_least_one_over_pi {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Transcendental PiField (S f : ℂ) ∨ Transcendental PiField (backward f) :=
  one_side_over_pi discrepancy hf hd

theorem at_least_one_orientation {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Transcendental ℚ (∑' n : ℕ, 1 / ((f.eval ((n:ℤ)+1) : ℤ) : ℝ)) ∨
    Transcendental ℚ (∑' n : ℕ, 1 / ((f.eval (-((n:ℤ)+1)) : ℤ) : ℝ)) :=
  paired_real discrepancy hf hd

theorem reflected_over_pi {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (a : ℤ) (ha : ∀ m : ℤ, f.eval (a-m) = f.eval m) :
    Transcendental PiField (S f : ℂ) :=
  reflection_over_pi discrepancy hf hd a ha

/-- The original conclusion under an explicit integral reflection condition. -/
theorem reflected {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (a : ℤ) (ha : ∀ m : ℤ, f.eval (a-m) = f.eval m) :
    Irrational (∑' n : ℕ, 1 / ((f.eval ((n:ℤ)+1) : ℤ) : ℝ)) :=
  (reflection_real discrepancy hf hd a ha).irrational

theorem monic_quadratic {f : ℤ[X]} (hf : Irreducible f) (hd : f.natDegree = 2)
    (hm : f.Monic) : Transcendental PiField (S f : ℂ) :=
  quadratic_monic discrepancy hf hd hm

theorem integral_root_sum {f : ℤ[X]} (hf : Irreducible f) (hd : f.natDegree = 2)
    (hb : f.coeff 2 ∣ f.coeff 1) : Transcendental PiField (S f : ℂ) :=
  quadratic_integral_axis discrepancy hf hd hb

theorem even_polynomial (g : ℤ[X]) (hf : Irreducible (g.comp (X^2)))
    (hd : 2 ≤ (g.comp (X^2)).natDegree) :
    Transcendental PiField (S (g.comp (X^2)) : ℂ) :=
  even_composition discrepancy g hf hd

theorem exact_count (N : ℕ) : (good N).card = N - Nat.sqrt N :=
  good_count schanuel N

theorem density_one :
    Tendsto (fun N : ℕ => ((good N).card : ℝ) / N) atTop (𝓝 1) :=
  good_density schanuel

theorem distinct_square_classes {ι : Type} (d : ι → ℤ)
    (hn : ∀ i, ¬ IsSquare (d i))
    (hd : ∀ i j, i ≠ j → ¬ IsSquare (d i * d j)) :
    AlgebraicIndependent PiField (fun i => (S (quad (d i)) : ℂ)) :=
  independent_classes discrepancy d hn hd

theorem squarefree_family :
    AlgebraicIndependent PiField
      (fun k : {n : ℕ // Squarefree n ∧ n ≠ 1} => (S (quad (k.val : ℤ)) : ℂ)) :=
  independent_squarefree discrepancy

theorem prime_family :
    AlgebraicIndependent PiField (fun p : Nat.Primes => (S (quad (p.val : ℤ)) : ℂ)) :=
  independent_primes discrepancy

/-- Exact criterion, with no finiteness assumption on the index type. -/
theorem square_class_criterion {ι : Type} (d : ι → ℤ)
    (hn : ∀ i, ¬ IsSquare (d i)) :
    AlgebraicIndependent PiField (fun i => (S (quad (d i)) : ℂ)) ↔
      ∀ i j, i ≠ j → ¬ IsSquare (d i * d j) :=
  classes_iff discrepancy d hn

/-- In particular, π and the entire prime-indexed family are independent. -/
theorem primes_and_pi :
    AlgebraicIndependent ℚ (Sum.elim (fun p : Nat.Primes => (S (quad (p.val : ℤ)) : ℂ))
      (fun _ : Unit => (Real.pi : ℂ))) :=
  joint_with_pi discrepancy prime_family

/-- This identifies the finite cotangent expression with the unordered integer sum. -/
theorem has_bilateral_sum {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    HasSum (fun n : ℤ => 1 / ((f.eval n : ℤ) : ℂ)) (bilateral f) := by
  have hp : HasSum (fun n : ℕ => term f n) (forward f + term f 0) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa only [Finset.sum_range_one,Nat.cast_zero,Nat.cast_add,Nat.cast_one,
      add_sub_cancel_right] using has_forward hf hd
  have h := HasSum.of_nat_of_neg_add_one (f := term f) hp (decomposition hf hd).1.hasSum
  rw [(decomposition hf hd).2,add_right_comm]
  simp only [one_div]
  exact h

theorem integer_sum {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    Transcendental PiField (∑' n : ℤ, 1 / ((f.eval n : ℤ) : ℂ)) := by
  rw [(has_bilateral_sum hf hd).tsum_eq]
  exact bilateral_transcendental hf hd

/-- All irreducible quadratics, arbitrary leading coefficient. -/
theorem bilateral_discriminants {ι : Type} (p : ι → ℤ[X])
    (hf : ∀ i, Irreducible (p i)) (hd : ∀ i, (p i).natDegree = 2) :
    AlgebraicIndependent PiField (fun i => bilateral (p i)) ↔
      ∀ i j, i ≠ j → ¬ IsSquare (delta (p i) * delta (p j)) :=
  quadratic_bilateral_iff discrepancy p hf hd

theorem positive_discriminants {ι : Type} (p : ι → ℤ[X])
    (hf : ∀ i, Irreducible (p i)) (hd : ∀ i, (p i).natDegree = 2)
    (hb : ∀ i, (p i).coeff 2 ∣ (p i).coeff 1) :
    AlgebraicIndependent PiField (fun i => (S (p i) : ℂ)) ↔
      ∀ i j, i ≠ j → ¬ IsSquare (delta (p i) * delta (p j)) :=
  quadratic_reflected_iff discrepancy p hf hd hb

theorem simultaneous_orientations {ι : Type} (p : ι → ℤ[X])
    (hf : ∀ i, Irreducible (p i)) (hd : ∀ i, (p i).natDegree = 2)
    (hdist : ∀ i j, i ≠ j → ¬ IsSquare (delta (p i) * delta (p j))) :
    ∃ c : ι → Bool, AlgebraicIndependent ℚ
      (Sum.elim (fun i => side (p i) (c i)) (fun _ : Unit => (Real.pi : ℂ))) :=
  quadratic_choices discrepancy p hf hd hdist

theorem bilateral_prime_degrees {ι : Type} (p : ι → ℤ[X])
    (hf : ∀ i, Irreducible (p i)) (hp : ∀ i, (p i).natDegree.Prime)
    (hinj : Function.Injective (fun i => (p i).natDegree)) :
    AlgebraicIndependent PiField (fun i => bilateral (p i)) :=
  independent_prime_degrees discrepancy p hf hp hinj

theorem prime_degree_orientations {ι : Type} (p : ι → ℤ[X])
    (hf : ∀ i, Irreducible (p i)) (hp : ∀ i, (p i).natDegree.Prime)
    (hinj : Function.Injective (fun i => (p i).natDegree)) :
    ∃ c : ι → Bool, AlgebraicIndependent ℚ
      (Sum.elim (fun i => side (p i) (c i)) (fun _ : Unit => (Real.pi : ℂ))) := by
  obtain ⟨c,hc⟩ := choose_sides hf (fun i => (hp i).two_le)
    (bilateral_prime_degrees p hf hp hinj)
  exact ⟨c,joint_with_pi discrepancy hc⟩

theorem even_prime_family {ι : Type} (g : ι → ℤ[X])
    (hf : ∀ i, Irreducible ((g i).comp (X^2)))
    (hp : ∀ i, (g i).natDegree.Prime) (hinj : Function.Injective (fun i => (g i).natDegree)) :
    AlgebraicIndependent PiField (fun i => (S ((g i).comp (X^2)) : ℂ)) :=
  even_prime_degrees discrepancy g hf hp hinj

/-- Every squarefree integer greater than one occurs with both signs, simultaneously. -/
theorem signed_array :
    AlgebraicIndependent PiField (fun i : Radical.Index =>
      (((∑' k : ℕ, 1 / ((((k : ℤ)+1)^(2*i.1.val) -
        (if i.2.2 then (i.2.1.val : ℤ) else -(i.2.1.val : ℤ)) : ℤ) : ℝ)) : ℝ) : ℂ)) := by
  simpa only [S,Radical.polynomial,Radical.binom,Radical.signed,eval_sub,eval_pow,eval_X,eval_C]
    using Radical.signed_squarefree_array discrepancy

theorem signed_array_and_pi :
    AlgebraicIndependent ℚ (Sum.elim (fun i => (S (Radical.polynomial i) : ℂ))
      (fun _ : Unit => (Real.pi : ℂ))) :=
  joint_with_pi discrepancy (Radical.signed_squarefree_array discrepancy)

/-- The five-number example on page 8, including a shared prime and both signs. -/
theorem five_numbers :
    AlgebraicIndependent ℚ
      (Sum.elim (fun i : Fin 4 =>
        (S (if i = 0 then X^4 - C 2 else if i = 1 then X^4 + C 2
          else if i = 2 then X^4 - C 6 else X^12 - C 2) : ℂ))
        (fun _ : Unit => (Real.pi : ℂ))) := by
  let two : Radical.Param := ⟨2,Nat.squarefree_two,by decide⟩
  let six : Radical.Param := ⟨6,(Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
    ⟨Nat.squarefree_two,(Nat.prime_iff.mp Nat.prime_three).squarefree⟩,by decide⟩
  let e : Fin 4 → Radical.Index := fun i =>
    if i = 0 then (⟨2,by decide⟩,two,true)
    else if i = 1 then (⟨2,by decide⟩,two,false)
    else if i = 2 then (⟨2,by decide⟩,six,true)
    else (⟨6,by decide⟩,two,true)
  have hi : Function.Injective e := by
    show ∀ ⦃i j : Fin 4⦄, e i = e j → i = j
    decide +revert
  have he : (fun i : Fin 4 =>
      (S (if i = 0 then X^4 - C 2 else if i = 1 then X^4 + C 2
        else if i = 2 then X^4 - C 6 else X^12 - C 2) : ℂ)) =
      (fun i => (S (Radical.polynomial i) : ℂ)) ∘ e := by
    funext i
    fin_cases i <;> norm_num [e,two,six,Radical.polynomial,Radical.binom,Radical.signed,sub_neg_eq_add] <;> rfl
  rw [he]
  exact joint_with_pi discrepancy ((Radical.signed_squarefree_array discrepancy).comp e hi)

end MO311485.Results
