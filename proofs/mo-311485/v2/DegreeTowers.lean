import Relative

/-!
# Degree criteria for independence of reciprocal sums

To keep a prime q out of a field degree, adjoin roots one at a time
using equations of degree below q. For even polynomials we can first
adjoin the squares of the roots, followed by quadratic extensions.
-/

noncomputable section
namespace MO311485
open Polynomial IntermediateField Module
variable {f : ℤ[X]} {q : ℕ} {ι : Type} {z : ℂ}

theorem node_degree (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (hz : z ∈ nodes f) :
    finrank ℚ ℚ⟮z⟯ = f.natDegree := by
  have hi := pq_irred hf hd
  rw [adjoin.finrank (node_alg hf hd hz).isIntegral,
    ← minpoly.eq_of_irreducible hi ((node_iff hf).mp hz),
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero))]
  rw [pq,natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]

/-- A root can be included while keeping q out of the field degree. -/
def CanInclude (q : ℕ) (z : ℂ) : Prop :=
  ∀ K : IntermediateField ℚ ℂ, ¬q ∣ finrank ℚ K →
    ∃ F : IntermediateField ℚ ℂ, K ≤ F ∧ z ∈ F ∧ ¬q ∣ finrank ℚ F

theorem extend_field (hq : q.Prime) (K : IntermediateField ℚ ℂ)
    (hn : ¬q ∣ finrank ℚ K) {g : K[X]} (hg : g ≠ 0) (hl : g.natDegree < q)
    (h : aeval z g = 0) :
    ∃ F : IntermediateField ℚ ℂ, K ≤ F ∧ z ∈ F ∧ ¬q ∣ finrank ℚ F := by
  have hi : IsIntegral K z := (show IsAlgebraic K z from ⟨g,hg,h⟩).isIntegral
  have hd : (minpoly K z).natDegree < q :=
    lt_of_le_of_lt (natDegree_le_of_dvd (minpoly.dvd K z h) hg) hl
  refine ⟨(K⟮z⟯).restrictScalars ℚ,?_,mem_adjoin_simple_self K z,?_⟩
  · exact fun a ha => (K⟮z⟯).algebraMap_mem ⟨a,ha⟩
  · change ¬ q ∣ finrank ℚ K⟮z⟯
    rw [← Module.finrank_mul_finrank ℚ K K⟮z⟯,adjoin.finrank hi,hq.dvd_mul]
    exact fun hq' => hd.not_ge (Nat.le_of_dvd (minpoly.natDegree_pos hi) (hq'.resolve_left hn))

theorem include_small (hq : q.Prime) (hf : f ≠ 0) (hl : f.natDegree < q)
    (hz : aeval z (pq f) = 0) : CanInclude q z := by
  intro K hk
  have hn : pq f ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℚ))).mpr hf
  apply extend_field hq K hk (g := (pq f).map (algebraMap ℚ K))
  · exact (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hn
  · rw [natDegree_map,pq,natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    exact hl
  · rwa [aeval_map_algebraMap]

theorem include_sqrt (hq : q.Prime) (hl : 2 < q) (hz : CanInclude q (z^2)) :
    CanInclude q z := by
  intro K hk
  obtain ⟨F,hKF,hs,hF⟩ := hz K hk
  let a : F := ⟨z^2,hs⟩
  have hd : (X^2-C a).natDegree = 2 := natDegree_X_pow_sub_C
  obtain ⟨E,hFE,he,hE⟩ := extend_field (z := z) hq F hF (g := X^2-C a)
    (fun h0 => by rw [h0,natDegree_zero] at hd; contradiction)
    (by rw [hd]; exact hl) (by simp [a])
  exact ⟨E,hKF.trans hFE,he,hE⟩

theorem include_family (hq : q.Prime) (s : Set ℂ) (hs : s.Finite)
    (h : ∀ z ∈ s, CanInclude q z) :
    ∃ K : IntermediateField ℚ ℂ, s ⊆ K ∧ ¬q ∣ finrank ℚ K := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨⊥,Set.empty_subset _,by rw [IntermediateField.finrank_bot]; exact hq.not_dvd_one⟩
  | @insert z s _ _ ih =>
    obtain ⟨K,hK,hn⟩ := ih (fun y hy => h y (Set.mem_insert_of_mem _ hy))
    obtain ⟨F,hF,hz,hq'⟩ := h z (Set.mem_insert _ _) K hn
    exact ⟨F,Set.insert_subset hz (fun x hx => hF (hK hx)),hq'⟩

theorem prime_separator (disc : DiscrepancyStatement)
    {p : ι → ℤ[X]} (hf : ∀ i, Irreducible (p i)) (hd : ∀ i, 2 ≤ (p i).natDegree)
    (d : ι → ℕ) (hq : ∀ i, (d i).Prime) (hdiv : ∀ i, d i ∣ (p i).natDegree)
    (hsmall : ∀ i j, j ≠ i → d j ≤ d i → ∀ z ∈ nodes (p j), CanInclude (d i) z) :
    AlgebraicIndependent PiField (fun i => bilateral (p i)) := by
  apply filtered_independence disc hf hd d
  intro i s hs
  let A := ⋃ j ∈ (s : Set ι), (nodes (p j) : Set ℂ)
  have ha : A.Finite := s.finite_toSet.biUnion (fun j _ => (nodes (p j)).finite_toSet)
  have hc : ∀ z ∈ A, CanInclude (d i) z := by
    intro z hz
    obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp hz
    exact hsmall i j (hs j hj).1 (hs j hj).2 z hz
  obtain ⟨K,hK,hn⟩ := include_family (hq i) A ha hc
  obtain ⟨a,ha'⟩ := Finset.card_pos.mp
    (lt_of_lt_of_le (show 0 < 2 by decide) (size (hf i) (hd i)))
  have hout : a ∉ K := by
    intro h
    have hl := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr h)
    rw [node_degree (hf i) (hd i) ha'] at hl
    exact hn ((hdiv i).trans hl)
  let V := K.toSubalgebra.toSubmodule
  obtain ⟨l,hl,h1⟩ := LinearMap.exists_extend_of_notMem (0 : V →ₗ[ℚ] ℚ)
    (show a ∉ V from hout) 1
  have hl' (z : ℂ) (hz : z ∈ K) : l z = 0 := DFunLike.congr_fun hl (⟨z,hz⟩ : V)
  exact ⟨l,hl' _ K.one_mem,fun j hj z hz => hl' z (hK (Set.mem_iUnion₂.mpr ⟨j,hj,hz⟩)),a,ha',h1⟩

theorem independent_prime_degrees (disc : DiscrepancyStatement)
    (p : ι → ℤ[X]) (hf : ∀ i, Irreducible (p i))
    (hp : ∀ i, (p i).natDegree.Prime) (hinj : Function.Injective (fun i => (p i).natDegree)) :
    AlgebraicIndependent PiField (fun i => bilateral (p i)) := by
  apply prime_separator disc hf (fun i => (hp i).two_le) _ hp (fun _ => dvd_refl _)
  intro i j hne hle z hz
  exact include_small (hp i) (hf j).ne_zero (lt_of_le_of_ne hle (fun e => hne (hinj e)))
    ((node_iff (hf j)).mp hz)

theorem even_prime_degrees (disc : DiscrepancyStatement)
    (g : ι → ℤ[X]) (hf : ∀ i, Irreducible ((g i).comp (X^2)))
    (hp : ∀ i, (g i).natDegree.Prime) (hinj : Function.Injective (fun i => (g i).natDegree)) :
    AlgebraicIndependent PiField (fun i => (S ((g i).comp (X^2)) : ℂ)) := by
  let p := fun i => (g i).comp (X^2)
  have hdg (i : ι) : (p i).natDegree = (g i).natDegree * 2 := by
    rw [show p i = (g i).comp (X^2) from rfl,natDegree_comp,natDegree_X_pow]
  have hd (i : ι) : 2 ≤ (p i).natDegree := by
    rw [hdg]; have := (hp i).two_le; omega
  have he (i : ι) (m : ℤ) : (p i).eval (0-m) = (p i).eval m := by simp [p,eval_comp]
  refine (interalgebraic_iff
    (fun i => reflection_over_pi disc (hf i) (hd i) 0 (he i))
    (fun i => reflected_depends (hf i) (hd i) 0 (he i))).mpr ?_
  apply prime_separator disc (p := p) hf hd _ hp (fun i => by rw [hdg]; exact dvd_mul_right _ _)
  intro i j hne hle z hz
  have hlt : (g j).natDegree < (g i).natDegree := lt_of_le_of_ne hle (fun e => hne (hinj e))
  have hg : g j ≠ 0 := fun e => (hp j).ne_zero (by simp [e])
  apply include_sqrt (hp i) (lt_of_le_of_lt (hp j).two_le hlt)
  apply include_small (hp i) hg hlt
  have h := (node_iff (hf j)).mp hz
  simpa [pq,map_comp,aeval_comp] using h

end MO311485
