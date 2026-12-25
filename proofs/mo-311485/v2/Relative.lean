import Orientations

/-! # Separating a new bilateral value by a rational linear functional -/

noncomputable section
namespace MO311485
open Polynomial Complex IntermediateField
variable {f : ℤ[X]} {ι : Type}

theorem constants_bilateral {δ : Derivation ℚ ℂ ℂ} (hp : δ (Real.pi : ℂ) = 0)
    (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (he : ∀ z ∈ nodes f, δ (E z) = 0) : δ (bilateral f) = 0 := by
  let C := constants δ
  change bilateral f ∈ C
  apply C.sum_mem
  intro z hz
  have h : E z ∈ C := he z hz
  apply C.mul_mem (kills_closure hp (weight_mem hf hd hz))
  apply C.mul_mem (C.neg_mem hp)
  rw [cot_pi_eq_exp_ratio]
  exact C.div_mem (C.add_mem h C.one_mem)
    (C.mul_mem (kills_closure hp i_mem) (C.sub_mem C.one_mem h))

theorem relative_bilateral (disc : DiscrepancyStatement)
    {p : ι → ℤ[X]} (hf : ∀ i, Irreducible (p i)) (hd : ∀ i, 2 ≤ (p i).natDegree)
    {s : Set ι} (i : ι) (l : ℂ →ₗ[ℚ] ℚ) (h0 : l 1 = 0)
    (hk : ∀ j ∈ s, ∀ z ∈ nodes (p j), l z = 0) {a : ℂ} (ha : a ∈ nodes (p i)) (h1 : l a = 1) :
    Transcendental (Algebra.adjoin PiField ((fun j => bilateral (p j)) '' s))
      (bilateral (p i)) := by
  let m := l.comp (LinearMap.mulLeft ℚ tau⁻¹)
  have hm (z : ℂ) : m (tau*z) = l z := by
    change l (tau⁻¹*(tau*z)) = l z
    rw [inv_mul_cancel_left₀ tau_ne]
  have hmt : m tau = 0 := by simpa only [mul_one,h0] using hm 1
  obtain ⟨δ,hp,hδ⟩ := make_derivation disc m hmt
  apply IntermediateField.transcendental_adjoin_iff.mp
  intro hs
  apply moves_bilateral (hf i) (hd i) ha ((hm a).trans h1) hp hδ
  apply kills_adjoin hp _ hs
  rintro _ ⟨j,hj,rfl⟩
  apply constants_bilateral hp (hf j) (hd j)
  intro z hz
  rw [hδ _ (node_alg (hf j) (hd j) hz),hm,hk j hj z hz,zero_smul]

/-- A sufficient condition using a linear functional separating a root from earlier roots. -/
theorem filtered_independence (disc : DiscrepancyStatement)
    {p : ι → ℤ[X]} (hf : ∀ i, Irreducible (p i)) (hd : ∀ i, 2 ≤ (p i).natDegree)
    (d : ι → ℕ) (h : ∀ (i : ι) (s : Finset ι), (∀ j ∈ s, j ≠ i ∧ d j ≤ d i) →
      ∃ l : ℂ →ₗ[ℚ] ℚ, l 1 = 0 ∧ (∀ j ∈ s, ∀ z ∈ nodes (p j), l z = 0) ∧
        ∃ a ∈ nodes (p i), l a = 1) :
    AlgebraicIndependent PiField (fun i => bilateral (p i)) := by
  classical
  let b := fun i => bilateral (p i)
  have hfin (t : Finset ι) : AlgebraicIndepOn PiField b (t : Set ι) := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      rcases t.eq_empty_or_nonempty with h0|ht
      · subst t
        rw [Finset.coe_empty]
        apply algebraicIndependent_empty_type_iff.mpr
        exact (algebraMap PiField ℂ).injective
      obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image t d ht
      have hi' := ih (t.erase i) (Finset.erase_ssubset hi)
      obtain ⟨l,h0,hK,a,ha,hn⟩ := h i (t.erase i) fun j hj =>
        ⟨(Finset.mem_erase.mp hj).1,hmax j (Finset.mem_erase.mp hj).2⟩
      have ht' := hi'.insert (i := i) (relative_bilateral disc hf hd (s := ↑(t.erase i)) i l h0 hK ha hn)
      rw [← Finset.coe_insert,Finset.insert_erase hi] at ht'
      exact ht'
  apply algebraicIndependent_of_finite_type
  intro s hs
  rw [← hs.coe_toFinset]
  exact hfin hs.toFinset

end MO311485
