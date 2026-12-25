import Classes

/-!
# Converse for equal square classes

The reverse implication is elementary and does not use a transcendence input.
If d e = m², choose square roots x and y with d y = m x. Their exponentials
satisfy E(y)^d = E(x)^m. This transfers algebraicity between the two sums.
-/

noncomputable section
namespace MO311485
open Complex IntermediateField

theorem quad_of_exp_mem (F : Subfield ℂ) {x : ℂ} {d : ℤ}
    (hd : ¬ IsSquare d) (hx : x^2 = (d : ℂ))
    (hp : (Real.pi : ℂ) ∈ F) (hi : I ∈ F) (hk : x ∈ F)
    (he : E x ∈ F) : (S (quad d) : ℂ) ∈ F := by
  have hr : (R d : ℂ) ∈ F := by
    rw [R_cot hd hx,cot_pi_eq_exp_ratio]
    exact F.mul_mem (F.mul_mem hp hk)
      (F.div_mem (F.add_mem he F.one_mem) (F.mul_mem hi (F.sub_mem F.one_mem he)))
  have d0 : d ≠ 0 := by
    rintro rfl
    exact hd ⟨0,by simp⟩
  have hm : (1-(R d : ℂ))/(2*d) ∈ F :=
    F.div_mem (F.sub_mem F.one_mem hr) (F.mul_mem (by norm_num) (F.intCast_mem _))
  unfold R at hm
  push_cast at hm
  rwa [sub_sub_cancel, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num)
    (Int.cast_ne_zero.mpr d0))] at hm

theorem same_class {d e : ℤ} (hd : ¬ IsSquare d) (he : ¬ IsSquare e)
    (hde : IsSquare (d*e)) (K : IntermediateField PiField ℂ)
    (hs : (S (quad d) : ℂ) ∈ K) : IsAlgebraic K (S (quad e) : ℂ) := by
  obtain ⟨m,hm⟩ := hde
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (d:ℂ) (show 0 < 2 by decide)
  have hx0 : x ≠ 0 := fun h => nonsquare_root_irr hd hx ⟨0,by simp [h]⟩
  let y : ℂ := m/x
  have hy : y^2 = (e:ℂ) := by
    unfold y
    rw [div_pow,div_eq_iff (pow_ne_zero _ hx0),hx,mul_comm,sq]
    exact_mod_cast hm.symm
  let F := algebraicClosure K ℂ
  have hpi : (Real.pi : ℂ) ∈ F := by
    let p : PiField := ⟨_,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    exact F.algebraMap_mem ⟨_,K.algebraMap_mem p⟩
  have hi : I ∈ F := mem_algebraicClosure_iff.mpr
    ((mem_algebraicClosure_iff.mp i_mem).tower_top K)
  have hax : x ∈ F := mem_algebraicClosure_iff.mpr ((nonsquare_root_alg hx).tower_top K)
  have hay : y ∈ F := mem_algebraicClosure_iff.mpr ((nonsquare_root_alg hy).tower_top K)
  have hex : E x ∈ F := by
    by_contra h
    exact outside_field F.toSubfield hd hx hpi hi hax h (F.algebraMap_mem ⟨_,hs⟩)
  have hp : E y ^ d = E x ^ m := by
    unfold E
    rw [← exp_int_mul,← exp_int_mul,← hx]
    unfold y
    congr 1
    field_simp
  have hpow : E y ^ d ∈ F := hp.symm ▸ F.toSubfield.zpow_mem hex m
  have hn : E y ^ d.natAbs ∈ F := by
    rw [← zpow_natCast,Int.natCast_natAbs]
    rcases abs_choice d with h|h
    · rwa [h]
    · rw [h,zpow_neg]
      exact F.inv_mem hpow
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd ⟨0,by simp⟩
  have hey : E y ∈ F := mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (Int.natAbs_pos.mpr hd0) (mem_algebraicClosure_iff.mp hn))
  exact mem_algebraicClosure_iff.mp (show (S (quad e) : ℂ) ∈ F from
    quad_of_exp_mem F.toSubfield he hy hpi hi hay hey)

theorem classes_iff (disc : DiscrepancyStatement)
    {ι : Type} (d : ι → ℤ) (hn : ∀ i, ¬ IsSquare (d i)) :
    AlgebraicIndependent PiField (fun i => (S (quad (d i)) : ℂ)) ↔
      ∀ i j, i ≠ j → ¬ IsSquare (d i * d j) := by
  refine ⟨fun h i j hij hsq => ?_,independent_classes disc d hn⟩
  have ht := h.transcendental_adjoin (s := {i}) (i := j)
    (show j ∉ ({i} : Set ι) from fun he => hij (Set.mem_singleton_iff.mp he).symm)
  apply IntermediateField.transcendental_adjoin_iff.mpr ht
  apply same_class (hn i) (hn j) hsq
  exact IntermediateField.subset_adjoin _ _ ⟨i,Set.mem_singleton _,rfl⟩

theorem pi_by_discrepancy (disc : DiscrepancyStatement) :
    Transcendental ℚ (Real.pi : ℂ) := by
  obtain ⟨δ,hδ⟩ := disc (AddMonoidHom.id ℂ)
  have ht := hδ tau
  change δ tau - δ (exp tau) / exp tau = tau at ht
  rw [show exp tau = 1 from exp_two_pi_mul_I,δ.map_one_eq_zero,zero_div,sub_zero] at ht
  intro hp
  have hi : IsAlgebraic ℚ I := by
    apply IsAlgebraic.of_pow (show 0 < 2 by decide)
    rw [I_sq]
    exact (isAlgebraic_one).neg
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by exact_mod_cast (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
  have ha : IsAlgebraic ℚ tau := (h2.mul hp).mul hi
  exact tau_ne (ht.symm.trans (kills_alg δ ha))

theorem joint_with_pi (disc : DiscrepancyStatement) {ι : Type} {x : ι → ℂ}
    (h : AlgebraicIndependent PiField x) :
    AlgebraicIndependent ℚ (Sum.elim x (fun _ : Unit => (Real.pi : ℂ))) := by
  have hpi : AlgebraicIndependent ℚ (fun _ : Unit => (Real.pi : ℂ)) :=
    algebraicIndependent_unique_type_iff.mpr (pi_by_discrepancy disc)
  apply hpi.sumElim_of_tower _ h
  rintro _ ⟨_,rfl⟩
  exact ⟨⟨_,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩,rfl⟩

end MO311485

