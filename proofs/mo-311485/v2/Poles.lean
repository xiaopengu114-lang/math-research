import Quadratic

/-!
# Arithmetic of the poles

An affine relation b = r a + n between two roots propagates to a permutation
of all the roots by irreducibility. For r ≠ 1 its rational fixed point is not
a root. Multiplying the displacements from that point gives r^degree = 1.
-/

noncomputable section
namespace MO311485
open Complex Polynomial
variable {f : ℤ[X]} {a b : ℂ}

def pq (f : ℤ[X]) : ℚ[X] := f.map (Int.castRingHom ℚ)

theorem pq_irred (hf : Irreducible f) (hd : 2 ≤ f.natDegree) : Irreducible (pq f) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive (by omega))).mp hf

theorem node_iff (hf : Irreducible f) : a ∈ nodes f ↔ aeval a (pq f) = 0 := by
  have hn : pc f ≠ 0 := by
    exact (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hf.ne_zero
  unfold nodes
  rw [Multiset.mem_toFinset, mem_roots hn,IsRoot.def, ← eval_map_algebraMap,pq,map_map]
  rw [show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ by ext; simp]
  rfl

theorem node_alg (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (ha : a ∈ nodes f) :
    IsAlgebraic ℚ a :=
  ⟨pq f,(pq_irred hf hd).ne_zero,(node_iff hf).mp ha⟩

theorem node_not_rat (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (ha : a ∈ nodes f) : ¬ RationalValue a := by
  rintro ⟨r,rfl⟩
  have he := (node_iff hf).mp ha
  change aeval (algebraMap ℚ ℂ r) (pq f) = 0 at he
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at he
  apply (pq_irred hf hd).not_isRoot_of_natDegree_ne_one _ (x := r)
  · exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp he
  · unfold pq
    rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    omega

theorem weight_ne (ha : a ∈ nodes f) : weight f a ≠ 0 :=
  mul_ne_zero (inv_ne_zero (leadingCoeff_ne_zero.mpr
    (mem_roots'.mp (Multiset.mem_toFinset.mp ha)).1))
    (Lagrange.nodalWeight_ne_zero Function.injective_id.injOn ha)

theorem weight_mem (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (ha : a ∈ nodes f) : weight f a ∈ PiClosure := by
  refine PiClosure.mul_mem (PiClosure.inv_mem ?_) ?_
  · unfold pc
    rw [leadingCoeff_map_of_injective (Int.cast_injective (α := ℂ))]
    exact PiClosure.intCast_mem _
  · apply PiClosure.prod_mem
    intro z hz
    exact PiClosure.inv_mem (PiClosure.sub_mem (alg_mem (node_alg hf hd ha))
      (alg_mem (node_alg hf hd (Finset.mem_of_mem_erase hz))))

def affine (r : ℚ) (n : ℤ) (x : ℂ) : ℂ := r*x+n

theorem affine_inj {r : ℚ} (hr : r ≠ 0) (n : ℤ) : Function.Injective (affine r n) := by
  intro x y h
  unfold affine at h
  exact mul_left_cancel₀ (Rat.cast_ne_zero.mpr hr) (add_right_cancel h)

theorem permutes (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (ha : a ∈ nodes f) {r : ℚ} (hr : r ≠ 0) {n : ℤ}
    (hb : affine r n a ∈ nodes f) : (nodes f).image (affine r n) = nodes f := by
  let g : ℚ[X] := C r * X + C (n : ℚ)
  have he (x : ℂ) : aeval x ((pq f).comp g) = aeval (affine r n x) (pq f) := by
    rw [aeval_comp]
    simp [g,affine]
  have hm : pq f ∣ (pq f).comp g :=
    ((pq_irred hf hd).dvd_iff_aeval_eq_zero ((node_iff hf).mp ha)).mp
      (by rw [he]; exact (node_iff hf).mp hb)
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [node_iff hf,← he]
    exact ((pq_irred hf hd).dvd_iff_aeval_eq_zero ((node_iff hf).mp hx)).mpr hm
  · rw [Finset.card_image_of_injective _ (affine_inj hr n)]

theorem slope_pow (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {r : ℚ} (hr : r ≠ 0) {n : ℤ}
    (hp : (nodes f).image (affine r n) = nodes f) : r ^ (nodes f).card = 1 := by
  by_cases h : r = 1
  · simp [h]
  let c : ℚ := n / (1-r)
  have hc : ((c : ℂ) * (1-r)) = n := by
    have h1 : c * (1-r) = n := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))
    exact_mod_cast h1
  let d : ℂ → ℂ := fun z => z - c
  have hne : ∏ z ∈ nodes f, d z ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun z hz => ?_
    exact sub_ne_zero.mpr fun e => node_not_rat hf hd hz ⟨c,e.symm⟩
  have he : (∏ z ∈ nodes f, d z) = (r : ℂ) ^ (nodes f).card * ∏ z ∈ nodes f, d z := by
    calc
      _ = ∏ z ∈ (nodes f).image (affine r n), d z := by rw [hp]
      _ = ∏ z ∈ nodes f, (r:ℂ) * d z := by
        rw [Finset.prod_image (affine_inj hr n).injOn]
        refine Finset.prod_congr rfl fun x _ => ?_
        unfold affine d
        linear_combination -hc
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]
  have ht := mul_right_cancel₀ hne (he.symm.trans (one_mul _).symm)
  exact_mod_cast ht

theorem affine_weight (ha : a ∈ nodes f) {r : ℚ} (hr : r ≠ 0) {n : ℤ}
    (hp : (nodes f).image (affine r n) = nodes f) (h : r^(nodes f).card = 1) :
    weight f (affine r n a) = r * weight f a := by
  have hs : (nodes f).card = ((nodes f).erase a).card + 1 := by
    rw [Finset.card_erase_of_mem ha]
    have := Finset.card_pos.mpr (show (nodes f).Nonempty from ⟨_,ha⟩)
    omega
  have he : (r:ℂ)⁻¹ ^ ((nodes f).erase a).card = r := by
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ,← hs]
    exact_mod_cast h
  have him := Finset.image_erase (affine_inj hr n) (nodes f) a
  rw [hp] at him
  have hw : Lagrange.nodalWeight (nodes f) id (affine r n a) =
      r * Lagrange.nodalWeight (nodes f) id a := by
    unfold Lagrange.nodalWeight
    rw [← him,Finset.prod_image (affine_inj hr n).injOn]
    simp only [id_eq]
    calc
      _ = ∏ z ∈ (nodes f).erase a, (r:ℂ)⁻¹ * (a-z)⁻¹ := by
        refine Finset.prod_congr rfl fun z _ => ?_
        rw [← mul_inv]
        congr 1
        unfold affine
        ring
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,he]
  rw [weight,hw,weight,mul_left_comm]

theorem affine_cases (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (ha : a ∈ nodes f) {r : ℚ} {n : ℤ} (hb : affine r n a ∈ nodes f) :
    (r = 1 ∨ r = -1) ∧ weight f (affine r n a) = r * weight f a := by
  have hr : r ≠ 0 := by
    rintro rfl
    exact node_not_rat hf hd hb ⟨n,by simp [affine]⟩
  have hp := permutes hf hd ha hr hb
  have ht := slope_pow hf hd hr hp
  refine ⟨?_,affine_weight ha hr hp ht⟩
  have hcard := size hf hd
  have he : |r| ^ (nodes f).card = 1 := by rw [← abs_pow,ht,abs_one]
  exact (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp
    ((pow_eq_one_iff_of_nonneg (abs_nonneg _) (by omega)).mp he)

end MO311485

