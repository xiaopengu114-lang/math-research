import Consequences

/-!
# Algebraic independence across distinct quadratic square classes

For any distinguished index and any finite set of other indices we construct
a rational linear functional that separates their roots. The discrepancy
theorem supplies a derivation moving just the distinguished sum among those
under consideration. This excludes every finite polynomial relation.
-/

noncomputable section
namespace MO311485
open Polynomial Complex IntermediateField
abbrev AC := ↥(algebraicClosure ℚ ℂ)

theorem ac_not_rat {x : AC} {k : ℤ} (h : ¬ IsSquare k) (hx : x^2 = (k : AC)) :
    ¬ ∃ r : ℚ, (r : AC) = x := by
  rintro ⟨r,rfl⟩
  apply h
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨r, ?_⟩
  rw [sq] at hx
  exact_mod_cast hx.symm

variable {ι : Type} {d : ι → ℤ} {z : ι → AC}

theorem flip_square {x : AC} {k : ℤ} (h : ¬ IsSquare k) (hx : x^2 = (k : AC)) :
    ∃ σ : AC ≃ₐ[ℚ] AC, σ x = -x := by
  have he (y : AC) (hy : y^2 = (k : AC)) : aeval y (pq (quad k)) = 0 := by
    simp [pq,quad,hy]
  have hi := pq_irred (irr_quad h) (degree_quad _).ge
  apply minpoly.exists_algEquiv_of_root' (show IsAlgebraic ℚ x from ⟨_,hi.ne_zero,he x hx⟩)
  rw [← minpoly.eq_of_irreducible hi (he x hx),map_mul,he (-x) (by rwa [neg_sq]),zero_mul]

theorem flip_or_fix (σ : AC ≃ₐ[ℚ] AC) {x : AC} {k : ℤ} (hx : x^2 = (k : AC)) :
    σ x = x ∨ σ x = -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hx,map_intCast]

theorem separate (hn : ∀ i, ¬ IsSquare (d i))
    (hd : ∀ i j, i ≠ j → ¬ IsSquare (d i * d j))
    (hz : ∀ i, (z i)^2 = (d i : AC)) (i : ι)
    (s : Set ι) (hs : s.Finite) (hi : i ∉ s) :
    ∃ l : AC →ₗ[ℚ] ℚ, l 1 = 0 ∧ l (z i) = 1 ∧ ∀ j ∈ s, l (z j) = 0 := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    let p : Submodule ℚ AC := Submodule.span ℚ {(1:AC)}
    have h : z i ∉ p := by
      intro hm
      obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hm
      rw [Rat.smul_def,mul_one] at hr
      exact ac_not_rat (hn i) (hz i) ⟨r,hr⟩
    obtain ⟨l,hl,h1⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℚ) h 1
    exact ⟨l, DFunLike.congr_fun hl (⟨1,Submodule.subset_span (Set.mem_singleton _)⟩ : p), h1,by simp⟩
  | @insert j s _ _ ih =>
    have hij : i ≠ j := fun e => hi (e.symm ▸ Set.mem_insert j s)
    obtain ⟨l,h0,h1,hkill⟩ := ih (fun h => hi (Set.mem_insert_of_mem j h))
    have he : (z i*z j)^2 = ((d i*d j : ℤ) : AC) := by rw [mul_pow,hz,hz,Int.cast_mul]
    obtain ⟨σ,hσ⟩ := flip_square (hd i j hij) he
    rw [map_mul] at hσ
    have hne : z i ≠ 0 := fun h => ac_not_rat (hn i) (hz i) ⟨0,by simp [h]⟩
    have hk (k : ι) (h : k ∈ s) : l (σ (z k)) = 0 := by
      rcases flip_or_fix σ (hz k) with hk|hk <;> simp [hk,hkill k h]
    rcases flip_or_fix σ (hz i) with hfix|hflip
    · have hj : σ (z j) = -z j := by
        rw [hfix,← mul_neg] at hσ
        exact mul_left_cancel₀ hne hσ
      let m := (2:ℚ)⁻¹ • (l + l.comp σ.toLinearMap)
      refine ⟨m,?_,?_,?_⟩
      · simp [m,h0]
      · norm_num [m,hfix,h1]
      · intro k h
        rcases Set.mem_insert_iff.mp h with rfl|h
        · simp [m,hj]
        · simp [m,hkill k h,hk k h]
    · have hj : σ (z j) = z j := by
        rw [hflip,neg_mul,neg_inj] at hσ
        exact mul_left_cancel₀ hne hσ
      let m := (2:ℚ)⁻¹ • (l - l.comp σ.toLinearMap)
      refine ⟨m,?_,?_,?_⟩
      · simp [m]
      · norm_num [m,hflip,h1]
      · intro k h
        rcases Set.mem_insert_iff.mp h with rfl|h
        · simp [m,hj]
        · simp [m,hkill k h,hk k h]

variable {δ : Derivation ℚ ℂ ℂ}

def constants (δ : Derivation ℚ ℂ ℂ) : Subfield ℂ where
  carrier := {x | δ x = 0}
  zero_mem' := map_zero δ
  one_mem' := δ.map_one_eq_zero
  add_mem' := by
    intro a b (ha : δ a = 0) (hb : δ b = 0)
    show δ (a+b) = 0
    rw [map_add,ha,hb,add_zero]
  neg_mem' := by
    intro a (ha : δ a = 0)
    show δ (-a) = 0
    rw [map_neg,ha,neg_zero]
  mul_mem' := by
    intro a b (ha : δ a = 0) (hb : δ b = 0)
    show δ (a*b) = 0
    rw [Derivation.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
  inv_mem' := by
    intro a (ha : δ a = 0)
    show δ a⁻¹ = 0
    rw [Derivation.leibniz_inv,ha,smul_zero]

theorem quad_const_iff (hp : δ (Real.pi : ℂ) = 0)
    {a : ℂ} {k : ℤ} (hn : ¬ IsSquare k) (ha : a^2 = (k : ℂ)) :
    δ (S (quad k) : ℂ) = 0 ↔ δ (E a) = 0 := by
  let K := constants δ
  have hi : I ∈ K := kills_closure hp i_mem
  have hk : a ∈ K := kills_alg δ (nonsquare_root_alg ha)
  have hp' : (Real.pi : ℂ) ∈ K := hp
  constructor
  · intro hs
    by_contra h
    exact outside_field K hn ha hp' hi hk h hs
  · intro he
    have hE : E a ∈ K := he
    have h2 : (2:ℂ) ∈ K := by norm_num
    have hr : (R k : ℂ) ∈ K := by
      rw [R_cot hn ha,cot_pi_eq_exp_ratio]
      exact K.mul_mem (K.mul_mem hp' hk)
        (K.div_mem (K.add_mem hE K.one_mem) (K.mul_mem hi (K.sub_mem K.one_mem hE)))
    have k0 : k ≠ 0 := by
      rintro rfl
      exact hn ⟨0,by simp⟩
    have hm : (1-(R k : ℂ))/(2*k) ∈ K :=
      K.div_mem (K.sub_mem K.one_mem hr) (K.mul_mem h2 (K.intCast_mem _))
    unfold R at hm
    push_cast at hm
    rw [sub_sub_cancel, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num)
      (Int.cast_ne_zero.mpr k0))] at hm
    exact hm

theorem kills_adjoin (hp : δ (Real.pi : ℂ) = 0)
    {s : Set ℂ} (hs : ∀ a ∈ s, δ a = 0) {x : ℂ}
    (hx : IsAlgebraic (IntermediateField.adjoin PiField s) x) : δ x = 0 := by
  let L := IntermediateField.adjoin PiField s
  have hL {a : ℂ} (ha : a ∈ L) : δ a = 0 := by
    refine IntermediateField.adjoin_induction PiField (p := fun z _ => δ z = 0)
      hs ?_ ?_ ?_ ?_ ha
    · intro r
      exact kills_closure hp (PiClosure.algebraMap_mem r)
    · intro z w _ _ hz hw
      rw [map_add,hz,hw,add_zero]
    · intro z _ hz
      rw [Derivation.leibniz_inv,hz,smul_zero]
    · intro z w _ _ hz hw
      rw [Derivation.leibniz,hz,hw,smul_zero,smul_zero,add_zero]
  let dL : Derivation L ℂ ℂ := Derivation.mk'
    { toFun := fun x => δ x
      map_add' := fun a b => map_add δ a b
      map_smul' := by
        intro a b
        change δ ((a:ℂ)*b) = (a:ℂ) * δ b
        rw [Derivation.leibniz, hL a.property, smul_zero,add_zero,smul_eq_mul] }
    (fun a b => δ.leibniz a b)
  exact kills_alg dL hx

theorem independent_classes (disc : DiscrepancyStatement)
    (d : ι → ℤ) (hn : ∀ i, ¬ IsSquare (d i))
    (hd : ∀ i j, i ≠ j → ¬ IsSquare (d i * d j)) :
    AlgebraicIndependent PiField (fun i => (S (quad (d i)) : ℂ)) := by
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (d i : ℂ) (show 0 < 2 by decide)
  let w : ι → AC := fun i =>
    ⟨z i,mem_algebraicClosure_iff.mpr (nonsquare_root_alg (hz i))⟩
  have hw (i : ι) : w i ^ 2 = (d i : AC) := by
    apply (algebraicClosure ℚ ℂ).val.injective
    rw [map_pow,map_intCast]
    exact hz i
  apply algebraicIndependent_of_finite_type' (algebraMap PiField ℂ).injective
  intro s hs _ i hi
  obtain ⟨f,h0',h1',hk'⟩ := separate hn hd hw i s hs hi
  let p := (algebraicClosure ℚ ℂ).toSubalgebra.toSubmodule
  obtain ⟨l,hl⟩ := LinearMap.exists_extend (p := p) f
  have hl' (x : AC) : l (x : ℂ) = f x := DFunLike.congr_fun hl x
  have h0 : l 1 = 0 := (hl' 1).trans h0'
  have h1 : l (z i) = 1 := (hl' (w i)).trans h1'
  have hk (j : ι) (hj : j ∈ s) : l (z j) = 0 := (hl' (w j)).trans (hk' j hj)
  let m := l.comp (LinearMap.mulLeft ℚ tau⁻¹)
  have hm (a : ℂ) : m (tau*a) = l a := by
    change l (tau⁻¹*(tau*a)) = l a
    rw [inv_mul_cancel_left₀ tau_ne]
  have hmt : m tau = 0 := by simpa [h0] using hm 1
  obtain ⟨D,hp,hD⟩ := make_derivation disc m hmt
  have hE (j : ι) : D (E (z j)) = l (z j) • E (z j) := by
    rw [hD _ (nonsquare_root_alg (hz j)),hm]
  apply IntermediateField.transcendental_adjoin_iff.mp
  intro h
  have he := kills_adjoin hp (s := (fun j => (S (quad (d j)) : ℂ)) '' s)
    (fun _ ⟨j,hj,e⟩ => e ▸ (quad_const_iff hp (hn j) (hz j)).mpr
      (by rw [hE,hk j hj,zero_smul])) h
  have he' := (quad_const_iff hp (hn i) (hz i)).mp he
  rw [hE,h1,one_smul] at he'
  exact exp_ne_zero _ he'

theorem independent_squarefree (disc : DiscrepancyStatement) :
    AlgebraicIndependent PiField
      (fun k : {n : ℕ // Squarefree n ∧ n ≠ 1} => (S (quad (k.val : ℤ)) : ℂ)) := by
  apply independent_classes disc (fun k : {n : ℕ // Squarefree n ∧ n ≠ 1} => (k.val : ℤ))
  · intro k h
    have he : IsSquare (k.val * 1) := by rw [mul_one]; exact Int.isSquare_natCast_iff.mp h
    exact k.property.2 (associated_iff_eq.mp
      (k.property.1.associated_of_isSquare_mul squarefree_one he))
  · intro i j hij hs
    have he : IsSquare (i.val*j.val) := by
      apply Int.isSquare_natCast_iff.mp
      rw [Nat.cast_mul]
      exact hs
    exact hij (Subtype.ext (associated_iff_eq.mp
      (i.property.1.associated_of_isSquare_mul j.property.1 he)))

theorem independent_primes (disc : DiscrepancyStatement) :
    AlgebraicIndependent PiField (fun p : Nat.Primes => (S (quad (p.val : ℤ)) : ℂ)) := by
  let j : Nat.Primes → {n : ℕ // Squarefree n ∧ n ≠ 1} :=
    fun p => ⟨p.val,(Nat.prime_iff.mp p.property).squarefree,p.property.ne_one⟩
  have hi : Function.Injective j := by
    intro a b h
    have he : (j a).val = (j b).val := congrArg (fun k : {n : ℕ // Squarefree n ∧ n ≠ 1} => k.val) h
    exact Subtype.ext he
  exact (independent_squarefree disc).comp j hi

end MO311485

