import Signs
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-! # The full array of squarefree radicands and even exponents -/

noncomputable section
namespace MO311485.Radical
open Polynomial Complex

theorem eisenstein {d p : ℤ} {n : ℕ} (hn : 0 < n) (hp : Prime p)
    (hd : p ∣ d) (hnd : ¬ p^2 ∣ d) : Irreducible (binom n d) := by
  have hn' : 2*n ≠ 0 := by omega
  have hm : (binom n d).Monic := monic_X_pow_sub_C d hn'
  apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
  · rw [hm.leadingCoeff,Ideal.mem_span_singleton]
    exact hp.not_dvd_one
  · intro j hj
    rw [coe_lt_degree,binom_degree] at hj
    rw [binom,coeff_sub,coeff_X_pow,ite_eq_right hj.ne,coeff_C,Ideal.mem_span_singleton]
    split <;> simp [hd]
  · rw [← natDegree_pos_iff_degree_pos,binom_degree]
    omega
  · rw [binom,coeff_sub,coeff_X_pow,ite_eq_right (Ne.symm hn'),coeff_C_zero,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton,zero_sub,dvd_neg]
    exact hnd
  · exact hm.isPrimitive

abbrev Param := {d : ℕ // Squarefree d ∧ d ≠ 1}
abbrev Label := Param × Bool
abbrev Index := {n : ℕ // 0 < n} × Label

theorem positive (p : Param) : 0 < (p.val : ℤ) := by
  exact_mod_cast Nat.pos_of_ne_zero p.property.1.ne_zero

theorem unique_factor {p q : Param} (h : ¬ p.val ∣ q.val) :
    ∃ r : ℤ, Prime r ∧ r ∣ (p.val : ℤ) ∧ ¬ r ∣ (q.val : ℤ) := by
  by_contra hc
  apply h
  have hsub : p.val.primeFactors ⊆ q.val.primeFactors := by
    intro r hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.mem_primeFactors.mpr ⟨hp,?_,q.property.1.ne_zero⟩
    by_contra hh
    exact hc ⟨r,Nat.prime_iff_prime_int.mp hp,by exact_mod_cast hd,by exact_mod_cast hh⟩
  have hu := (Nat.prod_primeFactors_dvd_iff q.property.1.ne_zero).mpr hsub
  rwa [Nat.prod_primeFactors_of_squarefree p.property.1] at hu

/-- Orient the comparison towards the radicand with a distinguishing prime. -/
theorem oriented {a b : AC} {n : ℕ} {p q : Param} (hn : 1 < n)
    (hne : ¬ p.val ∣ q.val)
    (ha : a^(2*n) = (p.val : AC)) (hk : kappa a = a) (ha0 : a ≠ 0)
    (hb : b^(2*n) = (q.val : AC)) (hbk : kappa b = b) (hb0 : b ≠ 0) :
    Distinguish a b := by
  have hn' : 0 < n := by omega
  obtain ⟨r,hr,hrp,hrq⟩ := unique_factor (p := p) (q := q) hne
  let d : ℤ := (p.val : ℤ)*(q.val : ℤ)^(2*n-1)
  have hf : Irreducible (binom n d) := by
    apply eisenstein hn' hr (dvd_mul_of_dvd_left hrp _)
    intro h
    rw [sq] at h
    have hs : Squarefree (p.val : ℤ) := Int.squarefree_natCast.mpr p.property.1
    exact hrq (hr.dvd_of_dvd_pow (hs.dvd_of_squarefree_of_mul_dvd_mul_right h))
  have ha' : a^(2*n) = ((p.val : ℤ) : AC) := by simpa using ha
  have hb' : b^(2*n) = ((q.val : ℤ) : AC) := by simpa using hb
  let z := a*b^(2*n-1)
  have hz : z^(2*n) = (d : AC) := by
    unfold z d
    rw [mul_pow,ha',← pow_mul,mul_comm (2*n-1),pow_mul,hb',Int.cast_mul,Int.cast_pow]
  have hzk : kappa z = z := by unfold z; rw [map_mul,map_pow,hk,hbk]
  have hz0 : z ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ hb0)
  obtain ⟨σ,w,hw,_,ht⟩ := full_multiplier hn' hf hz hzk hz0
  obtain ⟨u,hu,_,hu'⟩ := small_multiplier σ hn' ha' ha0
  obtain ⟨v,hv,_,hv'⟩ := small_multiplier σ hn' hb' hb0
  refine ⟨σ,u,v,hu,hv,fun ρ => comm_mu ρ hu' hn'.ne',fun ρ => comm_mu ρ hv' hn'.ne',?_⟩
  intro heq
  have hfix : comm σ z = z := by
    unfold z
    rw [map_mul,hu,heq,map_pow,hv,mul_pow,mul_mul_mul_comm,← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ 2*n),mul_comm 2 n,pow_mul,hv',one_pow,one_mul]
  have h1 : w = 1 := mul_right_cancel₀ hz0 (by rw [one_mul,← hw,hfix])
  exact hn.not_ge (Nat.le_of_dvd (by decide : 0 < 1) (ht 1 (by simp [h1])))

theorem same_exponent {a x : AC} {n : ℕ} {p q : Param} {e : ℤ} (hn : 1 < n)
    (hne : q ≠ p) (ha : a^(2*n) = ((p.val : ℤ) : AC))
    (hk : kappa a = a) (ha0 : a ≠ 0) (he : e = (q.val : ℤ) ∨ e = -(q.val : ℤ))
    (hx : x^(2*n) = (e : AC)) :
    Distinguish a x := by
  have hn' : 0 < n := by omega
  obtain ⟨b,hb,hbk,hb0⟩ := real_root hn' (positive q)
  have ha' : a^(2*n) = (p.val : AC) := by simpa using ha
  have hb' : b^(2*n) = (q.val : AC) := by simpa using hb
  have hd : Distinguish a b := by
    by_cases h : p.val ∣ q.val
    · have h' : ¬ q.val ∣ p.val := fun hq => hne (Subtype.ext (Nat.dvd_antisymm hq h))
      obtain ⟨σ,u,v,hu,hv,hfu,hfv,huv⟩ := oriented (p := q) (q := p) hn h' hb' hbk hb0 ha' hk ha0
      exact ⟨σ,v,u,hv,hu,hfv,hfu,huv.symm⟩
    exact oriented (p := p) (q := q) hn h ha' hk ha0 hb' hbk hb0
  obtain ⟨σ,u,v,hu,hv,hfu,hfv,huv⟩ := hd
  refine ⟨σ,u,v,hu,?_,hfu,hfv,huv⟩
  have htx : (x/b)^(2*n*2) = 1 := by
    have hc : ((q.val : ℤ) : AC) ≠ 0 := Int.cast_ne_zero.mpr (positive q).ne'
    rw [pow_mul,div_pow,hx,hb,div_pow]
    rcases he with he|he
    · rw [he,div_self (pow_ne_zero _ hc)]
    · rw [he,Int.cast_neg,neg_sq,div_self (pow_ne_zero _ hc)]
  have hr := comm_mu σ htx (by omega)
  rw [map_div₀,hv,div_eq_div_iff (hv ▸ (_root_.map_ne_zero (comm σ)).mpr hb0) hb0] at hr
  apply mul_right_cancel₀ hb0
  rw [hr]
  ring

/-- True selects k^(2n) - p, false selects k^(2n) + p. -/
def signed (j : Label) : ℤ := if j.2 then (j.1.val : ℤ) else -(j.1.val : ℤ)
def polynomial (i : Index) : ℤ[X] := binom i.1.val (signed i.2)

theorem signed_abs (p : Label) : (signed p).natAbs = p.1.val := by
  unfold signed
  split <;> simp

theorem signed_ne (p : Label) : signed p ≠ 0 := by
  intro h
  exact p.1.property.1.ne_zero (by rw [← signed_abs p,h]; rfl)

theorem signed_nonsquare (p : Label) : ¬ IsSquare (signed p) := by
  rintro ⟨x,hx⟩
  have h : IsSquare (p.1.val * 1) := by
    refine ⟨x.natAbs,?_⟩
    rw [mul_one,← signed_abs p,hx,Int.natAbs_mul]
  exact p.1.property.2 (associated_iff_eq.mp
    (p.1.property.1.associated_of_isSquare_mul squarefree_one h))

theorem signed_irred {n : ℕ} (hn : 0 < n) (p : Label) : Irreducible (binom n (signed p)) := by
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd p.1.property.2
  have hs : Squarefree (signed p) := Int.squarefree_natAbs.mp (by rw [signed_abs]; exact p.1.property.1)
  apply eisenstein hn (Nat.prime_iff_prime_int.mp hr) _ (Int.squarefree_iff_prime_sq_not_dvd.mp hs r hr)
  have hr' : (r : ℤ) ∣ (p.1.val : ℤ) := by exact_mod_cast hd
  unfold signed
  split <;> simp [hr']

theorem different (p q : Label) (hne : p ≠ q) : ¬IsSquare (signed p * signed q) := by
  rintro ⟨m,hm⟩
  have ht : IsSquare (p.1.val * q.1.val) := by
    refine ⟨m.natAbs,?_⟩
    rw [← signed_abs p,← signed_abs q,← Int.natAbs_mul,hm,Int.natAbs_mul]
  have he : p.1 = q.1 := Subtype.ext (associated_iff_eq.mp
    (p.1.property.1.associated_of_isSquare_mul q.1.property.1 ht))
  have hpos : 0 < (p.1.val : ℤ) := positive p.1
  have hnn : 0 ≤ signed p * signed q := hm.symm ▸ mul_self_nonneg m
  apply hne
  apply Prod.ext he
  unfold signed at hnn
  rw [← he] at hnn
  cases hp : p.2 <;> cases hq : q.2 <;> try rfl
  all_goals simp [hp,hq] at hnn; nlinarith

theorem irred (i : Index) : Irreducible (polynomial i) :=
  signed_irred i.1.property i.2

theorem large (i : Index) : 2 ≤ (polynomial i).natDegree := by
  rw [polynomial,binom_degree]
  have := i.1.property
  omega

theorem root_iff (i : Index) (x : AC) :
    (x : ℂ) ∈ nodes (polynomial i) ↔ x^(2*i.1.val) = (signed i.2 : AC) := by
  rw [polynomial,binom_node (irred i)]
  constructor
  · intro h
    apply inclusionAC.injective
    rw [map_pow,map_intCast]
    exact h
  · intro h
    have he := congrArg inclusionAC h
    rw [map_pow,map_intCast] at he
    exact he

theorem root_ne (i : Index) {x : AC} (hx : (x : ℂ) ∈ nodes (polynomial i)) : x ≠ 0 := by
  intro h
  apply node_not_rat (irred i) (large i) hx
  exact ⟨0,by simp [h]⟩

def target (i : Index) (s : Finset Index) : Prop :=
  ∃ l : ℂ →ₗ[ℚ] ℚ, l 1 = 0 ∧ (∀ j ∈ s, ∀ z ∈ nodes (polynomial j), l z = 0) ∧
      ∃ a ∈ nodes (polynomial i), l a = 1

theorem first_row (i : Index) (s : Finset Index)
    (hs : ∀ j ∈ s, j ≠ i ∧ j.1.val ≤ i.1.val) (hi : i.1.val = 1) : target i s := by
  have hn (p : Label) : ¬ IsSquare (signed p) := signed_nonsquare p
  have hroot (p : Label) : ∃ x : AC, x^2 = (signed p : AC) := by
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (signed p : ℂ) (show 0 < 2 by decide)
    refine ⟨⟨x,mem_algebraicClosure_iff.mpr (nonsquare_root_alg hx)⟩,?_⟩
    apply inclusionAC.injective
    rw [map_pow,map_intCast]
    exact hx
  choose a ha using hroot
  have hj (j : Index) (h : j ∈ s) : j.1.val = 1 :=
    le_antisymm ((hs j h).2.trans hi.le) j.1.property
  let t : Set Label := Prod.snd '' (s : Set Index)
  have hit : i.2 ∉ t := by
    rintro ⟨j,hj',he⟩
    exact (hs j hj').1 (Prod.ext (Subtype.ext ((hj j hj').trans hi.symm)) he)
  obtain ⟨l,hl,h1,h0⟩ := separate hn different ha i.2 t (s.finite_toSet.image _) hit
  let W := (algebraicClosure ℚ ℂ).toSubalgebra.toSubmodule
  obtain ⟨m,hm⟩ := LinearMap.exists_extend (p := W) l
  have hm' (x : AC) : m (x : ℂ) = l x := DFunLike.congr_fun hm x
  refine ⟨m,(hm' 1).trans hl,?_,a i.2,(root_iff i _).mpr ?_,(hm' _).trans h1⟩
  · intro j hj' z hz
    let x : AC := ⟨z,mem_algebraicClosure_iff.mpr (node_alg (irred j) (large j) hz)⟩
    have hx := (root_iff j x).mp hz
    rw [hj j hj',mul_one,← show a j.2 ^ 2 = (signed j.2 : AC) from ha j.2] at hx
    have he := h0 j.2 ⟨j,hj',rfl⟩
    change m (x : ℂ) = 0
    rw [hm']
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h|h <;> simp [h,he]
  · rw [hi,mul_one]
    exact ha _

theorem higher_rows (i : Index) (s : Finset Index)
    (hs : ∀ j ∈ s, j ≠ i ∧ j.1.val ≤ i.1.val) (hi : 1 < i.1.val) : target i s := by
  have hp0 := positive i.2.1
  obtain ⟨a,ha,hk,ha0⟩ := real_root i.1.property hp0
  let t := {j ∈ (s : Set Index) | j.1 ≠ i.1 ∨ j.2.1 ≠ i.2.1}
  let Y := ⋃ j ∈ t, (nodes (polynomial j) : Set ℂ)
  let U : Set AC := insert 1 (inclusionAC ⁻¹' Y)
  have hY : Y.Finite := (s.finite_toSet.subset (show t ⊆ s from fun _ h => h.1)).biUnion
    (fun j _ => (nodes (polynomial j)).finite_toSet)
  have hU : U.Finite := (hY.preimage inclusionAC.injective.injOn).insert _
  have hr : ∀ x ∈ U, RadicalValue x := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hy
    · exact ⟨1,by decide,1,by simp,one_ne_zero⟩
    obtain ⟨j,_,hj⟩ := Set.mem_iUnion₂.mp (show (x : ℂ) ∈ Y from hy)
    exact ⟨_,j.1.property,_,(root_iff j x).mp hj,root_ne j hj⟩
  have hf : Irreducible (binom i.1.val (i.2.1.val : ℤ)) :=
    signed_irred i.1.property (i.2.1,true)
  have hd : ∀ x ∈ U, Distinguish a x := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hy
    · exact lower (e := 1) (by decide) hi hf ha hk ha0 (by simp) one_ne_zero
    obtain ⟨j,hj,hz⟩ := Set.mem_iUnion₂.mp (show (x : ℂ) ∈ Y from hy)
    have hx' := (root_iff j x).mp hz
    have hx0 := root_ne j hz
    rcases lt_or_eq_of_le (hs j hj.1).2 with hlt|he
    · exact lower j.1.property hlt hf ha hk ha0 hx' hx0
    rw [he] at hx'
    have hne : j.2.1 ≠ i.2.1 := hj.2.resolve_left (not_not.mpr (Subtype.ext he))
    have hd' : signed j.2 = (j.2.1.val : ℤ) ∨ signed j.2 = -(j.2.1.val : ℤ) := by
      unfold signed
      split <;> simp
    exact same_exponent hi hne ha hk ha0 hd' hx'
  obtain ⟨v,hv,hv0,hva⟩ := signed_root i.1.property ha i.2.2
  obtain ⟨l,hl,hz,ho⟩ := signed_functional ha0 U hU hr hd i.1.property hv hv0
  refine ⟨l,hz 1 (Set.mem_insert _ _),?_,(v*a : AC),(root_iff i _).mpr hva,hl⟩
  intro j hj z h
  let x : AC := ⟨z,mem_algebraicClosure_iff.mpr (node_alg (irred j) (large j) h)⟩
  by_cases ht : j ∈ t
  · exact hz x (Set.mem_insert_of_mem _ (show z ∈ Y from Set.mem_iUnion₂.mpr ⟨j,ht,h⟩))
  have h1 : j.1 = i.1 := by_contra fun hn => ht ⟨hj,.inl hn⟩
  have h2 : j.2.1 = i.2.1 := by_contra fun hn => ht ⟨hj,.inr hn⟩
  have h3 : j.2.2 ≠ i.2.2 := fun he => (hs j hj).1 (Prod.ext h1 (Prod.ext h2 he))
  have hsign : signed j.2 = -signed i.2 := by
    unfold signed
    rw [h2]
    cases hj' : j.2.2 <;> cases hi' : i.2.2 <;> simp_all only [Bool.false_eq_true,ite_true,
      ite_false,neg_neg,ne_eq,not_true_eq_false]
  apply ho x
  have hx := (root_iff j x).mp h
  rw [h1,hsign,Int.cast_neg] at hx
  change (v*a)^(2*i.1.val) = (signed i.2 : AC) at hva
  rw [div_pow,hx,hva,neg_div,div_self (Int.cast_ne_zero.mpr (signed_ne i.2))]

theorem signed_squarefree_array (disc : DiscrepancyStatement) :
    AlgebraicIndependent PiField (fun i => (S (polynomial i) : ℂ)) := by
  have h (i : Index) (m : ℤ) : (polynomial i).eval (0-m) = (polynomial i).eval m := by
    simp [polynomial,binom,pow_mul]
  refine (interalgebraic_iff
    (fun i => reflection_over_pi disc (irred i) (large i) 0 (h i))
    (fun i => reflected_depends (irred i) (large i) 0 (h i))).mpr ?_
  apply filtered_independence disc irred large (fun i => i.1.val)
  intro i s hs
  rcases lt_or_eq_of_le (show 1 ≤ i.1.val from i.1.property) with hi|hi
  · exact higher_rows i s hs hi
  · exact first_row i s hs hi.symm

end MO311485.Radical
