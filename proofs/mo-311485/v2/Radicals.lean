import Relative
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A Galois commutator separates all smaller even exponents

A commutator of complex conjugation with a conjugate of complex
conjugation fixes roots of unity and square roots of rationals.
We choose it so that on the distinguished real radical of degree 2n
its multiplier has exact order n. All radicals of smaller even degree
have multipliers of smaller order.
-/

noncomputable section
namespace MO311485.Radical
open Polynomial Complex
open scoped ComplexConjugate
abbrev Aut := AC ≃ₐ[ℚ] AC
abbrev inclusionAC := (algebraicClosure ℚ ℂ).val
def kappa : Aut := ((RCLike.conjAe (K := ℂ)).restrictScalars ℚ).restrictNormal AC

theorem cast_kappa (x : AC) : (kappa x : ℂ) = conj (x : ℂ) :=
  AlgEquiv.restrictNormal_apply (algebraicClosure ℚ ℂ)
    ((RCLike.conjAe (K := ℂ)).restrictScalars ℚ) x

theorem inv_kappa {x : AC} {n : ℕ} (h : x^n = 1) (hn : n ≠ 0) : kappa x = x⁻¹ := by
  apply inclusionAC.injective
  rw [map_inv₀]
  change (kappa x : ℂ) = (x : ℂ)⁻¹
  rw [cast_kappa]
  exact (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one
    (by change inclusionAC x ^ n = 1; rw [← map_pow,h,map_one]) hn)).symm

def comm (σ : Aut) : Aut := ((kappa.trans σ).trans kappa).trans σ.symm

theorem comm_apply (σ : Aut) (x : AC) : σ (comm σ x) = kappa (σ (kappa x)) :=
  σ.apply_symm_apply _

theorem comm_mu (σ : Aut) {x : AC} {n : ℕ} (h : x^n = 1) (hn : n ≠ 0) :
    comm σ x = x := by
  apply σ.injective
  rw [comm_apply,inv_kappa h hn,map_inv₀,map_inv₀,
    inv_kappa (x := σ x) (n := n) (by rw [← map_pow,h,map_one]) hn,inv_inv]

theorem comm_sqrt (σ : Aut) {x : AC} {d : ℤ} (h : x^2 = (d : AC)) : comm σ x = x := by
  apply σ.injective
  rw [comm_apply]
  rcases flip_or_fix σ h with hs|hs <;>
    rcases flip_or_fix kappa h with ht|ht <;> simp [hs,ht]

/-- The multiplier attached to any nonzero radical of even degree. -/
theorem small_multiplier (σ : Aut) {x : AC} {d : ℤ} {n : ℕ} (hn : 0 < n)
    (hx : x^(2*n) = (d : AC)) (hx0 : x ≠ 0) :
    ∃ v : AC, comm σ x = v*x ∧ comm σ v = v ∧ v^n = 1 := by
  let v := comm σ x / x
  have hu : v^n = 1 := by
    have hs : (x^n)^2 = (d : AC) := by rw [← pow_mul,mul_comm n,hx]
    unfold v
    rw [div_pow,← map_pow,comm_sqrt σ hs,div_self (pow_ne_zero n hx0)]
  exact ⟨v, (div_mul_cancel₀ _ hx0).symm,comm_mu σ hu hn.ne',hu⟩

theorem primitiveAC {n : ℕ} (hn : n ≠ 0) : ∃ w : AC, IsPrimitiveRoot w n := by
  let x := exp (2 * Real.pi * I / n)
  have hx := Complex.isPrimitiveRoot_exp n hn
  have ha : IsAlgebraic ℚ x := IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn)
    (by rw [show x^n = 1 from hx.pow_eq_one]; exact isAlgebraic_one)
  let w : AC := ⟨x,mem_algebraicClosure_iff.mpr ha⟩
  exact ⟨w,(show IsPrimitiveRoot (inclusionAC w) n from hx).of_map_of_injective
    inclusionAC.injective⟩

def binom (n : ℕ) (d : ℤ) : ℤ[X] := X^(2*n) - C d

theorem binom_degree (n : ℕ) (d : ℤ) : (binom n d).natDegree = 2*n :=
  natDegree_X_pow_sub_C

theorem binom_node {n : ℕ} {d : ℤ} (hf : Irreducible (binom n d)) {z : ℂ} :
    z ∈ nodes (binom n d) ↔ z^(2*n) = (d : ℂ) := by
  rw [node_iff hf]
  simp [pq,binom,sub_eq_zero]

theorem real_root {n : ℕ} (hn : 0 < n) {d : ℤ} (hd : 0 < d) :
    ∃ a : AC, a^(2*n) = (d : AC) ∧ kappa a = a ∧ a ≠ 0 := by
  have h : 2*n ≠ 0 := by omega
  let r := (d : ℝ) ^ (((2*n : ℕ) : ℝ)⁻¹)
  have hr : (r : ℂ)^(2*n) = (d : ℂ) := by
    rw [← ofReal_pow,show r^(2*n) = (d : ℝ) from
      Real.rpow_inv_natCast_pow (by exact_mod_cast hd.le) h,ofReal_intCast]
  have ha : IsAlgebraic ℚ (r : ℂ) := IsAlgebraic.of_pow (Nat.pos_of_ne_zero h)
    (by rw [hr]; exact isAlgebraic_intCast d)
  let a : AC := ⟨r,mem_algebraicClosure_iff.mpr ha⟩
  have he : a^(2*n) = (d : AC) := by
    apply inclusionAC.injective
    rw [map_pow,map_intCast]
    exact hr
  refine ⟨a,he,?_,fun h0 => ?_⟩
  · apply inclusionAC.injective
    exact (cast_kappa a).trans (conj_ofReal r)
  · rw [h0,zero_pow h] at he
    exact Int.cast_ne_zero.mpr hd.ne' he.symm

theorem rotate {a w : AC} {n : ℕ} {d : ℤ} (hn : 0 < n)
    (hf : Irreducible (binom n d)) (ha : a^(2*n) = (d : AC)) (hw : IsPrimitiveRoot w (2*n)) :
    ∃ σ : Aut, σ a = w*a := by
  have hi := pq_irred hf (by rw [binom_degree]; omega)
  have he (x : AC) (hx : x^(2*n) = (d : AC)) : aeval x (pq (binom n d)) = 0 := by
    simp [pq,binom,hx]
  apply minpoly.exists_algEquiv_of_root' (show IsAlgebraic ℚ a from ⟨_,hi.ne_zero,he a ha⟩)
  rw [← minpoly.eq_of_irreducible hi (he a ha),map_mul,
    he (w*a) (by rw [mul_pow,hw.pow_eq_one,one_mul,ha]),zero_mul]

/-- Every multiplier is fixed by every commutator under consideration. -/
def Fixed (v : AC) : Prop := ∀ σ : Aut, comm σ v = v
def RadicalValue (x : AC) : Prop := ∃ n : ℕ, 0 < n ∧ ∃ d : ℤ, x^(2*n) = (d : AC) ∧ x ≠ 0

theorem multiplier (σ : Aut) {x : AC} (hx : RadicalValue x) :
    ∃ v : AC, comm σ x = v*x ∧ Fixed v := by
  obtain ⟨n,hn,d,hd,h0⟩ := hx
  obtain ⟨v,hv,_,he⟩ := small_multiplier σ hn hd h0
  exact ⟨v,hv,fun ρ => comm_mu ρ he hn.ne'⟩

theorem full_multiplier {a : AC} {n : ℕ} {d : ℤ} (hn : 0 < n)
    (hf : Irreducible (binom n d)) (ha : a^(2*n) = (d : AC)) (hk : kappa a = a)
    (ha0 : a ≠ 0) :
    ∃ (σ : Aut) (u : AC), comm σ a = u*a ∧ Fixed u ∧ ∀ m : ℕ, u^m = 1 → n ∣ m := by
  have hn' : 2*n ≠ 0 := by omega
  obtain ⟨w,hw⟩ := primitiveAC hn'
  obtain ⟨σ,hs⟩ := rotate hn hf ha hw
  obtain ⟨u,hu,_,ht⟩ := small_multiplier σ hn ha ha0
  refine ⟨σ,u,hu,fun ρ => comm_mu ρ ht hn.ne',?_⟩
  have he := comm_apply σ a
  rw [hu,map_mul,hk,hs,map_mul,inv_kappa hw.pow_eq_one hn',hk,← mul_assoc] at he
  have he' : σ u * w = w⁻¹ := mul_right_cancel₀ ha0 he
  intro m hm
  apply (Nat.mul_dvd_mul_iff_left (show 0 < 2 by decide)).mp
  apply hw.dvd_of_pow_eq_one
  have h := congrArg (fun z : AC => z^m) he'
  change (σ u * w)^m = (w⁻¹)^m at h
  rw [mul_pow,← map_pow,hm,map_one,one_mul,inv_pow] at h
  rw [mul_comm 2 m,pow_mul,sq]
  exact (congrArg (fun b : AC => b * w^m) h).trans (inv_mul_cancel₀ (pow_ne_zero m (hw.ne_zero hn')))

def Distinguish (a x : AC) : Prop :=
  ∃ (σ : Aut) (u v : AC), comm σ a = u*a ∧ comm σ x = v*x ∧ Fixed u ∧ Fixed v ∧ u ≠ v

theorem lower {a x : AC} {n m : ℕ} {d e : ℤ} (hm : 0 < m) (hlt : m < n)
    (hf : Irreducible (binom n d)) (ha : a^(2*n) = (d : AC)) (hk : kappa a = a)
    (ha0 : a ≠ 0) (hx : x^(2*m) = (e : AC)) (hx0 : x ≠ 0) :
    Distinguish a x := by
  obtain ⟨σ,u,hu,hf',ht⟩ := full_multiplier (hm.trans hlt) hf ha hk ha0
  obtain ⟨v,hv,_,he⟩ := small_multiplier σ hm hx hx0
  refine ⟨σ,u,v,hu,hv,hf',fun ρ => comm_mu ρ he hm.ne',fun h => ?_⟩
  rw [← h] at he
  exact hlt.not_ge (Nat.le_of_dvd hm (ht _ he))

/-- Compose operators x ↦ Ω(x) - v*x; each step kills one additional radical.
The resulting map commutes with multiplication by common fixed scalars. -/
theorem project {a : AC} (ha : a ≠ 0) (s : Set AC) (hs : s.Finite)
    (hr : ∀ x ∈ s, RadicalValue x) (hd : ∀ x ∈ s, Distinguish a x) :
    ∃ T : AC →ₗ[ℚ] AC, (∀ w, Fixed w → ∀ y, T (w*y) = w*T y) ∧
      T a ≠ 0 ∧ ∀ x ∈ s, T x = 0 := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨LinearMap.id,fun _ _ _ => rfl,ha,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨T,hT,hn,hz⟩ := ih (fun y hy => hr y (Set.mem_insert_of_mem _ hy))
      (fun y hy => hd y (Set.mem_insert_of_mem _ hy))
    obtain ⟨σ,u,v,hu,hv,hfu,hfv,huv⟩ := hd x (Set.mem_insert _ _)
    let D := (comm σ).toLinearMap - LinearMap.mulLeft ℚ v
    have hD (y : AC) : D y = comm σ y - v*y := rfl
    have step (y w : AC) (he : comm σ y = w*y) (hw : Fixed w) :
        (T.comp D) y = (w-v)*T y := by
      rw [LinearMap.comp_apply,hD,he,← sub_mul,hT _ (fun ρ => by rw [map_sub,hw ρ,hfv ρ])]
    refine ⟨T.comp D,?_,?_,?_⟩
    · intro w hw y
      have h : D (w*y) = w*D y := by
        rw [hD,hD,map_mul,hw σ]
        ring
      rw [LinearMap.comp_apply,h,hT _ hw,LinearMap.comp_apply]
    · rw [step _ _ hu hfu]
      exact mul_ne_zero (sub_ne_zero.mpr huv) hn
    · intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl|hy'
      · rw [step _ _ hv hfv,sub_self,zero_mul]
      · obtain ⟨w,he,hw⟩ := multiplier σ (hr y hy)
        rw [step _ _ he hw,hz _ hy',mul_zero]

end MO311485.Radical
