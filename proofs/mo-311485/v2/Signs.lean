import Radicals
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! # Distinguishing the two signs at each even exponent -/

noncomputable section
namespace MO311485.Radical
open Polynomial

theorem opposite {n : ℕ} (hn : 0 < n) :
    ∃ ρ : Aut, ∀ v : AC, v^(2*n) = -1 → ρ v = -v := by
  have h : 0 < 2*n*2 := by omega
  have : NeZero (2*n*2) := ⟨h.ne'⟩
  obtain ⟨w,hw⟩ := primitiveAC h.ne'
  have hc : (2*n+1).Coprime (2*n*2) := by
    exact Nat.coprime_mul_iff_right.mpr
      ⟨by rw [Nat.coprime_self_add_left]; exact Nat.coprime_one_left _,
        Nat.coprime_two_right.mpr ⟨n,rfl⟩⟩
  have hw' := hw.pow_of_coprime (2*n+1) hc
  have he : aeval (w^(2*n+1)) (minpoly ℚ w) = 0 := by
    rw [← cyclotomic_eq_minpoly_rat hw h,cyclotomic_eq_minpoly_rat hw' h,minpoly.aeval]
  obtain ⟨ρ,hρ⟩ := minpoly.exists_algEquiv_of_root'
    (show IsAlgebraic ℚ w from IsAlgebraic.of_pow h
      (by rw [hw.pow_eq_one]; exact isAlgebraic_one)) he
  refine ⟨ρ,fun v hv => ?_⟩
  have hu : v^(2*n*2) = 1 := by rw [pow_mul,hv,neg_sq,one_pow]
  obtain ⟨j,_,hj⟩ := hw.eq_pow_of_pow_eq_one hu
  calc
    ρ v = (w^(2*n+1))^j := by rw [← hj,map_pow,hρ]
    _ = v^(2*n+1) := by rw [← pow_mul,mul_comm,pow_mul,hj]
    _ = -v := by rw [pow_succ,hv,neg_one_mul]

theorem minus_mu {n : ℕ} (hn : 0 < n) : ∃ v : AC, v^(2*n) = -1 := by
  have h : 0 < 2*n*2 := by omega
  obtain ⟨w,hw⟩ := primitiveAC h.ne'
  exact ⟨w,(IsPrimitiveRoot.pow h hw (a := 2*n) (b := 2) rfl).eq_neg_one_of_two_right⟩

theorem minus_fixed {n : ℕ} (hn : 0 < n) {v : AC} (hv : v^(2*n) = -1) : Fixed v :=
  fun σ => comm_mu σ (n := 2*n*2) (by rw [pow_mul,hv,neg_sq,one_pow]) (by omega)

/-- A positive radical or its rotation to a negative radicand. -/
theorem signed_root {n : ℕ} (hn : 0 < n) {a : AC} {d : ℤ}
    (ha : a^(2*n) = (d : AC)) (b : Bool) :
    ∃ v : AC, Fixed v ∧ v ≠ 0 ∧ (v*a)^(2*n) = ((if b then d else -d : ℤ) : AC) := by
  cases b
  · obtain ⟨v,hv⟩ := minus_mu hn
    refine ⟨v,minus_fixed hn hv,?_,?_⟩
    · intro h0
      rw [h0,zero_pow (by omega : 2*n ≠ 0)] at hv
      exact neg_ne_zero.mpr one_ne_zero hv.symm
    · simp [mul_pow,hv,ha]
  · exact ⟨1,fun _ => map_one _,one_ne_zero,by simpa using ha⟩

/-- Turn a nonvanishing projection into a rational linear functional.
The extra symmetrization kills the entire set of opposite-sign roots. -/
theorem signed_functional {a : AC} (ha : a ≠ 0) (s : Set AC) (hs : s.Finite)
    (hr : ∀ x ∈ s, RadicalValue x) (hd : ∀ x ∈ s, Distinguish a x)
    {n : ℕ} (hn : 0 < n) {v : AC} (hv : Fixed v) (hv0 : v ≠ 0) :
    ∃ l : ℂ →ₗ[ℚ] ℚ, l ((v*a : AC) : ℂ) = 1 ∧ (∀ x ∈ s, l (x : ℂ) = 0) ∧
      ∀ x : AC, (x/(v*a))^(2*n) = -1 → l (x : ℂ) = 0 := by
  obtain ⟨T,hT,hna,hz⟩ := project ha s hs hr hd
  obtain ⟨ρ,hρ⟩ := opposite hn
  let y := v*a
  have hy : T y ≠ 0 := by unfold y; rw [hT _ hv]; exact mul_ne_zero hv0 hna
  let F := (LinearMap.mulLeft ℚ (T y)⁻¹).comp T
  have hF (x : AC) : F x = (T y)⁻¹ * T x := rfl
  let G := F + ρ.toLinearMap.comp F
  have hG (x : AC) : G x = F x + ρ (F x) := rfl
  have hny : G y ≠ 0 := by rw [hG,hF,inv_mul_cancel₀ hy,map_one]; norm_num
  let V : Submodule ℚ AC := ⊥
  obtain ⟨f,_,hf⟩ := LinearMap.exists_extend_of_notMem (0 : V →ₗ[ℚ] ℚ)
    (show G y ∉ V from fun h => hny (by simpa [V] using h)) 1
  let W := (algebraicClosure ℚ ℂ).toSubalgebra.toSubmodule
  obtain ⟨l,hl⟩ := LinearMap.exists_extend (p := W) (f.comp G)
  have hl' (x : AC) : l (x : ℂ) = f (G x) := DFunLike.congr_fun hl x
  refine ⟨l,(hl' y).trans hf,fun x hx => ?_,fun x hx => ?_⟩
  · rw [hl',hG,hF,hz _ hx,mul_zero,map_zero,zero_add,map_zero]
  · let u := x/y
    have hux : u*y = x := div_mul_cancel₀ x (mul_ne_zero hv0 ha)
    have hfu : F x = u := by
      rw [hF,← hux,hT u (minus_fixed hn hx),mul_left_comm,inv_mul_cancel₀ hy,mul_one]
    rw [hl',hG,hfu,hρ _ hx,add_neg_cancel,map_zero]

end MO311485.Radical
