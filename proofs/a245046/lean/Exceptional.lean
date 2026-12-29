import SurfaceGeometry
import Mathlib.Algebra.Polynomial.Roots

open Polynomial
namespace A245046

theorem finite_hits {P : ℝ[X]} (hp : P ≠ 0) :
    {t : ℕ | P.eval (phi^t) = 0}.Finite := by
  have h := P.roots.toFinset.finite_toSet.preimage
    (f := fun t : ℕ => phi^t) (pow_right_strictMono₀ phi_gt_one).injective.injOn
  refine h.subset ?_
  intro t ht
  exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr ht)

/-- Collecting the monomials of a bivariate polynomial on the torus. -/
theorem expand_torus (P : (ℝ[X])[X]) (hp : P ≠ 0) :
    ∃ S : Finset (ℕ × ℕ), S.Nonempty ∧ ∃ f : ℕ × ℕ → ℝ, (∀ p ∈ S, f p ≠ 0) ∧
      ∀ i j : ℕ, (P.eval (C (phi^i))).eval (phi^j) =
        ∑ p ∈ S, f p * phi ^ (p.1 * i + p.2 * j) := by
  let T := fun i : ℕ => (P.coeff i).support
  let e : (Σ _ : ℕ, ℕ) ↪ ℕ × ℕ := ⟨fun q => (q.1,q.2),by
    rintro ⟨a,b⟩ ⟨c,d⟩ h; simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩; rfl⟩
  let S := (P.support.sigma T).map e
  have ne : S.Nonempty := by
    obtain ⟨i,hi⟩ := support_nonempty.mpr hp
    obtain ⟨j,hj⟩ := support_nonempty.mpr (mem_support_iff.mp hi)
    exact ⟨_,Finset.mem_map.mpr ⟨⟨i,j⟩,Finset.mem_sigma.mpr ⟨hi,hj⟩,rfl⟩⟩
  refine ⟨S, ne, fun p => (P.coeff p.1).coeff p.2, ?_, ?_⟩
  · intro p h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
    exact mem_support_iff.mp (Finset.mem_sigma.mp hq).2
  intro i j
  rw [eval_eq_sum (p := P), Polynomial.sum_def, eval_finsetSum]
  unfold S
  rw [Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_mul, eval_pow, eval_C,eval_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  change ((P.coeff a).coeff b * (phi^j)^b) * (phi^i)^a = (P.coeff a).coeff b * phi ^ (a*i+b*j)
  simp only [← pow_mul, pow_add]
  rw [Nat.mul_comm i a, Nat.mul_comm j b]
  ring

def OrbitSurface : Prop :=
  ∀ B : ℕ, 0 < B →
  ∃ d : Fin 4 → HeightData,
  ∀ Z : (a : Fin 4) → Set (d a).X, (∀ a, (d a).Exceptional (Z a)) →
  ∃ P : Fin 4 → (ℝ[X])[X], (∀ a, P a ≠ 0) ∧ ∃ L : ℝ, ∀ i j : ℕ, 0 < i → i < j →
    (∀ a, ((P a).eval (C (phi^i))).eval (phi^j) ≠ 0) →
    ∃ a : Fin 4, SurfacePoint (d a) (Z a) L B i j

theorem orbit_surface (h : OrbitSurface) : SurfaceGeometry := by
  intro B hb
  obtain ⟨d,hd⟩ := h B hb
  refine ⟨d, fun Z hz => ?_⟩
  obtain ⟨P,hp,L,hL⟩ := hd Z hz
  have hn : (∏ a, P a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hp a
  obtain ⟨S,hS,f,hf,he⟩ := expand_torus _ hn
  refine ⟨S,hS,f,hf,L,?_⟩
  intro i j hi hij ht
  rw [← he i j,eval_prod,eval_prod] at ht
  exact hL i j hi hij (fun a => (Finset.prod_ne_zero_iff.mp ht) a (Finset.mem_univ a))

end A245046
#print axioms A245046.orbit_surface
