import Counting
import Squarefree

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta NumberField Polynomial
open scoped Classical
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num A245046.HeightData.fieldK
  A245046.HeightData.numberK

namespace A245046

section Surface
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] {X : Scheme.{0}} {π : X ⟶ sp K}

/-- We do not need to remove the primes over 5. The cost is at most log 5. -/
theorem count_binet (M : CountingModel π) (D : Set X) (p : Pt π F)
    (k B i j : ℕ) (hk : 0 < k)
    (u v : 𝓞 F) (hu : IsUnit u) (hv : IsUnit v)
    (eqn : (u^2-(-1)^i)*(v^2-(-1)^j)-5*(B : 𝓞 F)*u*v = 5*u*v*(k : 𝓞 F)^2)
    (hit : ∀ w : Primes F, OAI.NumberTheory.Vojta.Hit M D p w →
      (u^2-(-1)^i)*(v^2-(-1)^j)-5*(B : 𝓞 F)*u*v ∈ w.asIdeal) :
    count M D p ≤ Real.log k + Real.log 5 := by
  have h : count M D p ≤ Real.log ((5*k : ℕ) : ℝ) := by
    apply count_le_log_of_hits M D p (5*k) (by positivity)
    intro w hw
    have e := hit w hw
    rw [eqn, show 5*u*v*(k : 𝓞 F)^2 = (u*v)*(5*(k : 𝓞 F)^2) by ring] at e
    obtain ⟨b,hb⟩ := (hu.mul hv).exists_left_inv
    have hf := w.asIdeal.mul_mem_left b e
    rw [← mul_assoc, hb, one_mul] at hf
    have prime : w.asIdeal.IsPrime := inferInstance
    rw [Nat.cast_mul, Nat.cast_ofNat]
    rcases prime.mem_or_mem hf with h5 | h2
    · exact w.asIdeal.mul_mem_right _ h5
    · exact w.asIdeal.mul_mem_left _ (prime.mem_of_pow_mem 2 h2)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity), add_comm] at h
  exact h
end Surface

/-- A geometric point whose contact with the divisor is certified by
vanishing of the Binet polynomial in the residue field. -/
def BinetPoint (d : HeightData) (Z : Set d.X) (H L : ℝ) (k B i j : ℕ) : Prop :=
  ∃ x : AlgPt d.π, ∃ P : FieldOfDefinition x,
    supp x.val ∉ Z ∧ Module.finrank d.K P.F ≤ 1 ∧
    normalizedLogDiscriminant P.F ≤ L ∧ Real.log 5 ≤ L ∧
    2 * H - L ≤ d.adj x ∧ d.ample x ≤ H + L ∧
    ∃ u v : 𝓞 P.F, IsUnit u ∧ IsUnit v ∧
      (u^2-(-1)^i)*(v^2-(-1)^j)-5*(B : 𝓞 P.F)*u*v = 5*u*v*(k : 𝓞 P.F)^2 ∧
      ∀ w : Primes P.F, OAI.NumberTheory.Vojta.Hit d.model d.D.support P.desc w →
        (u^2-(-1)^i)*(v^2-(-1)^j)-5*(B : 𝓞 P.F)*u*v ∈ w.asIdeal

def BinetModels (x : ℝ) (B : ℕ) : Prop :=
  ∃ d : Fin 4 → HeightData,
  ∀ Z : (a : Fin 4) → Set (d a).X, (∀ a, (d a).Exceptional (Z a)) →
  ∃ S : Finset (ℕ × ℕ), S.Nonempty ∧ ∃ f : ℕ × ℕ → ℝ,
    (∀ p ∈ S, f p ≠ 0) ∧ ∃ L : ℝ, ∀ k i j : ℕ,
    0 < k → 0 < i → i < j →
    ((x^i)^2 - (-1 : ℝ)^i) * ((x^j)^2 - (-1 : ℝ)^j) - 5*(B : ℝ)*x^i*x^j =
      5*x^i*x^j*(k : ℝ)^2 →
    (∑ p ∈ S, f p * x ^ (p.1 * i + p.2 * j)) ≠ 0 →
    ∃ a : Fin 4, BinetPoint (d a) (Z a) (((i : ℝ)+j)*Real.log x/2) L k B i j


theorem surface_models_of_binet {x : ℝ} {B : ℕ} (b : BinetModels x B) :
    SurfaceModels x B := by
  obtain ⟨d,hd⟩ := b
  refine ⟨d, fun Z hz => ?_⟩
  obtain ⟨S,hs,f,hf,L,hL⟩ := hd Z hz
  refine ⟨S,hs,f,hf,L,?_⟩
  intro k i j hk hi hij he hn
  obtain ⟨a,x₀,P,hx,hr,disc,h5,adj,amp,u,v,hu,hv,eqn,hit⟩ := hL k i j hk hi hij he hn
  refine ⟨a,x₀,P,hx,hr,disc,?_,adj,amp⟩
  exact (count_binet _ _ _ k B i j hk u v hu hv eqn hit).trans (by linarith)

variable {K : Type} [Field K] [CharZero K]

/-- Only polynomials over the number field are needed here. -/
def PolynomialModels (ι : K →+* ℝ) (a : K) : Prop :=
  ∀ V W : K[X], Squarefree W → 0 < W.natDegree → W.eval 0 ≠ 0 →
  ∀ m : ℕ, ∃ d : HeightData, ∀ Z : Set d.X, d.Exceptional Z →
    ∃ E : Finset ℕ, ∃ L : ℝ, ∀ t k : ℕ, 0 < k →
      (V.eval (a^t))^2 * W.eval (a^t) = (a^t)^m * (k : K)^2 → t ∉ E →
      d.Fits Z (t * Real.log (ι a) / 2) (W.natDegree : ℝ)
        ((W.natDegree : ℝ) / 2 * (t * Real.log (ι a) / 2)) L

theorem direct_curve (ι : K →+* ℝ) (a : K) (ha : a ≠ 0) (h : PolynomialModels ι a) :
    CurveModels ι a := by
  intro R U Q hq hd hz c hc he m
  by_cases hr : R = 0
  · let W : K[X] := X + 1
    have hw : W.natDegree = 1 := by simp [W]
    obtain ⟨d,hd'⟩ := h 0 W (by exact (PerfectField.separable_iff_squarefree.mp
      (by simpa [W] using (separable_X_add_C (1 : K))))) (by omega) (by simp [W]) m
    refine ⟨d,fun Z hZ => ?_⟩
    obtain ⟨E,L,_⟩ := hd' Z hZ
    refine ⟨E,L,?_⟩
    intro t k hk heq _
    have h0 : (a ^ t) ^ m * (k : K)^2 = 0 := by rw [← heq,hr,eval_zero]
    exact False.elim ((mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ha)) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hk.ne'))) h0)
  obtain ⟨V,W,rfl,hs,eq,hz'⟩ := descend_squarefree ι R hr U Q hq hz c hc he
  rw [← eq]
  simpa only [eval_mul, eval_pow] using h V W hs (by omega) hz' m

theorem via_points (v : Truncated) (ι : K →+* ℝ) (a : K)
    (ha : ι a = (1 + Real.sqrt 5)/2)
    (curve : PolynomialModels ι a)
    (surface : ∀ n : ℕ, 1 ≤ n → BinetModels (ι a) (Nat.fib n ^ 2)) :
    ∀ n : ℕ, 1 ≤ n → (solutions n).Finite := by
  have hne : a ≠ 0 := by
    intro e
    rw [e, map_zero] at ha
    linarith [Real.sqrt_nonneg 5]
  exact via_models v ι a ha (direct_curve ι a hne curve)
    (fun n hn => surface_models_of_binet (surface n hn))

end A245046
#print axioms A245046.via_points
#print axioms A245046.direct_curve
#print axioms A245046.surface_models_of_binet
