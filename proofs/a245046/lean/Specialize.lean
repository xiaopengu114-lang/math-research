import HeightTransfer
import Descent

/-! Pointwise requirements for the two explicit models in the fixed-index proof. -/
open Polynomial
namespace A245046

/-- One height problem for each pair of signs. A finite union of exceptional
loci is represented on the split torus by a single polynomial. -/
def SurfaceModels (x : ℝ) (B : ℕ) : Prop :=
  ∃ d : Fin 4 → HeightData,
  ∀ Z : (a : Fin 4) → Set (d a).X, (∀ a, (d a).Exceptional (Z a)) →
  ∃ S : Finset (ℕ × ℕ), S.Nonempty ∧ ∃ f : ℕ × ℕ → ℝ,
    (∀ p ∈ S, f p ≠ 0) ∧ ∃ L : ℝ, ∀ k i j : ℕ,
    0 < k → 0 < i → i < j →
    ((x^i)^2 - (-1 : ℝ)^i) * ((x^j)^2 - (-1 : ℝ)^j) - 5*(B : ℝ)*x^i*x^j =
      5*x^i*x^j*(k : ℝ)^2 →
    (∑ p ∈ S, f p * x ^ (p.1 * i + p.2 * j)) ≠ 0 →
    ∃ a : Fin 4, (d a).Fits (Z a) (((i : ℝ)+j)*Real.log x/2) 2 (Real.log k) L

theorem surface_of_models (v : Truncated) {x : ℝ} {B : ℕ}
    (h : SurfaceModels x B) : SurfaceEstimate x B := by
  obtain ⟨d,hd⟩ := h
  choose Z hz hc using fun a => (d a).transfer v (1/2) (by norm_num)
  choose c hC using hc
  obtain ⟨a₀,_,hmax⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  obtain ⟨S,hS,f,hf,L,hL⟩ := hd Z hz
  refine ⟨S,hS,f,hf, (3 + 1/2)*L + c a₀, ?_⟩
  intro k i j hk hi hij he hn
  obtain ⟨a,ha⟩ := hL k i j hk hi hij he hn
  linarith only [hC a _ _ _ _ ha, hmax a (Finset.mem_univ a)]

variable {K : Type} [Field K]

/-- The curve comparison allows an exceptional *finite* set of exponents.
We require it only for normalized polynomials descending to K. -/
def CurveModels (ι : K →+* ℝ) (a : K) : Prop :=
  ∀ R : K[X], ∀ U Q : ℝ[X], Squarefree Q → 0 < Q.natDegree → Q.eval 0 ≠ 0 →
  ∀ c : ℝ, 0 < c → R.map ι = C c⁻¹ * U^2 * Q →
  ∀ m : ℕ, ∃ d : HeightData, ∀ Z : Set d.X, d.Exceptional Z →
    ∃ E : Finset ℕ, ∃ L : ℝ, ∀ t k : ℕ, 0 < k →
      R.eval (a^t) = (a^t)^m * (k : K)^2 → t ∉ E →
      d.Fits Z (t * Real.log (ι a) / 2) (Q.natDegree : ℝ)
        ((Q.natDegree : ℝ) / 2 * (t * Real.log (ι a) / 2)) L

theorem curve_of_models (v : Truncated) (ι : K →+* ℝ) (a : K)
    (ha : 1 < ι a) (h : CurveModels ι a) : CurveEstimate (ι a) := by
  apply curve_of_descent ι a ha
  intro R U Q hq hd hz c hc hr m
  obtain ⟨d,hm⟩ := h R U Q hq hd hz c hc hr m
  have he : 0 < (Q.natDegree : ℝ) := by exact_mod_cast hd
  obtain ⟨Z,hZ,C,hC⟩ := d.transfer v (Q.natDegree / 4) (by positivity)
  obtain ⟨E,L,hL⟩ := hm Z hZ
  let rate := (Q.natDegree : ℝ) * Real.log (ι a) / 8
  have hp : 0 < rate := by
    have hx := Real.log_pos ha
    unfold rate
    positivity
  obtain ⟨N, hn⟩ := exists_nat_gt (((3+(Q.natDegree : ℝ)/4)*L+C)/rate)
  refine ⟨max (E.sup id) N, ?_⟩
  intro t k hk heq
  by_cases ht : t ∈ E
  · exact le_max_of_le_left (Finset.le_sup (f := id) ht)
  apply le_max_of_le_right
  have bound : (t : ℝ) * rate ≤ (3+(Q.natDegree : ℝ)/4)*L+C := by
    unfold rate
    linarith only [hC _ _ _ _ (hL t k hk heq ht)]
  have htN : (t : ℝ) ≤ N := ((le_div_iff₀ hp).mpr bound).trans hn.le
  exact_mod_cast htN

theorem via_models (v : Truncated) (ι : K →+* ℝ) (a : K)
    (ha : ι a = (1 + Real.sqrt 5)/2)
    (curve : CurveModels ι a)
    (surface : ∀ n : ℕ, 1 ≤ n → SurfaceModels (ι a) (Nat.fib n ^ 2)) :
    ∀ n : ℕ, 1 ≤ n → (solutions n).Finite := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hx : 1 < ι a := by rw [ha]; nlinarith [Real.sqrt_nonneg 5]
  refine conditional_main ?_ ?_
  · rw [← ha]
    exact curve_of_models v ι a hx curve
  · intro n hn
    rw [← ha]
    exact surface_of_models v (surface n hn)

end A245046
#print axioms A245046.via_models
