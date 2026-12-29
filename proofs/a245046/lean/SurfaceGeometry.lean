import Golden

open NumberField OAI.NumberTheory.Vojta
attribute [local instance] FieldOfDefinition.num A245046.HeightData.fieldK
  A245046.HeightData.numberK
namespace A245046

def SurfacePoint (d : HeightData) (Z : Set d.X) (L : ℝ) (B i j : ℕ) : Prop :=
  let H := ((i : ℝ) + j) * Real.log phi / 2
  ∃ x : AlgPt d.π, ∃ P : FieldOfDefinition x,
    supp x.val ∉ Z ∧ Module.finrank d.K P.F ≤ 1 ∧
    normalizedLogDiscriminant P.F ≤ L ∧ Real.log 5 ≤ L ∧
    2 * H - L ≤ d.adj x ∧ d.ample x ≤ H + L ∧
    ∃ σ : 𝓞 goldenField →+* 𝓞 P.F,
      ∀ w : Primes P.F, OAI.NumberTheory.Vojta.Hit d.model d.D.support P.desc w →
        (((σ alphaInt)^i)^2-(-1)^i)*(((σ alphaInt)^j)^2-(-1)^j)
          -5*(B : 𝓞 P.F)*(σ alphaInt)^i*(σ alphaInt)^j ∈ w.asIdeal

/-- Surface input solely about the torus orbit. It does not quantify over k
or assume a Fibonacci product equation. -/
def SurfaceGeometry : Prop :=
  ∀ B : ℕ, 0 < B →
  ∃ d : Fin 4 → HeightData,
  ∀ Z : (a : Fin 4) → Set (d a).X, (∀ a, (d a).Exceptional (Z a)) →
  ∃ S : Finset (ℕ × ℕ), S.Nonempty ∧ ∃ f : ℕ × ℕ → ℝ,
    (∀ p ∈ S, f p ≠ 0) ∧ ∃ L : ℝ, ∀ i j : ℕ, 0 < i → i < j →
    (∑ p ∈ S, f p * phi ^ (p.1 * i + p.2 * j)) ≠ 0 →
    ∃ a : Fin 4, SurfacePoint (d a) (Z a) L B i j

theorem from_surface_geometry (h : SurfaceGeometry) (B : ℕ) (hb : 0 < B) :
    BinetModels phi B := by
  obtain ⟨d,hd⟩ := h B hb
  refine ⟨d, fun Z hZ => ?_⟩
  obtain ⟨S,hS,f,hf,L,hL⟩ := hd Z hZ
  refine ⟨S,hS,f,hf,L,?_⟩
  intro k i j _ hi hij he hn
  obtain ⟨a,x,P,hx,hr,disc,h5,adj,amp,σ,hit⟩ := hL i j hi hij hn
  refine ⟨a,x,P,hx,hr,disc,h5,adj,amp,_,_,(alpha_unit.map σ).pow i,
          (alpha_unit.map σ).pow j,?_,hit⟩
  simpa only [map_pow,map_sub,map_mul,map_natCast,map_ofNat,map_neg,map_one] using
    congrArg σ (binet_integral i j k B he)

end A245046
#print axioms A245046.from_surface_geometry
