import BaseLine
import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
import OAI.NumberTheory.Vojta.Comparison.Counting

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open A245046.Ambient
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Evaluation
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Polynomial.Dehomogenization.PolynomialProjective
open Polynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000

namespace A245046.LineSections

-- The following standard-chart calculation is from OpenAI/math,
-- OAI.AlgebraicGeometry.HilbertScheme.Presentations.Projective.ChartSectionPullback.
private theorem chartSectionPullback {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {d : ℕ} {s : A} (hs : s ∈ 𝒜 d) (hd : 0 < d)
    (h : ⊤ ≤ Proj.awayι 𝒜 s hs hd ⁻¹ᵁ Proj.basicOpen 𝒜 s) :
    Proj.awayToSection 𝒜 s ≫ (Proj.awayι 𝒜 s hs hd).appLE (Proj.basicOpen 𝒜 s) ⊤ h =
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 s))).inv := by
  let U := Proj.basicOpen 𝒜 s
  let e := Proj.basicOpenIsoSpec 𝒜 s hs hd
  have hU : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := rfl
  have he : e.hom.appTop = (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection 𝒜 s ≫ U.topIso.inv :=
    Proj.basicOpenToSpec_app_top 𝒜 s
  have hi : (Proj.awayι 𝒜 s hs hd).appLE U ⊤ h = U.topIso.inv ≫ e.inv.appTop := by
    rw [← hU]
    exact (Scheme.Hom.appLE_comp_appLE e.inv U.ι U ⊤ ⊤ U.ι_preimage_self.ge le_rfl).symm
  rw [← Iso.inv_comp_eq] at he
  calc
    Proj.awayToSection 𝒜 s ≫ (Proj.awayι 𝒜 s hs hd).appLE U ⊤ h =
        (Scheme.ΓSpecIso _).inv ≫ e.hom.appTop ≫ e.inv.appTop := by
          rw [hi, ← Category.assoc, ← he, Category.assoc]
    _ = (Scheme.ΓSpecIso _).inv := by
      rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop, Category.comp_id]

private theorem coordinate_fraction (i j : Fin 2) :
    dehomogenize (R := ℤ) i (MvPolynomial.X j) =
    (HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X _ _⟩,
        ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩ :
        projectiveChartRing ℤ 1 i) := by
  rw [dehomogenize_X]
  unfold coordinateFraction HomogeneousLocalization.Away.mk
  congr 1
  apply NumDenSameDeg.ext <;> simp

private theorem ratio_pair (i j : Fin 2) :
    (⟨PSpace.chart i, PSpace.ratio i j⟩ : Σ U : (line ℤ).Opens, Γ(line ℤ, U)) =
      ⟨Proj.basicOpen (grade ℤ) (MvPolynomial.X i), Proj.awayToSection (grade ℤ) _
        (dehomogenize i (MvPolynomial.X j))⟩ := by
  rw [coordinate_fraction]
  exact eq_of_heq (Sigma.mk.inj (PSpace.chart_ratio_eq_proj i j)).2

private theorem chart_eq (i : Fin 2) :
    PSpace.chart i = Proj.basicOpen (grade ℤ) (MvPolynomial.X i) :=
  congrArg Sigma.fst (ratio_pair i i)

private theorem chart_lands (i : Fin 2) :
    ⊤ ≤ standardChart ℤ i ⁻¹ᵁ Proj.basicOpen (grade ℤ) (MvPolynomial.X i) := by
  intro q _
  rw [← chart_opensRange ℤ i]
  exact ⟨q,rfl⟩

private theorem projective_point_hom (K : Type) [Field K] (z : K) :
    ((lineMap (algebraMap ℤ K)).pt (schemePoint (linePoint K z))).hom =
      affinePoint (algebraMap ℤ K) z := by
  change affinePoint (algebraMap K K) z ≫ lineMap (algebraMap ℤ K) =
    affinePoint (algebraMap ℤ K) z
  rw [affinePoint_chart (algebraMap K K) z, affinePoint_chart (algebraMap ℤ K) z,
    Category.assoc, affineChart_base, ← Category.assoc, ← Spec.map_comp]
  congr 1
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change Polynomial.eval₂ (algebraMap K K) z ((C r).map (algebraMap ℤ K)) =
      Polynomial.eval₂ (algebraMap ℤ K) z (C r)
    rw [Polynomial.map_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
    simp
  · change Polynomial.eval₂ (algebraMap K K) z ((X : ℤ[X]).map (algebraMap ℤ K)) =
      Polynomial.eval₂ (algebraMap ℤ K) z X
    simp

private theorem point_inChart (K : Type) [Field K] (z : K) :
    PSpace.InChart ((lineMap (algebraMap ℤ K)).pt (schemePoint (linePoint K z))) (0 : Fin 2) := by
  unfold PSpace.InChart
  rw [projective_point_hom, chart_eq, affinePoint]
  exact fun _ _ => chart_lands 0 trivial

open Classical in
private def evalPair {K : Type} [Field K] (f : sp K ⟶ line ℤ)
    (s : Σ U : (line ℤ).Opens, Γ(line ℤ,U)) : K :=
  if h : ⊤ ≤ f ⁻¹ᵁ s.1 then Sp.global.symm (f.appLE s.1 ⊤ h s.2) else 0

private theorem affine_ratio (K : Type) [Field K] (z : K) (j : Fin 2) :
    evalPair (affinePoint (algebraMap ℤ K) z)
      ⟨Proj.basicOpen (grade ℤ) (MvPolynomial.X (0 : Fin 2)), Proj.awayToSection (grade ℤ) _
        (dehomogenize 0 (MvPolynomial.X j))⟩ = coordinates z j := by
  let ev := projectiveChartEvaluation (algebraMap ℤ K) (coordinates z) 0 (coord_zero z)
  let a := dehomogenize (R := ℤ) (0 : Fin 2) (MvPolynomial.X j)
  let U := Proj.basicOpen (grade ℤ) (MvPolynomial.X (0 : Fin 2))
  let s := Proj.awayToSection (grade ℤ) (MvPolynomial.X (0 : Fin 2)) a
  change evalPair (spMap ev ≫ standardChart ℤ 0) ⟨U,s⟩ = coordinates z j
  unfold evalPair
  have hl : ⊤ ≤ (spMap ev ≫ standardChart ℤ 0) ⁻¹ᵁ U := fun _ _ => chart_lands 0 trivial
  rw [dite_eq_left hl, ← (spMap ev).appLE_appTop_apply _ _ (chart_lands 0)]
  have hs : Proj.awayToSection (grade ℤ) (MvPolynomial.X (0 : Fin 2)) ≫
    (standardChart ℤ 0).appLE U ⊤ (chart_lands 0) =
    (Scheme.ΓSpecIso (CommRingCat.of (projectiveChartRing ℤ 1 0))).inv :=
    chartSectionPullback (grade ℤ) (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)) Nat.zero_lt_one (chart_lands 0)
  have hsa := ConcreteCategory.congr_hom hs a
  change (standardChart ℤ 0).appLE U ⊤ (chart_lands 0) s =
    (Scheme.ΓSpecIso (CommRingCat.of (projectiveChartRing ℤ 1 0))).inv a at hsa
  rw [hsa]
  let b := (Scheme.ΓSpecIso (CommRingCat.of (projectiveChartRing ℤ 1 0))).inv a
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((spMap ev).appTop b) = coordinates z j
  have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ev)) b
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom ((spMap ev).appTop b) =
    ev ((Scheme.ΓSpecIso (CommRingCat.of (projectiveChartRing ℤ 1 0))).hom b) at hn
  rw [hn]
  dsimp [b]
  rw [CommRingCat.hom_inv_apply]
  dsimp [a, ev]
  rw [dehomogenize_X]
  exact projectiveChartEvaluation_coordinate (algebraMap ℤ K) (coordinates z) 0 (coord_zero z) j

/-- The projective coordinates of the natural point on the affine chart. -/
theorem proj_rep (K : Type) [Field K] (z : K) :
    PSpace.Rep ((lineMap (algebraMap ℤ K)).pt (schemePoint (linePoint K z))) (coordinates z) := by
  refine (PSpace.InChart.rep_iff (point_inChart K z)).mpr ⟨?_, fun j => ?_⟩
  · rw [coord_zero]
    exact isUnit_one
  · rw [coord_zero, one_mul]
    change evalPair ((lineMap (algebraMap ℤ K)).pt (schemePoint (linePoint K z))).hom
      ⟨PSpace.chart 0, PSpace.ratio 0 j⟩ = coordinates z j
    rw [ratio_pair, projective_point_hom]
    exact affine_ratio K z j

end A245046.LineSections
#print axioms A245046.LineSections.proj_rep
