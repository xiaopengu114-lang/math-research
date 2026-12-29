import PointRep
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open A245046.Ambient
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Evaluation
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Algebra
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Polynomial.Dehomogenization.PolynomialProjective
open Polynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000

namespace A245046.Ambient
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


open Classical in
private def evalPair {A : Type} [CommRing A] (f : sp A ⟶ line ℤ)
    (s : Σ U : (line ℤ).Opens, Γ(line ℤ,U)) : A :=
  if h : ⊤ ≤ f ⁻¹ᵁ s.1 then Sp.global.symm (f.appLE s.1 ⊤ h s.2) else 0

private theorem chart_ratio (A : Type) [CommRing A] (v : Fin 2 → A) (i j : Fin 2) (hi : v i = 1) :
    evalPair (spMap (projectiveChartEvaluation (Int.castRingHom A) v i hi) ≫ standardChart ℤ i)
      ⟨Proj.basicOpen (grade ℤ) (MvPolynomial.X i), Proj.awayToSection (grade ℤ) _
        (dehomogenize i (MvPolynomial.X j))⟩ = v j := by
  let ev := projectiveChartEvaluation (Int.castRingHom A) v i hi
  let a := dehomogenize (R := ℤ) i (MvPolynomial.X j)
  let U := Proj.basicOpen (grade ℤ) (MvPolynomial.X i)
  let s := Proj.awayToSection (grade ℤ) (MvPolynomial.X i) a
  change evalPair (spMap ev ≫ standardChart ℤ i) ⟨U,s⟩ = v j
  unfold evalPair
  have hl : ⊤ ≤ (spMap ev ≫ standardChart ℤ i) ⁻¹ᵁ U := fun _ _ => chart_lands i trivial
  rw [dite_eq_left hl, ← (spMap ev).appLE_appTop_apply _ _ (chart_lands i)]
  have hs : Proj.awayToSection (grade ℤ) (MvPolynomial.X i) ≫
    (standardChart ℤ i).appLE U ⊤ (chart_lands i) =
    (Scheme.ΓSpecIso (CommRingCat.of (projectiveChartRing ℤ 1 i))).inv :=
    chartSectionPullback (grade ℤ) (MvPolynomial.isHomogeneous_X ℤ i) Nat.zero_lt_one (chart_lands i)
  have hsa := ConcreteCategory.congr_hom hs a
  change (standardChart ℤ i).appLE U ⊤ (chart_lands i) s =
    (Scheme.ΓSpecIso (CommRingCat.of (projectiveChartRing ℤ 1 i))).inv a at hsa
  rw [hsa]
  let b := (Scheme.ΓSpecIso (CommRingCat.of (projectiveChartRing ℤ 1 i))).inv a
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom ((spMap ev).appTop b) = v j
  have hn := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ev)) b
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom ((spMap ev).appTop b) =
    ev ((Scheme.ΓSpecIso (CommRingCat.of (projectiveChartRing ℤ 1 i))).hom b) at hn
  rw [hn]
  dsimp [b]
  rw [CommRingCat.hom_inv_apply]
  dsimp [a, ev]
  rw [dehomogenize_X]
  exact projectiveChartEvaluation_coordinate (Int.castRingHom A) v i hi j


/-- Normalized coordinates in a standard chart over any commutative ring. -/
theorem standardChart_rep (A : Type) [CommRing A] (v : Fin 2 → A) (i : Fin 2) (hi : v i = 1) :
    PSpace.Rep (⟨spMap (projectiveChartEvaluation (Int.castRingHom A) v i hi) ≫
      standardChart ℤ i⟩ : (PSpace (Fin 2)).pt A) v := by
  let x : (PSpace (Fin 2)).pt A := ⟨spMap (projectiveChartEvaluation (Int.castRingHom A) v i hi) ≫
    standardChart ℤ i⟩
  have hc : PSpace.InChart x i := by
    unfold PSpace.InChart
    rw [chart_eq]
    exact fun _ _ => chart_lands i trivial
  refine hc.rep_iff.mpr ⟨?_, fun j => ?_⟩
  · rw [hi]; exact isUnit_one
  rw [hi, one_mul]
  change evalPair x.hom ⟨PSpace.chart i,PSpace.ratio i j⟩ = v j
  rw [ratio_pair]
  exact chart_ratio A v i j hi

private theorem chartEval_comp_toChart (R : Type) [CommRing R] (i : Fin 2) :
    (projectiveChartEvaluation (Int.castRingHom R[X]) (coords R i) i (coords_self R i)).comp
      (toChart ℤ i).toRingHom = Polynomial.mapRingHom (Int.castRingHom R) := by
  apply Polynomial.ringHom_ext
  · intro r
    change projectiveChartEvaluation (Int.castRingHom R[X]) (coords R i) i (coords_self R i)
      (toChart ℤ i (C r)) = (C r).map (Int.castRingHom R)
    rw [show toChart ℤ i (C r) = algebraMap ℤ _ r from (toChart ℤ i).commutes r,
      ← projectiveChart_dehomogenize_constant i r, dehomogenize_C, Polynomial.map_C]
    have h := projectiveChartEvaluation_constant (Int.castRingHom R[X]) (coords R i) i (coords_self R i) r
    exact h.trans (RingHom.congr_fun (RingHom.ext_int (Int.castRingHom R[X])
      ((Polynomial.C : R →+* R[X]).comp (Int.castRingHom R))) r)
  · change projectiveChartEvaluation (Int.castRingHom R[X]) (coords R i) i (coords_self R i)
      (toChart ℤ i X) = (X : ℤ[X]).map (Int.castRingHom R)
    rw [Polynomial.map_X]
    simp only [toChart, aeval_X, dehomogenize_X]
    have h := projectiveChartEvaluation_coordinate (Int.castRingHom R[X]) (coords R i) i
      (coords_self R i) (second i)
    rw [coords, ite_eq_right (second_ne i)] at h
    exact h

private theorem affineChart_eval (R : Type) [CommRing R] (i : Fin 2) :
    affineChart R i ≫ lineMap (Int.castRingHom R) =
      spMap (projectiveChartEvaluation (Int.castRingHom R[X]) (coords R i) i (coords_self R i)) ≫
        standardChart ℤ i := by
  have he : projectiveChartEvaluation (Int.castRingHom R[X]) (coords R i) i (coords_self R i) =
      (Polynomial.mapRingHom (Int.castRingHom R)).comp (toPoly ℤ i).toRingHom := by
    apply RingHom.ext
    intro w
    obtain ⟨p,rfl⟩ := (chartIso ℤ i).surjective w
    have h := RingHom.congr_fun (chartEval_comp_toChart R i) p
    change projectiveChartEvaluation (Int.castRingHom R[X]) (coords R i) i (coords_self R i)
      (toChart ℤ i p) = Polynomial.mapRingHom (Int.castRingHom R) p at h
    change _ = Polynomial.mapRingHom (Int.castRingHom R) ((chartIso ℤ i).symm ((chartIso ℤ i) p))
    rw [AlgEquiv.symm_apply_apply]
    exact h
  rw [affineChart_base, affineChart, ← Category.assoc]
  change (spMap (Polynomial.mapRingHom (Int.castRingHom R)) ≫ spMap (toPoly ℤ i).toRingHom) ≫
    standardChart ℤ i = _
  rw [← Spec.map_comp, he]
  rfl

/-- Polynomial coordinates on the two standard affine charts of the line. -/
theorem affineChart_rep (R : Type) [CommRing R] (i : Fin 2) :
    PSpace.Rep (⟨affineChart R i ≫ lineMap (Int.castRingHom R)⟩ : (PSpace (Fin 2)).pt R[X])
      (coords R i) := by
  have h := congrArg (fun f : sp R[X] ⟶ line ℤ => (⟨f⟩ : (PSpace (Fin 2)).pt R[X]))
    (affineChart_eval R i)
  exact h.symm ▸ standardChart_rep R[X] (coords R i) i (coords_self R i)

/-- The pullback of the two homogeneous coordinate sections has the usual
polynomial coordinates up to a common unit in the raw stalk functions. -/
theorem affineChart_hasCoords (R : Type) [CommRing R] (i : Fin 2) :
    PSpace.HasCoords (affineChart R i ≫ lineMap (Int.castRingHom R))
      (fun j => Sp.raw (coords R i j)) := (affineChart_rep R i).hasCoords

end A245046.Ambient
#print axioms A245046.Ambient.affineChart_hasCoords
