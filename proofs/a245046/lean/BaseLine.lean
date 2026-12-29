import ChartSmooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.Integral

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Evaluation
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Algebra
open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Polynomial.Dehomogenization.PolynomialProjective
open Polynomial HomogeneousLocalization HomogeneousIdeal
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000
namespace A245046.Ambient

variable {R S : Type} [CommRing R] [CommRing S]

def gradeMap (c : R →+* S) : grade R →+*ᵍ grade S where
  __ := MvPolynomial.map c
  map_mem h := MvPolynomial.IsHomogeneous.map h c

@[simp] theorem gradeMap_X (c : R →+* S) (i : Fin 2) :
    gradeMap c (MvPolynomial.X i) = MvPolynomial.X i := MvPolynomial.map_X c i

@[simp] theorem gradeMap_C (c : R →+* S) (r : R) :
    gradeMap c (MvPolynomial.C r) = MvPolynomial.C (c r) := MvPolynomial.map_C c r

private theorem gradeMap_irrelevant (c : R →+* S) :
    irrelevant (grade S) ≤ (irrelevant (grade R)).map (gradeMap c) := by
  apply toIdeal_le_toIdeal_iff.mp
  refine (covers S).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  rw [← gradeMap_X c i]
  exact Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem (grade R) Nat.zero_lt_one
    (MvPolynomial.isHomogeneous_X R i))

/-- Functoriality of the projective line with respect to its coefficient ring. -/
def lineMap (c : R →+* S) : line S ⟶ line R := Proj.map (gradeMap c) (gradeMap_irrelevant c)

private def chartMapAux (c : R →+* S) (i : Fin 2) (p : MvPolynomial (Fin 2) S)
    (hp : gradeMap c (MvPolynomial.X i) = p) :
    projectiveChartRing R 1 i →+* Away (grade S) p :=
  HomogeneousLocalization.map (gradeMap c) (by
    rintro _ ⟨n,rfl⟩
    exact ⟨n, by rw [map_pow,hp]⟩)

def chartMap (c : R →+* S) (i : Fin 2) :
    projectiveChartRing R 1 i →+* projectiveChartRing S 1 i :=
  chartMapAux c i _ (gradeMap_X c i)

private theorem lineMap_chart_aux (c : R →+* S) (i : Fin 2) (p : MvPolynomial (Fin 2) S)
    (hp : gradeMap c (MvPolynomial.X i) = p) :
    Proj.awayι (grade S) p (hp ▸ (gradeMap c).map_mem (MvPolynomial.isHomogeneous_X R i)) Nat.zero_lt_one ≫
      lineMap c = spMap (chartMapAux c i p hp) ≫ standardChart R i := by
  subst p
  exact Proj.awayι_comp_map (gradeMap c) (gradeMap_irrelevant c) Nat.zero_lt_one _
    (MvPolynomial.isHomogeneous_X R i)

theorem lineMap_chart (c : R →+* S) (i : Fin 2) :
    standardChart S i ≫ lineMap c = spMap (chartMap c i) ≫ standardChart R i :=
  lineMap_chart_aux c i _ (gradeMap_X c i)

private theorem chartMap_dehom (c : R →+* S) (i : Fin 2) {d : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous d) :
    chartMap c i (dehomogenize i p) = dehomogenize i (MvPolynomial.map c p) := by
  rw [dehomogenize_homogeneous i hp, dehomogenize_homogeneous i (hp.map c)]
  unfold chartMap chartMapAux coordinateFraction HomogeneousLocalization.Away.mk
  rw [HomogeneousLocalization.map_mk]
  congr 1
  apply NumDenSameDeg.ext
  · rfl
  · rfl
  · change gradeMap c (MvPolynomial.X i ^ d) = MvPolynomial.X i ^ d
    rw [map_pow, gradeMap_X]

theorem chartMap_C (c : R →+* S) (i : Fin 2) (r : R) :
    chartMap c i (algebraMap R (projectiveChartRing R 1 i) r) =
      algebraMap S (projectiveChartRing S 1 i) (c r) := by
  rw [← projectiveChart_dehomogenize_constant i r,
    ← projectiveChart_dehomogenize_constant i (c r),
    chartMap_dehom c i (MvPolynomial.isHomogeneous_C _ _), MvPolynomial.map_C]

theorem chartMap_coordinate (c : R →+* S) (i j : Fin 2) :
    chartMap c i (dehomogenize i (MvPolynomial.X j)) =
      dehomogenize i (MvPolynomial.X j) := by
  rw [chartMap_dehom c i (MvPolynomial.isHomogeneous_X R j), MvPolynomial.map_X]

theorem chartMap_toChart (c : R →+* S) (i : Fin 2) :
    (chartMap c i).comp (toChart R i).toRingHom =
      (toChart S i).toRingHom.comp (Polynomial.mapRingHom c) := by
  apply Polynomial.ringHom_ext
  · intro r
    change chartMap c i (toChart R i (C r)) = toChart S i ((C r).map c)
    rw [Polynomial.map_C]
    rw [show (toChart R i) (C r) = algebraMap R _ r from (toChart R i).commutes r,
      show (toChart S i) (C (c r)) = algebraMap S _ (c r) from (toChart S i).commutes (c r)]
    exact chartMap_C c i r
  · change chartMap c i (toChart R i X) = toChart S i (X.map c)
    simp only [Polynomial.map_X, toChart, aeval_X]
    exact chartMap_coordinate c i (second i)

theorem chartMap_toPoly (c : R →+* S) (i : Fin 2) :
    (toPoly S i).toRingHom.comp (chartMap c i) =
      (Polynomial.mapRingHom c).comp (toPoly R i).toRingHom := by
  ext x : 1
  obtain ⟨p,rfl⟩ := (chartIso R i).surjective x
  change toPoly S i (chartMap c i (toChart R i p)) =
    Polynomial.mapRingHom c (toPoly R i (toChart R i p))
  have h := RingHom.congr_fun (chartMap_toChart c i) p
  change chartMap c i (toChart R i p) = toChart S i (Polynomial.mapRingHom c p) at h
  rw [h]
  change (chartIso S i).symm ((chartIso S i) (Polynomial.mapRingHom c p)) =
    Polynomial.mapRingHom c ((chartIso R i).symm ((chartIso R i) p))
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]

attribute [local instance] Polynomial.algebra in
private theorem polynomialPullback (c : R →+* S) :
    IsPullback (spMap (Polynomial.mapRingHom c)) (spMap (Polynomial.C : S →+* S[X]))
      (spMap (Polynomial.C : R →+* R[X])) (spMap c) := by
  let : Algebra R S := c.toAlgebra
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R S R[X] S[X])).flip

def specChartIso (R : Type) [CommRing R] (i : Fin 2) :
    sp (projectiveChartRing R 1 i) ≅ sp R[X] :=
  Scheme.Spec.mapIso (chartIso R i).toRingEquiv.toCommRingCatIso.op

theorem chartPullback (c : R →+* S) (i : Fin 2) :
    IsPullback (spMap (chartMap c i)) (standardChart S i ≫ projection S)
      (standardChart R i ≫ projection R) (spMap c) := by
  refine (polynomialPullback c).of_iso' (specChartIso S i) (specChartIso R i)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change spMap (toChart S i).toRingHom ≫ spMap (Polynomial.mapRingHom c) =
      spMap (chartMap c i) ≫ spMap (toChart R i).toRingHom
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact (chartMap_toChart c i).symm
  · rw [chart_over]
    change spMap (toChart S i).toRingHom ≫ spMap (Polynomial.C : S →+* S[X]) =
      spMap (algebraMap S (projectiveChartRing S 1 i)) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change toChart S i (C r) = algebraMap S _ r
    exact (toChart S i).commutes r
  · rw [chart_over]
    change spMap (toChart R i).toRingHom ≫ spMap (Polynomial.C : R →+* R[X]) =
      spMap (algebraMap R (projectiveChartRing R 1 i)) ≫ 𝟙 _
    rw [Category.comp_id, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change toChart R i (C r) = algebraMap R _ r
    exact (toChart R i).commutes r
  · simp

instance standardChartImm (R : Type) [CommRing R] (i : Fin 2) :
    IsOpenImmersion (standardChart R i) := by
  exact (cover R).openCover.map_prop i

theorem chart_opensRange (R : Type) [CommRing R] (i : Fin 2) :
    (standardChart R i).opensRange = Proj.basicOpen (grade R) (MvPolynomial.X i) :=
  Proj.opensRange_awayι (grade R) (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one

theorem lineMap_chart_pullback (c : R →+* S) (i : Fin 2) :
    IsPullback (spMap (chartMap c i)) (standardChart S i)
      (standardChart R i) (lineMap c) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (lineMap_chart c i)
  rw [chart_opensRange, chart_opensRange]
  unfold lineMap
  rw [Proj.map_preimage_basicOpen, gradeMap_X]

/-- The projective line commutes with arbitrary changes of coefficient ring. -/
theorem lineMap_pullback (c : R →+* S) :
    IsPullback (lineMap c) (projection S) (projection R) (spMap c) := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (cover R).openCover ?_
  intro i
  change IsPullback (pullback.snd (lineMap c) (standardChart R i))
    (pullback.fst (lineMap c) (standardChart R i) ≫ projection S)
    (standardChart R i ≫ projection R) (spMap c)
  let h := (lineMap_chart_pullback c i).flip
  refine (chartPullback c i).of_iso h.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp only [Iso.refl_hom, Category.comp_id, ← Category.assoc, h.isoPullback_hom_fst]
  · simp
  · simp

/-- The ordinary affine line sitting as a standard chart in projective space. -/
def affineChart (R : Type) [CommRing R] (i : Fin 2) : sp R[X] ⟶ line R :=
    (specChartIso R i).inv ≫ standardChart R i

instance affineChart_immersion (R : Type) [CommRing R] (i : Fin 2) :
    IsOpenImmersion (affineChart R i) := by
  unfold affineChart
  infer_instance

theorem affineChart_over (R : Type) [CommRing R] (i : Fin 2) :
    affineChart R i ≫ projection R = spMap (Polynomial.C : R →+* R[X]) := by
  unfold affineChart
  rw [Category.assoc,chart_over]
  change spMap (toPoly R i).toRingHom ≫ spMap (algebraMap R (projectiveChartRing R 1 i)) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change toPoly R i (algebraMap R _ r) = C r
  exact (toPoly R i).commutes r

theorem affineChart_base (c : R →+* S) (i : Fin 2) :
    affineChart S i ≫ lineMap c = spMap (Polynomial.mapRingHom c) ≫ affineChart R i := by
  unfold affineChart
  rw [Category.assoc, lineMap_chart c i, ← Category.assoc, ← Category.assoc]
  congr 1
  change spMap (toPoly S i).toRingHom ≫ spMap (chartMap c i) =
    spMap (Polynomial.mapRingHom c) ≫ spMap (toPoly R i).toRingHom
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact chartMap_toPoly c i

private theorem chartEval_toChart (c : R →+* S) (z : S) :
    (projectiveChartEvaluation c (coordinates z) 0 (coord_zero z)).comp (toChart R 0).toRingHom =
      Polynomial.eval₂RingHom c z := by
  apply Polynomial.ringHom_ext
  · intro r
    change projectiveChartEvaluation c (coordinates z) 0 (coord_zero z) (toChart R 0 (C r)) =
      Polynomial.eval₂ c z (C r)
    rw [show (toChart R 0) (C r) = algebraMap R _ r from (toChart R 0).commutes r,
      ← projectiveChart_dehomogenize_constant (0 : Fin 2) r, dehomogenize_C, Polynomial.eval₂_C]
    exact projectiveChartEvaluation_constant c (coordinates z) 0 (coord_zero z) r
  · change projectiveChartEvaluation c (coordinates z) 0 (coord_zero z) (toChart R 0 X) =
      Polynomial.eval₂ c z X
    rw [Polynomial.eval₂_X]
    simp only [toChart, aeval_X]
    rw [dehomogenize_X]
    exact projectiveChartEvaluation_coordinate c (coordinates z) 0 (coord_zero z) (second 0)

/-- The evaluation construction of points agrees with the polynomial chart. -/
theorem affinePoint_chart (c : R →+* S) (z : S) :
    affinePoint c z = spMap (Polynomial.eval₂RingHom c z) ≫ affineChart R 0 := by
  have he : projectiveChartEvaluation c (coordinates z) 0 (coord_zero z) =
      (Polynomial.eval₂RingHom c z).comp (toPoly R 0).toRingHom := by
    apply RingHom.ext
    intro w
    obtain ⟨p,rfl⟩ := (chartIso R 0).surjective w
    have h := RingHom.congr_fun (chartEval_toChart c z) p
    change projectiveChartEvaluation c (coordinates z) 0 (coord_zero z) (toChart R 0 p) =
      Polynomial.eval₂RingHom c z p at h
    change projectiveChartEvaluation c (coordinates z) 0 (coord_zero z) (toChart R 0 p) =
      Polynomial.eval₂RingHom c z ((chartIso R 0).symm ((chartIso R 0) p))
    rw [AlgEquiv.symm_apply_apply]
    exact h
  unfold affinePoint affineChart
  rw [he, ← Category.assoc]
  congr 1
  change spMap ((Polynomial.eval₂RingHom c z).comp (toPoly R 0).toRingHom) =
    spMap (Polynomial.eval₂RingHom c z) ≫ spMap (toPoly R 0).toRingHom
  rw [← Spec.map_comp]
  rfl

/-- An integral affine coordinate agrees with its generic-fibre point. -/
theorem lineMap_point {K : Type} [Field K] (c : R →+* K) (z : R) :
    spMap (c.comp (Polynomial.evalRingHom z)) ≫ affineChart R 0 =
      (linePoint K (c z)).val ≫ lineMap c := by
  change _ = affinePoint (algebraMap K K) (c z) ≫ lineMap c
  rw [affinePoint_chart, Category.assoc, affineChart_base, ← Category.assoc, ← Spec.map_comp]
  congr 1
  congr 1
  apply Polynomial.ringHom_ext
  · intro r
    change c ((C r).eval z) = Polynomial.eval₂ (algebraMap K K) (c z) ((C r).map c)
    simp
  · change c ((X : R[X]).eval z) = Polynomial.eval₂ (algebraMap K K) (c z) ((X : R[X]).map c)
    simp

end A245046.Ambient
#print axioms A245046.Ambient.lineMap_pullback
#print axioms A245046.Ambient.lineMap_point
