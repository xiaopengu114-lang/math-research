import Integral
import Rational
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Evaluation
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Algebra
open Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1200000
noncomputable section
namespace A245046.Ambient

theorem cut {A : Type} [CommRing A] {Y : Scheme.{0}} (j : sp A ⟶ Y) [IsDominant j]
    {Z : Set Y} (hc : IsClosed Z) (hne : Z ≠ Set.univ) :
    ∃ P : A, P ≠ 0 ∧ ∀ {K : Type} [Field K] (v : A →+* K), v P ≠ 0 →
      supp (spMap v ≫ j) ∉ Z := by
  have hc' : IsClosed (j ⁻¹' Z : Set (PrimeSpectrum A)) := hc.preimage j.continuous
  obtain ⟨s,hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp hc'
  have ex : ∃ P ∈ s, P ≠ 0 := by
    by_contra! hh
    apply hne
    apply Set.eq_univ_of_univ_subset
    rw [← j.denseRange.closure_range]
    apply closure_minimal _ hc
    rintro _ ⟨x,rfl⟩
    change x ∈ j ⁻¹' Z
    apply (Set.ext_iff.mp hs x).mpr
    intro P hp
    rw [hh P hp]
    exact Ideal.zero_mem _
  obtain ⟨P,hp,hP⟩ := ex
  refine ⟨P,hP,?_⟩
  intro K inst v hv h
  change spMap v (IsLocalRing.closedPoint K) ∈ j ⁻¹' Z at h
  replace h := (Set.ext_iff.mp hs _).mp h
  have h0 : v P ∈ (IsLocalRing.closedPoint K).asIdeal := h hp
  change v P ∈ IsLocalRing.maximalIdeal K at h0
  rw [IsLocalRing.maximalIdeal_eq_bot] at h0
  exact hv h0

variable {K : Type} [Field K]
theorem eval_open (x : K) :
    spMap (evalRingHom x) ≫ openLine K = (linePoint K x).val := by
  have he : (aeval x).comp (toPoly K 0) =
      projectiveChartEvaluationAlg (R := K) (n := 1) (coordinates x) 0 (coord_zero x) := by
    apply projectiveChartAlgebra_ext (n := 1)
    intro i
    rw [AlgHom.comp_apply,chart_coord,projectiveChartEvaluationAlg_coordinate]
    fin_cases i
    · exact map_one _
    · exact aeval_X _
  unfold openLine
  rw [← Category.assoc, ← Spec.map_comp]
  change spMap ((evalRingHom x).comp (toPoly K 0).toRingHom) ≫ _ = _
  have hr : (evalRingHom x).comp (toPoly K 0).toRingHom =
      projectiveChartEvaluation (n := 1) (algebraMap K K) (coordinates x) 0 (coord_zero x) := by
    ext r
    exact DFunLike.congr_fun he r
  rw [hr]
  rfl

def ev₂ (x y : K) : (K[X])[X] →+* K := (evalRingHom y).comp (evalRingHom (C x))

theorem ev₂_fst (x y : K) :
    (ev₂ x y).comp (mapRingHom (algebraMap K K[X])) = evalRingHom x := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [ev₂, algebraMap_eq]
  · simp [ev₂]

theorem ev₂_snd (x y : K) :
    (ev₂ x y).comp (C : K[X] →+* (K[X])[X]) = evalRingHom y := by
  exact RingHom.ext fun p => by simp [ev₂]

theorem chart2 (K : Type) [Field K] :
    ∃ j : sp (K[X])[X] ⟶ surface K, IsDominant j ∧
      ∀ x y : K, spMap (ev₂ x y) ≫ j = (surfacePoint K x y).val := by
  obtain ⟨j,hj,hj',_,_⟩ := denseSurface K
  refine ⟨j,inferInstance,fun x y => ?_⟩
  change _ = pairPoint _ x y
  apply pullback.hom_ext
  · rw [Category.assoc,hj,← Category.assoc,← Spec.map_comp,pairPoint,pullback.lift_fst]
    change spMap ((ev₂ x y).comp (mapRingHom (algebraMap K K[X]))) ≫ _ = _
    rw [ev₂_fst,eval_open]
    rfl
  · rw [Category.assoc,hj',← Category.assoc,← Spec.map_comp,pairPoint,pullback.lift_snd]
    change spMap ((ev₂ x y).comp (C : K[X] →+* (K[X])[X])) ≫ _ = _
    rw [ev₂_snd,eval_open]
    rfl

theorem supp_lift [NumberField K] {Y : Scheme.{0}} {π : Y ⟶ sp K} (x : Pt π K) :
    supp (RationalPoint.lift x).val = supp x.val := by
  change x.val (spMap (algebraMap K (AlgebraicClosure K))
    (IsLocalRing.closedPoint (AlgebraicClosure K))) = x.val (IsLocalRing.closedPoint K)
  exact congrArg (fun t => x.val t) (Subsingleton.elim _ _)

theorem avoid_line {Z : Set (line goldenField)} (hc : IsClosed Z) (hne : Z ≠ Set.univ) :
    ∃ P : ℝ[X], P ≠ 0 ∧ ∀ x : goldenField, P.eval (emb x) ≠ 0 →
      supp (RationalPoint.lift (linePoint goldenField x)).val ∉ Z := by
  obtain ⟨p,hp,h⟩ := cut (openLine goldenField) hc hne
  refine ⟨p.map emb, Polynomial.map_ne_zero hp,?_⟩
  intro x hx
  rw [supp_lift, ← eval_open]
  apply h
  rw [eval_map_apply] at hx
  exact fun e => hx (by rw [show p.eval x = 0 from e,map_zero])

theorem avoid_surface {Z : Set (surface goldenField)} (hc : IsClosed Z) (hne : Z ≠ Set.univ) :
    ∃ P : (ℝ[X])[X], P ≠ 0 ∧ ∀ x y : goldenField,
      (P.eval (C (emb x))).eval (emb y) ≠ 0 →
      supp (RationalPoint.lift (surfacePoint goldenField x y)).val ∉ Z := by
  obtain ⟨j,_,hj⟩ := chart2 goldenField
  obtain ⟨p,hp,h⟩ := cut j hc hne
  let f : goldenField[X] →+* ℝ[X] := mapRingHom emb
  have hf : Function.Injective f := Polynomial.map_injective emb emb.injective
  refine ⟨p.map f,fun e => hp (Polynomial.map_injective f hf (e.trans (Polynomial.map_zero _).symm)),?_⟩
  intro x y hxy
  rw [supp_lift,← hj]
  apply h
  have he : C (emb x) = f (C x) := by simp [f]
  rw [he, eval_map_apply] at hxy
  change ((p.eval (C x)).map emb).eval (emb y) ≠ 0 at hxy
  rw [eval_map_apply] at hxy
  exact fun e => hxy (by rw [show (p.eval (C x)).eval y = 0 from e,map_zero])

end A245046.Ambient
#print axioms A245046.Ambient.avoid_line
#print axioms A245046.Ambient.avoid_surface
