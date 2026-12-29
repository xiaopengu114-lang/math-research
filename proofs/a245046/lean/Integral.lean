import ChartSmooth
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.PolynomialAlgebra

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Evaluation
open Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1200000
namespace A245046.Ambient
variable (K : Type) [Field K]

theorem irreducibleLine : IrreducibleSpace (line K) := by
  let x : ProjectiveSpectrum (grade K) := ⟨⊥, Ideal.isPrime_bot, by
    intro h
    have hx := h (HomogeneousIdeal.mem_irrelevant_of_mem (grade K) Nat.zero_lt_one
      (MvPolynomial.isHomogeneous_X K (0 : Fin 2)))
    exact MvPolynomial.X_ne_zero (0 : Fin 2) hx⟩
  have h : closure ({x} : Set (ProjectiveSpectrum (grade K))) = ⊤ := by
    apply Set.eq_univ_of_forall
    intro y
    exact (ProjectiveSpectrum.le_iff_mem_closure (grade K) x y).mp
      ((ProjectiveSpectrum.as_ideal_le_as_ideal (grade K) x y).mp bot_le)
  change IrreducibleSpace (ProjectiveSpectrum (grade K))
  rw [irreducibleSpace_def, ← h, isIrreducible_iff_closure]
  exact isIrreducible_singleton

instance integralLine : IsIntegral (line K) := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨irreducibleLine K, ?_⟩
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _ (cover K).openCover]
  intro i
  change AlgebraicGeometry.IsReduced (sp (projectiveChartRing K 1 i))
  have : IsDomain (projectiveChartRing K 1 i) := (chartIso K i).symm.injective.isDomain (chartIso K i).symm.toRingEquiv.toRingHom
  infer_instance

def openLine : sp K[X] ⟶ line K :=
  spMap (toPoly K 0).toRingHom ≫ standardChart K 0

instance openImmersion : IsOpenImmersion (openLine K) := by
  have : IsIso (CommRingCat.ofHom (toPoly K 0).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (chartIso K 0).symm.bijective
  have : IsOpenImmersion (standardChart K 0) := by
    change IsOpenImmersion ((cover K).openCover.f (0 : Fin 2))
    exact (cover K).openCover.map_prop (0 : Fin 2)
  unfold openLine spMap
  infer_instance

theorem open_over : openLine K ≫ projection K = spMap (algebraMap K K[X]) := by
  rw [openLine, Category.assoc, chart_over]
  unfold spMap
  rw [← Spec.map_comp]
  congr 1
  ext x : 2
  exact (toPoly K 0).commutes x

instance dominant : IsSchemeTheoreticallyDominant (openLine K) := by
  have : IsDominant (openLine K) := by
    rw [isDominant_iff, DenseRange]
    exact ((openLine K).isOpenMap.isOpen_range).dense (Set.range_nonempty _)
  exact IsSchemeTheoreticallyDominant.of_isDominant _


theorem over_poly (S : Type) [CommRing S] [Algebra K S] :
    IsPullback (spMap (algebraMap S S[X])) (spMap (mapRingHom (algebraMap K S)))
      (spMap (algebraMap K S)) (spMap (algebraMap K K[X])) := by
  let := Polynomial.algebra K S
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout K S K[X] S[X])

theorem square :
    IsPullback (spMap (C : K[X] →+* (K[X])[X])) (spMap (mapRingHom (algebraMap K K[X])))
      (openLine K ≫ projection K) (openLine K ≫ projection K) := by
  rw [open_over]
  exact over_poly K K[X]

theorem promote {A B X Y S : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ S} {i : A ⟶ Y}
    {p : B ⟶ X} {q : B ⟶ A} (s : IsPullback p q f (i ≫ g))
    [Flat f] [IsSchemeTheoreticallyDominant i] [QuasiCompact i] :
    ∃ j : B ⟶ pullback f g, j ≫ pullback.fst _ _ = p ∧ j ≫ pullback.snd _ _ = q ≫ i ∧
      IsSchemeTheoreticallyDominant j ∧ QuasiCompact j := by
  have h := s.of_right' (IsPullback.of_hasPullback f g)
  exact ⟨_, IsPullback.lift_fst _ _ _ _, IsPullback.lift_snd _ _ _ _,
    IsSchemeTheoreticallyDominant.of_isPullback h.flip, MorphismProperty.of_isPullback h.flip inferInstance⟩

theorem integral_of_chart {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIntegral X]
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] : IsIntegral Y := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, IsSchemeTheoreticallyDominant.isReduced f⟩
  have ht := ((IrreducibleSpace.isIrreducible_univ X).image f f.continuous.continuousOn).closure
  rw [Set.image_univ, f.denseRange.closure_range] at ht
  exact (irreducibleSpace_def _).mpr ht

theorem denseSurface :
    ∃ j : sp (K[X])[X] ⟶ surface K,
      j ≫ pullback.fst _ _ = spMap (mapRingHom (algebraMap K K[X])) ≫ openLine K ∧
      j ≫ pullback.snd _ _ = spMap (C : K[X] →+* (K[X])[X]) ≫ openLine K ∧
      IsSchemeTheoreticallyDominant j ∧ QuasiCompact j := by
  have : Flat (openLine K ≫ projection K) := by infer_instance
  obtain ⟨i,hi,hi',di,ci⟩ := promote (square K)
  obtain ⟨j,hj,hj',dj,cj⟩ := promote (IsPullback.of_hasPullback (openLine K ≫ projection K)
    (projection K)).flip
  refine ⟨i ≫ j,?_,?_,inferInstance,inferInstance⟩
  · rw [Category.assoc,hj,hi']
  · rw [Category.assoc,hj',← Category.assoc,hi]

instance integralSurface : IsIntegral (surface K) := by
  obtain ⟨j,_,_,_,_⟩ := denseSurface K
  exact integral_of_chart j
end A245046.Ambient
#print axioms A245046.Ambient.integralLine
#print axioms A245046.Ambient.integralSurface
