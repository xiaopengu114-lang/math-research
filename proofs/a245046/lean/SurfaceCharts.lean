import ConcreteModels
import LineSections
import Mathlib.AlgebraicGeometry.PullbackCarrier

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Polynomial
open OAI.NumberTheory.Vojta
open A245046.Ambient
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 3000000

namespace A245046

private theorem range_iso_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso f] [IsOpenImmersion g] :
    Set.range (f ≫ g) = Set.range g :=
  congrArg (fun U : Z.Opens => (U : Set Z)) (Scheme.Hom.opensRange_comp_of_isIso f g)

namespace Ambient
variable (R : Type) [CommRing R]

theorem affineChart_range (i : Fin 2) :
    Set.range (affineChart R i) = (Proj.basicOpen (grade R) (MvPolynomial.X i) : Set (line R)) := by
  unfold affineChart
  rw [range_iso_comp]
  exact congrArg (fun U : (line R).Opens => (U : Set (line R))) (chart_opensRange R i)

theorem affineChart_cover (x : line R) :
    ∃ i : Fin 2, x ∈ Set.range (affineChart R i) := by
  let i : Fin 2 := (cover R).openCover.idx x
  have h := (cover R).openCover.covers x
  change x ∈ Set.range (standardChart R i) at h
  refine ⟨i,?_⟩
  unfold affineChart
  rwa [range_iso_comp]

variable {S : Type} [CommRing S]

theorem affineChart_preimage (c : R →+* S) (i : Fin 2) :
    Set.range (affineChart S i) = (lineMap c) ⁻¹' Set.range (affineChart R i) := by
  rw [affineChart_range, affineChart_range]
  change (↑(Proj.basicOpen (grade S) (MvPolynomial.X i)) : Set (line S)) =
    ↑((lineMap c) ⁻¹ᵁ Proj.basicOpen (grade R) (MvPolynomial.X i))
  unfold lineMap
  rw [Proj.map_preimage_basicOpen, gradeMap_X]

end Ambient

section Plane
variable (R : Type) [CommRing R]

abbrev planeBase := spMap (algebraMap R R[X])
abbrev planeXOver := spMap (mapRingHom (algebraMap R R[X]))
abbrev planeYOver := spMap (C : R[X] →+* (R[X])[X])

theorem planeCart : IsPullback (planeXOver R) (planeYOver R) (planeBase R) (planeBase R) :=
  (IntegralModel.squareRing R R[X]).flip

/-- The product of two standard affine charts of the projective line. -/
def planeChartOver (i j : Fin 2) : sp (R[X])[X] ⟶ surface R :=
  (planeCart R).isoPullback.hom ≫
    pullback.map (planeBase R) (planeBase R) (projection R) (projection R)
      (affineChart R i) (affineChart R j) (𝟙 (sp R))
      (by rw [Category.comp_id,affineChart_over])
      (by rw [Category.comp_id,affineChart_over])

instance planeChartOver_open (i j : Fin 2) : IsOpenImmersion (planeChartOver R i j) := by
  unfold planeChartOver
  infer_instance

theorem planeChartOver_fst (i j : Fin 2) :
    planeChartOver R i j ≫ pullback.fst (projection R) (projection R) =
      planeXOver R ≫ affineChart R i := by
  rw [planeChartOver,Category.assoc,pullback.map,pullback.lift_fst,← Category.assoc,
      IsPullback.isoPullback_hom_fst]

theorem planeChartOver_snd (i j : Fin 2) :
    planeChartOver R i j ≫ pullback.snd (projection R) (projection R) =
      planeYOver R ≫ affineChart R j := by
  rw [planeChartOver,Category.assoc,pullback.map,pullback.lift_snd,← Category.assoc,
      IsPullback.isoPullback_hom_snd]

theorem planeChartOver_range (i j : Fin 2) :
    Set.range (planeChartOver R i j) =
      (pullback.fst (projection R) (projection R)) ⁻¹' Set.range (affineChart R i) ∩
      (pullback.snd (projection R) (projection R)) ⁻¹' Set.range (affineChart R j) := by
  unfold planeChartOver
  rw [range_iso_comp, Scheme.Pullback.range_map]

variable {S : Type} [CommRing S] (c : R →+* S)

theorem planeX_base :
    planeXOver S ≫ spMap (mapRingHom c) =
      spMap (mapRingHom (mapRingHom c)) ≫ planeXOver R := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    simp [algebraMap_eq]
  · simp

theorem planeY_base :
    planeYOver S ≫ spMap (mapRingHom c) =
      spMap (mapRingHom (mapRingHom c)) ≫ planeYOver R := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  simp

theorem squareMap_fst {X Y S T : Scheme.{0}} {π : X ⟶ S} {p : Y ⟶ T}
    {f : X ⟶ Y} {r : S ⟶ T} (h : IsPullback f π p r) :
    IntegralModel.squareMap h ≫ pullback.fst p p = pullback.fst π π ≫ f := by
  rw [IntegralModel.squareMap,pullback.map,pullback.lift_fst]

theorem squareMap_snd {X Y S T : Scheme.{0}} {π : X ⟶ S} {p : Y ⟶ T}
    {f : X ⟶ Y} {r : S ⟶ T} (h : IsPullback f π p r) :
    IntegralModel.squareMap h ≫ pullback.snd p p = pullback.snd π π ≫ f := by
  rw [IntegralModel.squareMap,pullback.map,pullback.lift_snd]

theorem planeChartOver_base (i j : Fin 2) :
    planeChartOver S i j ≫ IntegralModel.squareMap (lineMap_pullback c) =
      spMap (mapRingHom (mapRingHom c)) ≫ planeChartOver R i j := by
  apply pullback.hom_ext
  · rw [Category.assoc,squareMap_fst,← Category.assoc,planeChartOver_fst,
      Category.assoc,affineChart_base,Category.assoc,planeChartOver_fst,
      ← Category.assoc,planeX_base,Category.assoc]
  · rw [Category.assoc,squareMap_snd,← Category.assoc,planeChartOver_snd,
      Category.assoc,affineChart_base,Category.assoc,planeChartOver_snd,
      ← Category.assoc,planeY_base,Category.assoc]

theorem planeChartOver_preimage (i j : Fin 2) :
    Set.range (planeChartOver S i j) =
      (IntegralModel.squareMap (lineMap_pullback c)) ⁻¹' Set.range (planeChartOver R i j) := by
  rw [planeChartOver_range,planeChartOver_range]
  ext x
  simp only [Set.mem_inter_iff,Set.mem_preimage]
  have hf : pullback.fst (projection R) (projection R) (IntegralModel.squareMap (lineMap_pullback c) x) =
      lineMap c (pullback.fst (projection S) (projection S) x) := by
    rw [← Scheme.Hom.comp_apply,squareMap_fst,Scheme.Hom.comp_apply]
  have hg : pullback.snd (projection R) (projection R) (IntegralModel.squareMap (lineMap_pullback c) x) =
      lineMap c (pullback.snd (projection S) (projection S) x) := by
    rw [← Scheme.Hom.comp_apply,squareMap_snd,Scheme.Hom.comp_apply]
  rw [hf,hg,affineChart_preimage R c i,affineChart_preimage R c j]
  rfl

end Plane

abbrev planeX := planeXOver goldenField
abbrev planeY := planeYOver goldenField

def planeChart (i j : Bool) : sp (goldenField[X])[X] ⟶ surface goldenField :=
  planeChartOver goldenField (LineSections.index i) (LineSections.index j)

instance planeChart_open (i j : Bool) : IsOpenImmersion (planeChart i j) := by
  unfold planeChart
  infer_instance

theorem planeChart_fst (i j : Bool) :
    planeChart i j ≫ LineSections.leftProjection =
      planeX ≫ affineChart goldenField (LineSections.index i) :=
  planeChartOver_fst goldenField _ _

theorem planeChart_snd (i j : Bool) :
    planeChart i j ≫ LineSections.rightProjection =
      planeY ≫ affineChart goldenField (LineSections.index j) :=
  planeChartOver_snd goldenField _ _

theorem planeChart_range (i j : Bool) :
    Set.range (planeChart i j) =
      LineSections.leftProjection ⁻¹' Set.range (affineChart goldenField (LineSections.index i)) ∩
      LineSections.rightProjection ⁻¹' Set.range (affineChart goldenField (LineSections.index j)) :=
  planeChartOver_range goldenField _ _

private theorem boolChart_cover (x : line goldenField) :
    ∃ b : Bool, x ∈ Set.range (affineChart goldenField (LineSections.index b)) := by
  obtain ⟨i,hi⟩ := affineChart_cover goldenField x
  have e : i = 0 ∨ i = 1 := by omega
  rcases e with rfl | rfl
  · exact ⟨false,hi⟩
  · exact ⟨true,hi⟩

theorem planeChart_cover (x : surface goldenField) :
    ∃ i j : Bool, x ∈ Set.range (planeChart i j) := by
  obtain ⟨i,hi⟩ := boolChart_cover (LineSections.leftProjection x)
  obtain ⟨j,hj⟩ := boolChart_cover (LineSections.rightProjection x)
  exact ⟨i,j,(planeChart_range i j).symm ▸ ⟨hi,hj⟩⟩

theorem planeChart_base :
    planeChart false false ≫ integersBase.productModel.j =
      spMap (mapRingHom (mapRingHom incK)) ≫ integersBase.chart :=
  planeChartOver_base RK incK 0 0

theorem planeChart_preimage :
    Set.range (planeChart false false) =
      integersBase.productModel.j ⁻¹' Set.range integersBase.chart :=
  planeChartOver_preimage RK incK 0 0

end A245046

#print axioms A245046.planeChart_open
#print axioms A245046.planeChart_cover
#print axioms A245046.planeChart_base
#print axioms A245046.planeChart_preimage

