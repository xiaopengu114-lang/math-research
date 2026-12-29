import GeometricReduction
import LocalBoundary
import SurfaceSection
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence A245046.Ambient A245046.LineSections A245046.IntegralModel
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2600000
noncomputable section
namespace A245046
variable {Y : Scheme.{0}} {π : Y ⟶ sp goldenField}
variable {A D : Type} [CommRing A] [CommRing D]

theorem boundary_chart (M : CountingModel π) (j : sp A ⟶ M.Y) [IsOpenImmersion j]
    (f : sp D ⟶ Y) (c : A →+* D) (g : A) (s : Y.Raw)
    (comm : f ≫ M.j = spMap c ≫ j) (ran : Set.range f = M.j ⁻¹' Set.range j)
    (hu : ∀ x, IsUnit (s x) → x ∈ Set.range f)
    (he : ∃ u : (sp D).Rawˣ, u.val * f.rawMap s = Sp.raw (c g)) :
    OnBoundary (badSet M j g) s := by
  obtain ⟨u,he⟩ := he
  intro x
  change (¬ M.j x ∈ j '' (PrimeSpectrum.zeroLocus {g})ᶜ) ↔ _
  apply not_congr
  by_cases hx : x ∈ Set.range f
  · obtain ⟨z,rfl⟩ := hx
    have hz : M.j (f z) = j (spMap c z) := congrArg (fun k : sp D ⟶ M.Y => k z) comm
    rw [hz, ← f.isUnit_rawMap s z]
    have hmem : IsUnit (f.rawMap s z) ↔ c g ∉ z.asIdeal := by
      have hu' := Pi.isUnit_iff.mp u.isUnit z
      rw [← Sp.raw_unit_iff,← he,Pi.mul_apply,IsUnit.mul_iff]
      exact (and_iff_right hu').symm
    rw [hmem]
    constructor
    · rintro ⟨t,hg,ht⟩
      have e := j.isOpenEmbedding.injective ht
      subst t
      intro hh
      exact hg (Set.singleton_subset_iff.mpr hh)
    · intro hh
      exact ⟨spMap c z,fun h => hh (h (Set.mem_singleton g)),rfl⟩
  · constructor
    · rintro ⟨t,_,heq⟩
      rw [ran] at hx
      exact (hx ⟨t,heq⟩).elim
    · intro h
      exact (hx (hu x h)).elim

theorem line_unit_range (b : Bool) (x : Ambient.line goldenField) :
    IsUnit (lineRaw goldenProjection.g b x) ↔
      x ∈ Set.range (affineChart goldenField (index b)) := by
  let i := index b
  have he : PSpace.chart i = Proj.basicOpen (grade ℤ) (MvPolynomial.X i) :=
    congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj (PSpace.chart_ratio_eq_proj i i)).2)
  have hp : lineMap (algebraMap ℤ goldenField) ⁻¹ᵁ PSpace.chart i =
      (standardChart goldenField i).opensRange := by
    rw [he,chart_opensRange]
    unfold lineMap
    rw [Proj.map_preimage_basicOpen,gradeMap_X]
  unfold lineRaw
  rw [Scheme.Hom.isUnit_rawMap,PSpace.isUnit_X]
  change x ∈ (lineMap (algebraMap ℤ goldenField) ⁻¹ᵁ PSpace.chart i) ↔ _
  rw [hp]
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨(specChartIso goldenField i).hom z,?_⟩
    change ((specChartIso goldenField i).hom ≫ (specChartIso goldenField i).inv ≫
      standardChart goldenField i) z = _
    rw [Iso.hom_inv_id_assoc]
  · rintro ⟨z,rfl⟩
    exact ⟨(specChartIso goldenField i).inv z,rfl⟩
end A245046
#print axioms A245046.boundary_chart
#print axioms A245046.line_unit_range

