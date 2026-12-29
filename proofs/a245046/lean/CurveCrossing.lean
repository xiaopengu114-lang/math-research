import Integral
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.KrullDimension.LocalRing
import Mathlib.Algebra.Polynomial.FieldDivision

noncomputable section
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Evaluation
open A245046.Ambient Polynomial
open scoped Classical
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1600000

namespace A245046

/-- In a local PID, a nonzero reduced divisor has simple normal crossings.
At the generic point the ring is a field, and the boundary ideal is the unit
ideal. Otherwise its only possibilities are the maximal and unit ideals. -/
theorem crossing_localPID {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsPrincipalIdealRing R] (I : Ideal R) (hn : I ≠ ⊥) (hr : I.IsRadical) : Crossing I := by
  by_cases hF : IsField R
  · have hm := IsLocalRing.isField_iff_maximalIdeal_eq.mp hF
    have hI : I = ⊤ := by
      by_contra h
      have hle := IsLocalRing.le_maximalIdeal h
      rw [hm] at hle
      exact hn (le_bot_iff.mp hle)
    refine ⟨Fin 0, inferInstance, Fin.elim0, fun a _ _ => Fin.elim0 a, ?_, ?_, 0,
      Fin.elim0, fun a _ _ => Fin.elim0 a, ?_⟩
    · rw [hm, Set.range_eq_empty, Ideal.span_empty]
    · rw [ringKrullDim_eq_zero_of_isField hF]; simp
    · rw [hI]; simp [Ideal.span_singleton_one]
  · let m := IsLocalRing.maximalIdeal R
    let z : Fin 1 → R := fun _ => Submodule.IsPrincipal.generator m
    have hd := IsPrincipalIdealRing.ringKrullDim_eq_one R hF
    refine ⟨Fin 1, inferInstance, z, fun _ _ _ => Subsingleton.elim _ _, ?_, ?_, ?_⟩
    · change m = Ideal.span (Set.range z)
      rw [show Set.range z = {Submodule.IsPrincipal.generator m} from Set.range_const,
        Ideal.span_singleton_generator]
    · rw [hd]; simp
    · by_cases hI : I = ⊤
      · refine ⟨0, Fin.elim0, fun a _ _ => Fin.elim0 a, ?_⟩
        rw [hI]; simp [Ideal.span_singleton_one]
      · let g := Submodule.IsPrincipal.generator I
        have hg : g ≠ 0 := by
          intro e
          exact hn (by rw [← Ideal.span_singleton_generator I, show Submodule.IsPrincipal.generator I = 0 from e,
            Ideal.span_singleton_eq_bot.mpr rfl])
        have hle := (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp hd).2 g hg
        rw [show Ideal.span {g} = I from Ideal.span_singleton_generator I, hr.radical] at hle
        have he : I = m := le_antisymm (IsLocalRing.le_maximalIdeal hI) hle
        refine ⟨1, id, Function.injective_id, ?_⟩
        rw [he]
        simp [z]

/-- The image of an affine ideal in a stalk is independent of the choice of
affine neighborhood. This is the restriction compatibility of ideal sheaves. -/
theorem idealGerm_eq_of_le {X : Scheme.{0}} (I : X.IdealSheafData) {U V : X.affineOpens}
    (h : U ≤ V) (x : X) (hx : x ∈ U.1) :
    (I.ideal U).map (X.presheaf.germ U x hx).hom =
      (I.ideal V).map (X.presheaf.germ V x (h hx)).hom := by
  rw [← I.map_ideal h, Ideal.map_map]
  congr 1
  exact congrArg CommRingCat.Hom.hom (X.presheaf.germ_res (homOfLE h) x hx)

/-- The supremum used in the upstream definition really is the localization
image of the ideal on any affine neighborhood. -/
theorem idealAt_eq_affine {X : Scheme.{0}} (I : X.IdealSheafData) (U : X.affineOpens)
    (x : X) (hx : x ∈ U.1) : idealAt I x = (I.ideal U).map (X.presheaf.germ U x hx).hom := by
  unfold idealAt
  apply le_antisymm
  · apply iSup_le
    intro V
    apply iSup_le
    intro hxV
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (a := x) (show x ∈ (U.1 ⊓ V.1 : X.Opens) from ⟨hx,hxV⟩) (U.1 ⊓ V.1).isOpen
    let W' : X.affineOpens := ⟨W,hW⟩
    have hWU : W' ≤ U := fun y hy => (hWV hy).1
    have hWV' : W' ≤ V := fun y hy => (hWV hy).2
    rw [← idealGerm_eq_of_le I hWV' x hxW, idealGerm_eq_of_le I hWU x hxW]
  · apply le_iSup_of_le U
    exact le_iSup (fun hx' : x ∈ U.1 => (I.ideal U).map (X.presheaf.germ U x hx').hom) hx

/-- A proper closed set intersects a nonempty affine open in a proper closed
subset of that affine open, on an integral scheme. Its vanishing ideal is
therefore nonzero. -/
theorem affine_vanishing_nonzero {X : Scheme.{0}} [IsIntegral X]
    (Z : TopologicalSpace.Closeds X) (hZ : (Z : Set X) ≠ Set.univ)
    (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    (Scheme.IdealSheafData.vanishingIdeal Z).ideal U ≠ ⊥ := by
  intro he
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at he
  let v : Set (PrimeSpectrum Γ(X,U)) := U.2.fromSpec ⁻¹' (Z : Set X)
  have hc : IsClosed v := Z.isClosed.preimage U.2.fromSpec.continuous
  have hv : PrimeSpectrum.vanishingIdeal v = ⊥ := he
  have hpre : v = Set.univ := calc
    v = closure v := hc.closure_eq.symm
    _ = PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal v) :=
      (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure v).symm
    _ = Set.univ := by rw [hv, PrimeSpectrum.zeroLocus_bot]
  have hUZ : (U.1 : Set X) ⊆ Z := by
    rw [← IsAffineOpen.range_fromSpec]
    rintro _ ⟨y,rfl⟩
    have hy : y ∈ v := by rw [hpre]; trivial
    exact hy
  have hcl := closure_minimal hUZ Z.isClosed
  rw [(U.1.isOpen.dense ⟨x,hx⟩).closure_eq] at hcl
  exact hZ (Set.eq_univ_of_univ_subset hcl)

/-- If the affine neighborhood of a point has a principal ideal coordinate
ring, the nonzero reduced closed divisor has a crossing at that point. -/
theorem crossing_vanishing_of_affinePID {X : Scheme.{0}} [IsIntegral X]
    (Z : TopologicalSpace.Closeds X) (hZ : (Z : Set X) ≠ Set.univ)
    (U : X.affineOpens) (x : X) (hx : x ∈ U.1) [IsPrincipalIdealRing Γ(X,U)] :
    Crossing (idealAt (Scheme.IdealSheafData.vanishingIdeal Z) x) := by
  letI : Nonempty U.1 := ⟨x,hx⟩
  let I := (Scheme.IdealSheafData.vanishingIdeal Z).ideal U
  let p := (U.2.primeIdealOf ⟨x,hx⟩).asIdeal
  letI : p.IsPrime := (U.2.primeIdealOf ⟨x,hx⟩).isPrime
  letI : Algebra Γ(X,U) (O x) := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x,hx⟩
  letI : IsLocalization.AtPrime (O x) p := U.2.isLocalization_stalk ⟨x,hx⟩
  letI : IsPrincipalIdealRing (O x) := ⟨fun J => by
    have h := IsLocalization.map_under p.primeCompl (O x) J
    rw [← h]
    exact (IsPrincipalIdealRing.principal (J.under Γ(X,U))).map_ringHom _⟩
  have hn : I ≠ ⊥ := affine_vanishing_nonzero Z hZ U x hx
  have hr : I.IsRadical := by
    dsimp [I]
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  rw [idealAt_eq_affine _ U x hx]
  change Crossing (I.map (algebraMap Γ(X,U) (O x)))
  apply crossing_localPID
  · intro he
    have inj := IsLocalization.injective (O x) p.primeCompl_le_nonZeroDivisors
    exact hn ((Ideal.map_eq_bot_iff_of_injective inj).mp he)
  · apply Ideal.radical_eq_iff.mp
    rw [← IsLocalization.map_radical p.primeCompl (O x), hr.radical]

/-- Every proper closed subset of the projective line with its reduced
vanishing ideal has simple normal crossings in the upstream sense. -/
theorem projectiveLine_vanishingIdeal_snc (K : Type) [Field K]
    (Z : TopologicalSpace.Closeds (line K)) (hZ : (Z : Set (line K)) ≠ Set.univ) :
    HasSimpleNormalCrossings (Scheme.IdealSheafData.vanishingIdeal Z) := by
  intro x
  let i := (cover K).idx x
  let f := standardChart K i
  letI : IsOpenImmersion f := (cover K).map_prop i
  let U : (line K).affineOpens := ⟨f.opensRange,isAffineOpen_opensRange f⟩
  have hx : x ∈ U.1 := (cover K).covers x
  let e : K[X] ≃+* Γ(line K,U) := (chartIso K i).toRingEquiv.trans
    ((Scheme.ΓSpecIso (.of (projectiveChartRing K 1 i))).symm ≪≫
      IsOpenImmersion.ΓIsoTop f).commRingCatIsoToRingEquiv
  letI : IsPrincipalIdealRing Γ(line K,U) := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  exact crossing_vanishing_of_affinePID Z hZ U x hx

theorem projectiveLine_vanishing_snc (K : Type) [Field K]
    (Z : Set (line K)) (hZ : IsClosed Z) (hProp : Z ≠ Set.univ) :
    HasSimpleNormalCrossings (vanishing Z) := by
  have he : (TopologicalSpace.Closeds.closure Z) = ⟨Z,hZ⟩ := by
    ext x
    exact Iff.of_eq (congrArg (fun s : Set (line K) => x ∈ s) hZ.closure_eq)
  unfold vanishing
  rw [he]
  exact projectiveLine_vanishingIdeal_snc K ⟨Z,hZ⟩ hProp

end A245046

#print axioms A245046.projectiveLine_vanishing_snc
