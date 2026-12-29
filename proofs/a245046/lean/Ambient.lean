import OAI.NumberTheory.Vojta.Statements
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
The ambient schemes for the two specializations.
The description of the degree-zero piece follows the projective line
construction of OpenAI/math, AlgebraicGeometry/RelativeTriviality/ProjectiveLine.lean.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
attribute [local instance] MvPolynomial.gradedAlgebra

namespace A245046.Ambient
variable (R : Type) [CommRing R]

abbrev grade := MvPolynomial.homogeneousSubmodule (Fin 2) R
abbrev line : Scheme.{0} := Proj (grade R)

def scalar : R →+* grade R 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

instance scalar_iso : IsIso (CommRingCat.ofHom (scalar R)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun _ _ h => MvPolynomial.C_injective (Fin 2) R (congrArg Subtype.val h), ?_⟩
  intro p
  refine ⟨p.val.coeff 0, Subtype.ext ?_⟩
  exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr p.property)).symm

def projection : line R ⟶ sp R :=
  Proj.toSpecZero (grade R) ≫ Spec.map (CommRingCat.ofHom (scalar R))

instance properLine : IsProper (projection R) := by
  let _ : Algebra.FiniteType (grade R 0) (MvPolynomial (Fin 2) R) := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := scalar R)
    change (algebraMap R (MvPolynomial (Fin 2) R)).FiniteType
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : IsProper (Proj.toSpecZero (grade R)) := inferInstance
  have : IsIso (Spec.map (CommRingCat.ofHom (scalar R))) := inferInstance
  have : IsProper (Spec.map (CommRingCat.ofHom (scalar R))) := inferInstance
  unfold projection
  infer_instance

abbrev surface := pullback (projection R) (projection R)
def structureMap : surface R ⟶ sp R :=
  pullback.fst (projection R) (projection R) ≫ projection R

instance properSurface : IsProper (structureMap R) := by
  have : IsProper (pullback.fst (projection R) (projection R)) := inferInstance
  unfold structureMap
  infer_instance

end A245046.Ambient
#print axioms A245046.Ambient.properLine
#print axioms A245046.Ambient.properSurface
