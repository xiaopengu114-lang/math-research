import Golden
open AlgebraicGeometry CategoryTheory NumberField OAI.NumberTheory.Vojta
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num
noncomputable section

namespace A245046.RationalPoint
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}

abbrev minimalField (K : Type) [Field K] := (⊥ : IntermediateField K (AlgebraicClosure K))

def over (x : Pt π K) (F : Type) [Field F] [Algebra K F] : Pt π F :=
  ⟨spMap (algebraMap K F) ≫ x.val, by
    rw [Category.assoc, x.property]
    have e : spMap (algebraMap K K) = 𝟙 (sp K) := by
      change Spec.map (𝟙 (CommRingCat.of K)) = _
      exact Spec.map_id _
    rw [e,Category.comp_id]⟩

def lift (x : Pt π K) : AlgPt π := over x (AlgebraicClosure K)

def field (x : Pt π K) : FieldOfDefinition (lift x) where
  F := minimalField K
  num := by
    have h : FiniteDimensional ℚ (minimalField K) :=
      Module.Finite.trans K (minimalField K)
    exact { to_charZero := inferInstance, to_finiteDimensional := h }
  finite := inferInstance
  desc := over x (minimalField K)
  extends_eq := by
    change spMap _ ≫ spMap _ ≫ x.val = spMap _ ≫ x.val
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  minimal _ _ _ := bot_le

theorem degree (x : Pt π K) : Module.finrank K (field x).F = 1 :=
  IntermediateField.finrank_bot

theorem discriminant_fixed (x y : Pt π K) :
    normalizedLogDiscriminant (field x).F = normalizedLogDiscriminant (field y).F := rfl

def integerMap (x : Pt π K) : 𝓞 K →+* 𝓞 (field x).F :=
  algebraMap (𝓞 K) (𝓞 (field x).F)


end A245046.RationalPoint
#print axioms A245046.RationalPoint.degree
#print axioms A245046.RationalPoint.discriminant_fixed
