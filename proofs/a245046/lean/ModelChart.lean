import Contact
import Fixed
import Mathlib.RingTheory.Localization.Integral

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta NumberField Polynomial
open scoped nonZeroDivisors
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num
noncomputable section
namespace A245046
open RationalPoint
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ sp K} {A : Type} [CommRing A]

/-- A model chart with a polynomial vanishing on the part of the
generic divisor in the chart. -/
structure ModelChart (M : CountingModel π) (D : Set X) (f : A) where
  j : sp A ⟶ M.Y
  [imm : IsOpenImmersion j]
  eqn : j ⁻¹' (M.j '' D) ⊆ (PrimeSpectrum.zeroLocus {f} : Set (PrimeSpectrum A))

theorem at_rational (setup : Setup) [IsProper π] [IsIntegral X]
    {M : CountingModel π} {D : Set X} {f : A} (c : ModelChart M D f)
    (x : Pt π K) (v : A →+* 𝓞 K)
    (ev : spMap ((algebraMap (𝓞 K) K).comp v) ≫ c.j = x.val ≫ M.j)
    (w : Primes (RationalPoint.field x).F)
    (hw : OAI.NumberTheory.Vojta.Hit M D (RationalPoint.field x).desc w) :
    integerMap x (v f) ∈ w.asIdeal := by
  let F := (RationalPoint.field x).F
  let σ := algebraMap K F
  have h : (algebraMap (𝓞 F) F).comp ((integerMap x).comp v) =
      σ.comp ((algebraMap (𝓞 K) K).comp v) := by
    apply RingHom.ext
    intro r
    exact (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 F) F (v r)).symm.trans
      (IsScalarTower.algebraMap_apply (𝓞 K) K F (v r))
  have := c.imm
  refine model_contact setup M D c.j f c.eqn _ ((integerMap x).comp v) ?_ w hw
  rw [h]
  change Spec.map (CommRingCat.ofHom ((algebraMap (𝓞 K) K).comp v) ≫
    CommRingCat.ofHom σ) ≫ c.j = (spMap σ ≫ x.val) ≫ M.j
  rw [Spec.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun t => spMap σ ≫ t) ev

theorem clear_square (W : K[X]) :
    ∃ q : 𝓞 K, q ≠ 0 ∧ ∃ U : (𝓞 K)[X],
      U.map (algebraMap (𝓞 K) K) = C ((q : K)^2) * W := by
  obtain ⟨q,hq,eq⟩ := IsLocalization.integerNormalization_spec (𝓞 K)⁰ W
  refine ⟨q,nonZeroDivisors.ne_zero hq,
    C q * IsLocalization.integerNormalization (𝓞 K)⁰ W, ?_⟩
  rw [Polynomial.map_mul, map_C,eq, sq, map_mul, mul_assoc]
  apply congrArg (fun p : K[X] => C (q : K) * p)
  ext n
  rw [coeff_smul, coeff_C_mul]
  rfl

end A245046
#print axioms A245046.at_rational
#print axioms A245046.clear_square
