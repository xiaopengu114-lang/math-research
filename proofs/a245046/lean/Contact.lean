import OAI.NumberTheory.Vojta.Statements
import Mathlib.RingTheory.Localization.AtPrime.Basic

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta NumberField
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num
noncomputable section
namespace A245046
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
  {π : X ⟶ sp K} {F : Type} [Field F] [NumberField F] [Algebra K F]
  {A : Type} [CommRing A]

/-- On a model chart, an equation on the generic divisor controls contact at
every good finite place. The chosen affine coordinates must extend integrally. -/
theorem model_contact (setup : Setup) [IsProper π] [IsIntegral X]
    (M : CountingModel π) (D : Set X) (j : sp A ⟶ M.Y) [IsOpenImmersion j]
    (g : A) (hD : j ⁻¹' (M.j '' D) ⊆ (PrimeSpectrum.zeroLocus {g} : Set (PrimeSpectrum A)))
    (x : Pt π F) (v : A →+* 𝓞 F)
    (ev : spMap ((algebraMap (𝓞 F) F).comp v) ≫ j = x.val ≫ M.j)
    (w : Primes F) (hw : Hit M D x w) : v g ∈ w.asIdeal := by
  obtain ⟨al,st,loc⟩ := setup.localization w
  let q := (algebraMap (𝓞 F) (dvr w)).comp v
  let y := spMap q ≫ j
  have eq : spMap (dvr w).subtype ≫ y = x.val ≫ M.j := by
    have e : (dvr w).subtype.comp q = (algebraMap (𝓞 F) F).comp v := by
      ext r
      exact (IsScalarTower.algebraMap_apply (𝓞 F) (dvr w) F (v r)).symm
    unfold y
    rw [← Category.assoc, ← Spec.map_comp]
    change spMap ((dvr w).subtype.comp q) ≫ j = _
    rw [e, ev]
  obtain ⟨good,z,ez,hz⟩ := hw
  have he : z = y := ((setup.arithmetic π).reduces M x |>.reduction w good).unique ez eq
  rw [he] at hz
  have hc : spMap q (IsLocalRing.closedPoint (dvr w)) ∈
      closure (j ⁻¹' (M.j '' D)) := j.isOpenMap.preimage_closure_subset_closure_preimage hz
  have hs := closure_minimal hD (PrimeSpectrum.isClosed_zeroLocus _)
  have hg : q g ∈ IsLocalRing.maximalIdeal (dvr w) := hs hc (Set.mem_singleton g)
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (dvr w) w.asIdeal (v g)).mp hg

end A245046
#print axioms A245046.model_contact
