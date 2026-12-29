import Systems
import OAI.NumberTheory.Vojta.Main

namespace A245046
/-- This directly links the proved OAI result. The two geometric constructions
remain explicit premises of the current reduction. -/
theorem external_reduction (surface : SurfaceSystems) (curve : CurveSystems) :
    ∀ n : ℕ, 1 ≤ n → (catalogue n).Finite :=
  let setup := OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup
  explicit_reduction (@OAI.NumberTheory.Vojta.truncated_height_inequality) setup
    (surface_systems setup surface) (curve_systems setup curve)

end A245046
#print axioms A245046.external_reduction
#check A245046.external_reduction
