import SurfaceSection
import Jacobian
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta Polynomial
open OAI.NumberTheory.Transcendence
noncomputable section
namespace A245046
variable {R : Type} [CommRing R]

theorem raw_map {A : Type} [CommRing A] (f : R →+* A) (a : R) :
    (spMap f).rawMap (Sp.raw a) = Sp.raw (f a) := by
  change (Sp.map f).rawMap (Sp.raw a) = Sp.raw (f a)
  simpa [Scheme.Hom.spCoord_def] using Scheme.Hom.spCoord_comp_map (𝟙 (Sp A)) f a

def switchSign (i j a b : Bool) := xor (i && !a) (j && !b)
def axis (i m : Bool) (x : R) : R := if m = i then 1 else x
def gridEntry (i j : Bool) (x y : R) (m n : Bool) := axis i m x * axis j n y

theorem quartic_scaling (B : ℕ) (a b : Bool) (l u r v w : R) :
    l^4 * quartic B a b u r v w = quartic B a b (l*u) (l*r) (l*v) (l*w) := by
  cases a <;> cases b <;> simp [quartic,flipSign,nsmul_eq_mul] <;> ring

theorem quartic_map {A : Type} [CommRing A] (f : R →+* A) (B : ℕ) (a b : Bool) (u r v w : R) :
    f (quartic B a b u r v w) = quartic B a b (f u) (f r) (f v) (f w) := by
  cases a <;> cases b <;> simp [quartic,flipSign,nsmul_eq_mul,map_ofNat]

set_option maxHeartbeats 3000000 in
theorem quartic_axes (B : ℕ) (a b i j : Bool) (x y : R) :
    let f := gridEntry i j x y
    let t := switchSign i j a b
    flipSign t 1 * quartic B a b (f false false) (f true false) (f false true) (f true true) =
      (x * y) * ((x^2 - flipSign a 1) * (y^2 - flipSign b 1) - flipSign t (5 * (B : R)) * x * y) := by
  cases a <;> cases b <;> cases i <;> cases j <;>
    simp [gridEntry,axis,quartic,switchSign,flipSign,nsmul_eq_mul] <;> ring

theorem flip_unit (a : Bool) : IsUnit (flipSign a (1 : R)) := by
  cases a <;> simp [flipSign]

theorem flip_sq (a : Bool) : (flipSign a (1 : R))^2 = 1 := by
  cases a <;> simp [flipSign]

theorem flip_map {A : Type} [CommRing A] (f : R →+* A) (a : Bool) (x : R) :
    f (flipSign a x) = flipSign a (f x) := by cases a <;> simp [flipSign]

end A245046
#print axioms A245046.quartic_axes
#print axioms A245046.raw_map

