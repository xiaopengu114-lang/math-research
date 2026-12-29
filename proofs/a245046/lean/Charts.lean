import Ambient
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Evaluation

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Evaluation
attribute [local instance] MvPolynomial.gradedAlgebra
namespace A245046.Ambient

variable {R A : Type} [CommRing R] [CommRing A]
abbrev coordinates (z : A) : Fin 2 → A := ![1,z]

theorem coord_zero (z : A) : coordinates z 0 = 1 := rfl

def standardChart (R : Type) [CommRing R] (i : Fin 2) :
    Spec (.of (projectiveChartRing R 1 i)) ⟶ line R :=
  Proj.awayι (grade R) (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X R i) Nat.zero_lt_one

def affinePoint (c : R →+* A) (z : A) : sp A ⟶ line R :=
  spMap (projectiveChartEvaluation (n := 1) c (coordinates z) 0 (coord_zero z)) ≫ standardChart R 0

theorem affinePoint_over (c : R →+* A) (z : A) :
    affinePoint c z ≫ projection R = spMap c := by
  have hchart := Proj.awayι_toSpecZero (grade R) (MvPolynomial.X (0 : Fin 2))
    (MvPolynomial.isHomogeneous_X R 0) Nat.zero_lt_one
  unfold affinePoint projection standardChart spMap
  rw [Category.assoc]
  conv_lhs =>
    rhs
    rw [← Category.assoc, hchart, ← Spec.map_comp]
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact projectiveChartEvaluation_constant (n := 1) c (coordinates z) 0 (coord_zero z) r

def pairPoint (c : R →+* A) (x y : A) : sp A ⟶ surface R :=
  pullback.lift (affinePoint c x) (affinePoint c y) (by rw [affinePoint_over,affinePoint_over])

theorem pairPoint_over (c : R →+* A) (x y : A) :
    pairPoint c x y ≫ structureMap R = spMap c := by
  unfold pairPoint structureMap
  rw [pullback.lift_fst_assoc, affinePoint_over]

variable (K : Type) [Field K]
def linePoint (x : K) : Pt (projection K) K :=
  ⟨affinePoint (algebraMap K K) x, affinePoint_over _ _⟩

def surfacePoint (x y : K) : Pt (structureMap K) K :=
  ⟨pairPoint (algebraMap K K) x y, pairPoint_over _ _ _⟩

end A245046.Ambient
#print axioms A245046.Ambient.pairPoint_over
#print axioms A245046.Ambient.affinePoint_over
