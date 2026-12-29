import ExplicitSurface
import Coordinates
import OAI.NumberTheory.Vojta.Comparison.WeilHeight
import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedBoundOfClosedPoints
import OAI.NumberTheory.Vojta.Geometry.Height.LinearSystems
import OAI.NumberTheory.Vojta.Geometry.Height.Center

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Vojta.Comparison
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000

namespace A245046
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ sp K}
  {I J : Type} [Finite J]

/-- The requested values of a finite linear system in the chosen fibre,
up to a common nonzero factor. -/
structure Sections (M : X.Modules) (x : I → Pt π K) (v : I → J → K) where
  L : X.Line
  represents : Represents L M
  s : J → X.Raw
  regular : ∀ j, L.Reg (s j)
  values : ∀ i : I, ∃ a : K, a ≠ 0 ∧
    (fun j => (schemePoint (x i)).eval (s j)) = fun j => a * v i j

variable [IsIntegral X] [IsProper π] {M : X.Modules} {x : I → Pt π K} {v : I → J → K}

theorem Sections.near (S : Sections M x v) (setup : Setup) :
    ∃ h : AlgPt π → ℝ, Weil M h ∧ ∃ f : X → ℝ, Geometry.IsWeil S.L f ∧
    ∃ C : ℝ, ∀ i, |h (RationalPoint.lift (x i)) - f (schemePoint (x i)).support| ≤ C := by
  obtain ⟨h,hh⟩ := ((setup.arithmetic π).weil M S.represents.line).height
  obtain ⟨f,hf,C,hC⟩ := Geometry.IsWeilHeight.near (S.represents.weil.mp hh)
  refine ⟨h,hh,f,hf,C,fun i => ?_⟩
  have he := hC (points (RationalPoint.lift (x i)))
  rw [Function.comp_apply, Equiv.symm_apply_apply] at he
  change |h (RationalPoint.lift (x i)) - f (supp (RationalPoint.lift (x i)).val)| ≤ C at he
  rw [Ambient.supp_lift] at he
  exact he

theorem Sections.lower (S : Sections M x v) (setup : Setup) (nz : ∀ i, v i ≠ 0) :
    ∃ h : AlgPt π → ℝ, Weil M h ∧ ∃ C : ℝ, ∀ i,
    projectiveHeight (v i) - C ≤ h (RationalPoint.lift (x i)) := by
  obtain ⟨h,hh,f,hf,C,hC⟩ := S.near setup
  obtain ⟨B,hB⟩ := Geometry.IsWeil.projective_le Geometry.centerSpec hf π S.regular
  refine ⟨h,hh,C+B,fun i => ?_⟩
  obtain ⟨a,ha,e⟩ := S.values i
  have n : (fun j => (schemePoint (x i)).eval (S.s j)) ≠ 0 := by
    rw [e]
    intro eq
    exact nz i (funext fun j => (mul_eq_zero.mp (congrFun eq j)).resolve_left ha)
  have t := hB (schemePoint (x i)) n
  rw [e,projectiveHeight_mul (Set.finite_range _) ha] at t
  linarith only [t,(abs_le.mp (hC i)).1]

theorem Sections.upper (S : Sections M x v) (setup : Setup) (gen : S.L.Generates S.s) :
    ∃ h : AlgPt π → ℝ, Weil M h ∧ ∃ C : ℝ, ∀ i,
    h (RationalPoint.lift (x i)) ≤ projectiveHeight (v i) + C := by
  obtain ⟨h,hh,f,hf,C,hC⟩ := S.near setup
  obtain ⟨B,hB⟩ := Geometry.IsWeil.projective Geometry.centerSpec hf π gen
  refine ⟨h,hh,C+B,fun i => ?_⟩
  obtain ⟨a,ha,e⟩ := S.values i
  have t := hB (schemePoint (x i))
  rw [e,projectiveHeight_mul (Set.finite_range _) ha] at t
  linarith only [(abs_le.mp t).2,(abs_le.mp (hC i)).2]

end A245046
#print axioms A245046.Sections.lower
#print axioms A245046.Sections.upper
