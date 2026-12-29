import Sections
open AlgebraicGeometry CategoryTheory NumberField OAI.NumberTheory.Vojta Polynomial
open OAI.NumberTheory.Transcendence.Arith
open A245046.Ambient
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000
noncomputable section
namespace A245046

/-- Purely geometric data, without a choice of real-valued heights. -/
structure Polarization {X : Scheme.{0}} (π : X ⟶ sp goldenField) where
  D : X.IdealSheafData
  snc : HasSimpleNormalCrossings D
  A : X.Modules
  line : IsLine A
  big : Big π A
  model : CountingModel π

section
variable {X : Scheme.{0}} {π : X ⟶ sp goldenField} [IsIntegral X] [Smooth π] [IsProper π]

theorem compare_systems {I J : Type} [Finite J] (setup : Setup)
    (d : Polarization π) (x : I → Pt π goldenField)
    (m : I → ℕ) (coords : I → J → goldenField)
    (s : Sections (logCanonicalBundle π d.D) x (fun i => two (alpha^(m i))))
    (r : Sections d.A x coords) (gen : r.L.Generates r.s) :
    ∃ data : ProjectiveData π, data.D = d.D ∧ data.model = d.model ∧
    ∃ C : ℝ, ∀ i : I,
      (m i:ℝ) * Real.log phi / 2 - C ≤ data.adj (RationalPoint.lift (x i)) ∧
      data.ample (RationalPoint.lift (x i)) ≤ projectiveHeight (coords i) + C := by
  have nz (i : I) : two (alpha^(m i)) ≠ 0 := fun h => one_ne_zero (congrFun h false)
  obtain ⟨a,ha,R,hR⟩ := s.lower setup nz
  obtain ⟨b,hb,T,hT⟩ := r.upper setup gen
  have cross := ((setup.variety π).log inferInstance).snc _ d.snc
  refine ⟨⟨d.D,cross,d.A,d.line,d.big,d.model,a,b,ha,hb⟩,rfl,rfl,max R T,fun i => ?_⟩
  have hl := hR i
  rw [two_height,normalized_power] at hl
  exact ⟨(sub_le_sub_left (le_max_left _ _) _).trans hl,
    (hT i).trans (add_le_add_right (le_max_right _ _) _)⟩

end

def CurveSystems : Prop :=
  ∀ W : goldenField[X], Squarefree W → 0 < W.natDegree → W.eval 0 ≠ 0 →
  ∀ q : RK, q ≠ 0 → ∀ U : RK[X], U.map incK = C ((q : goldenField)^2) * W →
  ∃ d : Polarization (projection goldenField),
  ∃ c : ModelChart d.model d.D.support (X * U),
  (∀ z : RK, spMap (incK.comp (evalRingHom z)) ≫ c.j =
    (linePoint goldenField (incK z)).val ≫ d.model.j) ∧
  Nonempty (Sections (logCanonicalBundle (projection goldenField) d.D) P₁
    (fun t => two (alpha^(W.natDegree * t)))) ∧
  ∃ r : Sections d.A P₁ (fun t => two (alpha^t)), r.L.Generates r.s

theorem curve_systems (setup : Setup) (h : CurveSystems) : ExplicitCurve := by
  intro W hs hd h0 q hq U he
  obtain ⟨d,c,hc,⟨s⟩,r,hr⟩ := h W hs hd h0 q hq U he
  obtain ⟨data,eD,eM,L,hL⟩ := compare_systems setup d P₁
    (fun t => W.natDegree*t) _ s r hr
  refine ⟨data,?_⟩
  rw [eD,eM]
  refine ⟨c,hc,L,?_⟩
  intro t _
  dsimp only
  intro _
  obtain ⟨hl,hu⟩ := hL t
  rw [Nat.cast_mul] at hl
  rw [two_height,normalized_power] at hu
  exact ⟨by linarith only [hl],hu⟩

abbrev pairs (ij : ℕ × ℕ) := P₂ ij.1 ij.2
def four (ij : ℕ × ℕ) := grid (alpha^ij.1) (alpha^ij.2)
def SurfaceSystems : Prop :=
  ∀ B : ℕ, 0 < B → ∀ a b : Bool,
  ∃ d : Polarization (structureMap goldenField),
  ∃ c : ModelChart d.model d.D.support (boundary B a b),
    (∀ x y : RK, spMap (incK.comp (ev x y)) ≫ c.j =
      (surfacePoint goldenField (incK x) (incK y)).val ≫ d.model.j) ∧
    Nonempty (Sections (logCanonicalBundle (structureMap goldenField) d.D) pairs
      (fun ij => two (alpha^(2*(ij.1+ij.2))))) ∧
    ∃ r : Sections d.A pairs four, r.L.Generates r.s

theorem surface_systems (setup : Setup) (h : SurfaceSystems) : ExplicitSurface := by
  intro B hb
  choose d c hc hs hr using h B hb
  choose r gen using hr
  choose data eD eM L hL using fun a b => compare_systems setup (d a b) pairs
    (fun ij => 2*(ij.1+ij.2)) four (hs a b).some (r a b) (gen a b)
  obtain ⟨T,hT⟩ := (Set.finite_range (fun p : Bool × Bool => L p.1 p.2)).bddAbove
  refine ⟨T,fun a b => ⟨data a b,?_⟩⟩
  rw [eD,eM]
  refine ⟨c a b,hc a b,?_⟩
  intro i j _ _ _ _
  dsimp only
  intro _
  have ht : L a b ≤ T := hT ⟨(a,b),rfl⟩
  obtain ⟨hl,hu⟩ := hL a b (i,j)
  have hg := grid_height (alpha^i) (alpha^j)
  rw [normalized_power,normalized_power] at hg
  simp only [pairs, four,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hl hu
  constructor <;> linarith only [ht,hl,hu,hg]

end A245046
#print axioms A245046.curve_systems
#print axioms A245046.surface_systems
