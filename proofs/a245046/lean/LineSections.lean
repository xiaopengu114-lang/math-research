import Systems
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
import OAI.NumberTheory.Vojta.Comparison.Variety

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open A245046.Ambient
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000

namespace A245046
namespace LineSections

local notation "K" => goldenField
local notation "P" => Ambient.line K
local notation "Q" => Ambient.surface K
local notation "π" => Ambient.projection K
local notation "ρ" => Ambient.structureMap K

/-- The comparison morphism from the native relative Proj to absolute
projective space, with its scheme-theoretic embedding and coordinates
on the affine chart. -/
structure LineProjection where
  g : P ⟶ PSpace (Fin 2)
  embedded : IsClosedImmersion (prod.lift π g)
  coordinates (z : K) : PSpace.Rep (g.pt (schemePoint (linePoint K z)))
    (Ambient.coordinates z)

def lineBundle (g : P ⟶ PSpace (Fin 2)) : (Ambient.line K).Line :=
  g.lineMap (PSpace.O1 (Fin 2))

def index (b : Bool) : Fin 2 := if b then 1 else 0

def lineRaw (g : P ⟶ PSpace (Fin 2)) (b : Bool) : (Ambient.line K).Raw :=
  g.rawMap (PSpace.X (index b))

theorem line_generates (g : P ⟶ PSpace (Fin 2)) :
    (lineBundle g).Generates (lineRaw g) := by
  have h := PSpace.generates_pull_X g
  refine ⟨fun b => h.reg _, fun x => ?_⟩
  obtain ⟨i, hi⟩ := h.exists_isUnit x
  have ei : i = 0 ∨ i = 1 := by omega
  rcases ei with rfl | rfl
  · exact ⟨false, hi⟩
  · exact ⟨true, hi⟩

theorem line_veryAmple (p : LineProjection) : (lineBundle p.g).IsVeryAmple π := by
  let := p.embedded
  exact ⟨Fin 2, inferInstance, p.g, inferInstance, .refl _⟩

theorem line_big (p : LineProjection) :
    Big π (Geometry.Bridge.sheaf (lineBundle p.g)) := by
  let : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace π
  have h := (line_veryAmple p).isAmple
  exact (Represents.big_iff π (represents_sheaf (lineBundle p.g))).mpr h.big

abbrev leftProjection : Q ⟶ P := pullback.fst π π
abbrev rightProjection : Q ⟶ P := pullback.snd π π

def surfaceBundle (g : P ⟶ PSpace (Fin 2)) : (Ambient.surface K).Line :=
  leftProjection.lineMap (lineBundle g) * rightProjection.lineMap (lineBundle g)

def surfaceRaw (g : P ⟶ PSpace (Fin 2)) (b : Bool × Bool) : (Ambient.surface K).Raw :=
  leftProjection.rawMap (lineRaw g b.1) * rightProjection.rawMap (lineRaw g b.2)

theorem surface_generates (g : P ⟶ PSpace (Fin 2)) :
    (surfaceBundle g).Generates (surfaceRaw g) :=
  ((line_generates g).pull leftProjection).mul ((line_generates g).pull rightProjection)

set_option maxHeartbeats 6000000 in
theorem surface_veryAmple (p : LineProjection) : (surfaceBundle p.g).IsVeryAmple ρ := by
  have h := line_veryAmple p
  have h' : (rightProjection.lineMap (lineBundle p.g)).IsVeryAmple leftProjection :=
    h.baseChange (p := rightProjection) (f' := leftProjection) (q := π)
      (IsPullback.of_hasPullback π π).flip
  change (leftProjection.lineMap (lineBundle p.g) * rightProjection.lineMap (lineBundle p.g)).IsVeryAmple
    (leftProjection ≫ π)
  rw [mul_comm]
  exact h'.comp h

theorem surface_big (p : LineProjection) :
    Big ρ (Geometry.Bridge.sheaf (surfaceBundle p.g)) := by
  let : CompactSpace Q := QuasiCompact.compactSpace_of_compactSpace ρ
  have h := (surface_veryAmple p).isAmple
  exact (Represents.big_iff ρ (represents_sheaf (surfaceBundle p.g))).mpr h.big

theorem line_values (p : LineProjection) (z : K) :
    ∃ a : K, a ≠ 0 ∧ (fun b => (schemePoint (linePoint K z)).eval (lineRaw p.g b)) =
      fun b => a * two z b := by
  let x := schemePoint (linePoint K z)
  have h := (PSpace.hasCoords_pull_X p.g).rep x
  obtain ⟨u,hu⟩ := (p.coordinates z).exists_unit_smul h
  refine ⟨(u : K), u.ne_zero, ?_⟩
  funext b
  have hb := congrFun hu (index b)
  change (u : K) * Ambient.coordinates z (index b) =
    x.eval (p.g.rawMap (PSpace.X (index b))) at hb
  cases b <;> simpa [index, lineRaw, two, x, Ambient.coordinates] using hb.symm

private theorem left_pt (x y : K) :
    leftProjection.pt (schemePoint (surfacePoint K x y)) =
      schemePoint (linePoint K x) := by
  apply Scheme.pt.ext
  change pairPoint (algebraMap K K) x y ≫ leftProjection =
    affinePoint (algebraMap K K) x
  exact pullback.lift_fst _ _ _

private theorem right_pt (x y : K) :
    rightProjection.pt (schemePoint (surfacePoint K x y)) =
      schemePoint (linePoint K y) := by
  apply Scheme.pt.ext
  change pairPoint (algebraMap K K) x y ≫ rightProjection =
    affinePoint (algebraMap K K) y
  exact pullback.lift_snd _ _ _

theorem surface_values (p : LineProjection) (x y : K) :
    ∃ a : K, a ≠ 0 ∧
      (fun b => (schemePoint (surfacePoint K x y)).eval (surfaceRaw p.g b)) =
        fun b => a * grid x y b := by
  obtain ⟨u,hu,he⟩ := line_values p x
  obtain ⟨v,hv,hf⟩ := line_values p y
  refine ⟨u*v, mul_ne_zero hu hv, ?_⟩
  funext b
  rw [surfaceRaw, map_mul, ← Scheme.pt.eval_pt leftProjection, ← Scheme.pt.eval_pt rightProjection,
    left_pt, right_pt, congrFun he b.1, congrFun hf b.2, grid]
  ring

/-- The two endpoint sections of every power of O(1), with their values
on powers of the golden ratio. -/
def curvePowerSections (p : LineProjection) (d : ℕ) :
    Sections (Geometry.Bridge.sheaf ((lineBundle p.g)^d)) P₁
      (fun t => two (alpha^(d*t))) where
  L := (lineBundle p.g)^d
  represents := represents_sheaf _
  s b := lineRaw p.g b ^ d
  regular b := ((line_generates p.g).reg b).pow d
  values t := by
    obtain ⟨a,ha,he⟩ := line_values p (alpha^t)
    refine ⟨a^d, pow_ne_zero _ ha, ?_⟩
    funext b
    change (schemePoint (linePoint K (alpha^t))).eval (lineRaw p.g b ^ d) = _
    rw [map_pow, congrFun he b, mul_pow]
    cases b
    · simp [two]
    · simp [two]
      rw [← pow_mul, Nat.mul_comm t d]
      exact Or.inl rfl

theorem curvePower_generates (p : LineProjection) (d : ℕ) :
    (curvePowerSections p d).L.Generates (curvePowerSections p d).s :=
  (line_generates p.g).pow d

/-- The four Segre coordinates generate O(1,1). -/
def surfaceSections (p : LineProjection) :
    Sections (Geometry.Bridge.sheaf (surfaceBundle p.g)) pairs four where
  L := surfaceBundle p.g
  represents := represents_sheaf _
  s := surfaceRaw p.g
  regular := (surface_generates p.g).reg
  values ij := surface_values p (alpha^ij.1) (alpha^ij.2)

theorem surfaceSections_generates (p : LineProjection) :
    (surfaceSections p).L.Generates (surfaceSections p).s :=
  surface_generates p.g

/-- Two selected sections of O(d,d), providing the required lower height
estimate for the surface. -/
def surfaceDiagonalSections (p : LineProjection) (d : ℕ) :
    Sections (Geometry.Bridge.sheaf ((surfaceBundle p.g)^d)) pairs
      (fun ij => two (alpha^(d*(ij.1+ij.2)))) where
  L := (surfaceBundle p.g)^d
  represents := represents_sheaf _
  s b := surfaceRaw p.g (b,b) ^ d
  regular b := ((surface_generates p.g).reg (b,b)).pow d
  values ij := by
    obtain ⟨a,ha,he⟩ := surface_values p (alpha^ij.1) (alpha^ij.2)
    refine ⟨a^d, pow_ne_zero _ ha, ?_⟩
    funext b
    change (schemePoint (surfacePoint K (alpha^ij.1) (alpha^ij.2))).eval
      (surfaceRaw p.g (b,b) ^ d) = _
    rw [map_pow, congrFun he (b,b), mul_pow]
    cases b
    · simp [two, grid]
    · simp [grid, two]
      rw [← pow_add, ← pow_mul, Nat.mul_comm (ij.1 + ij.2) d]
      exact Or.inl rfl

end LineSections
end A245046

#print axioms A245046.LineSections.line_big
#print axioms A245046.LineSections.surface_big
#print axioms A245046.LineSections.curvePowerSections
#print axioms A245046.LineSections.surfaceDiagonalSections



