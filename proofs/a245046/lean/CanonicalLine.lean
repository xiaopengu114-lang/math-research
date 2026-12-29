import LineSections
import BaseLine
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Volume
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open Filter Topology
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3000000

namespace A245046
namespace CanonicalLine

section OneDifferential

variable {X S : Scheme.{0}} {f : X ⟶ S} (h : SmoothN f 1)

/-- Taking the determinant of a one-dimensional differential is linear. -/
def differential (x : X) (a : X.Os x) : X.Os x :=
  h.volume x (fun _ => a)

private def detLinear (x : X) : cotangent f x →ₗ[X.Os x] X.Os x :=
  (AlternatingMap.ofSubsingleton (X.Os x) (cotangent f x) (X.Os x) (0 : Fin 1)).symm
    (h.cot.volume x)

private theorem differential_eq (x : X) (a : X.Os x) :
    differential h x a = detLinear h x (cotangent.dx f x a) := rfl

theorem differential_one (x : X) : differential h x 1 = 0 := by
  rw [differential_eq]
  have ho : cotangent.dx f x 1 = 0 := Diff.dx_one _
  rw [ho, map_zero]

theorem differential_mul (x : X) (a b : X.Os x) :
    differential h x (a*b) =
      a * differential h x b + b * differential h x a := by
  simp only [differential_eq]
  have hm : cotangent.dx f x (a*b) = a • cotangent.dx f x b + b • cotangent.dx f x a :=
    Diff.dx_mul _ _ _
  simp only [hm,map_add,map_smul,smul_eq_mul]

theorem regAt_differential {x : X} {s : X.Raw} (hs : X.RegAt x s) :
    (canonical f).RegAt x (fun y => differential h y (s y)) :=
  h.cot.regAt_volume (fun (_ : Fin 1) => cotangent.regAt_dx f hs)

theorem isUnit_differential {x : X} {a : X.Os x} (ha : f.Chart x (fun (_ : Fin 1) => a)) :
    IsUnit (differential h x a) :=
  h.volume_chart ha

/-- On the intersection of the two coordinate charts the differential
transition is that of O(-2): if s r = t and t v = s, then
s² dr = -t² dv. -/
theorem weighted_differential_change (x : X) (s t r v : X.Os x)
    (hs : IsUnit s) (hr : s*r=t) (hv : t*v=s) :
    s^2 * differential h x r = -(t^2 * differential h x v) := by
  have hrv : r*v=1 := hs.mul_left_inj.mp (by
    calc
      (r*v)*s = (s*r)*v := by ring
      _ = 1*s := by rw [hr,hv,one_mul])
  have hd := differential_mul h x r v
  rw [hrv, differential_one] at hd
  have e : t^2*differential h x v + s^2*differential h x r = 0 := by
    calc
      _ = s*t*(r*differential h x v + v*differential h x r) := by
        calc
          _ = t*(s*r)*differential h x v + s*(t*v)*differential h x r := by rw [hr,hv,pow_two,pow_two]
          _ = _ := by ring
      _ = 0 := by rw [← hd,mul_zero]
  calc
    _ = (t^2*differential h x v + s^2*differential h x r) - t^2*differential h x v := by ring
    _ = _ := by rw [e,zero_sub]

include h in
/-- The two-chart gluing criterion for the canonical line of a projective
curve. Both charts have one coordinate and the coordinates are reciprocals
in the two trivializations of the generated line. -/
theorem canonical_of_two_charts (L : X.Line) (s t r v : X.Raw) (U V : X.Opens)
    (cover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hs : L.Reg s) (ht : L.Reg t)
    (hsU : ∀ x ∈ U, IsUnit (s x)) (htV : ∀ x ∈ V, IsUnit (t x))
    (hrU : X.RegOn U r) (hvV : X.RegOn V v)
    (chartU : ∀ x ∈ U, f.Chart x (fun (_ : Fin 1) => r x))
    (chartV : ∀ x ∈ V, f.Chart x (fun (_ : Fin 1) => v x))
    (transition : ∀ x ∈ U, x ∈ V → s x*r x=t x ∧ t x*v x=s x) :
    (canonical f).Isomorphic ((L^2)⁻¹) := by
  classical
  let a : X.Raw := s^2 * (fun x => differential h x (r x))
  let b : X.Raw := -(t^2 * (fun x => differential h x (v x)))
  let w : X.Raw := fun x => if x ∈ U then a x else b x
  have ha : (L^2 * canonical f).RegOn U a :=
    fun x hx => ((hs x).pow 2).mul (regAt_differential h (hrU x hx))
  have hb : (L^2 * canonical f).RegOn V b :=
    fun x hx => (((ht x).pow 2).mul (regAt_differential h (hvV x hx))).neg
  have hab (x : X) (hx : x ∈ U) (hy : x ∈ V) : a x = b x := by
    dsimp [a,b]
    exact weighted_differential_change h x (s x) (t x) (r x) (v x) (hsU x hx)
      (transition x hx hy).1 (transition x hx hy).2
  have hwU : (L^2 * canonical f).RegOn U w :=
    ha.congr U.isOpen (fun x hx => by
      have hu : x ∈ U := hx
      exact (ite_eq_left hu).symm)
  have hwV : (L^2 * canonical f).RegOn V w := hb.congr V.isOpen (fun x hx => by
    by_cases hy : x ∈ U
    · simp [w,hy,hab x hy hx]
    · simp [w,hy])
  have hw : (L^2 * canonical f).Reg w := fun x =>
    (cover x).elim (fun hx => hwU hx) (fun hx => hwV hx)
  have hwunit : IsUnit w := Pi.isUnit_iff.mpr (fun x => by
    by_cases hx : x ∈ U
    · simp only [w,ite_eq_left hx,a,Pi.mul_apply,Pi.pow_apply]
      exact ((hsU x hx).pow 2).mul (isUnit_differential h (chartU x hx))
    · have hy := (cover x).resolve_left hx
      simp only [w,ite_eq_right hx,b,Pi.neg_apply,Pi.mul_apply,Pi.pow_apply]
      exact (((htV x hy).pow 2).mul (isUnit_differential h (chartV x hy))).neg)
  let u := hwunit.unit
  have he : L^2 * canonical f = X.principalLine u :=
    Reg.eq_principalLine (show (L^2 * canonical f).Reg u.val from by rw [hwunit.unit_spec]; exact hw)
  refine isomorphic_iff.mpr ⟨u⁻¹, ?_⟩
  rw [map_inv, ← he, mul_inv]
  group

end OneDifferential

section Relative

open PSpace

variable (S : Scheme.{0})

abbrev space := S ⨯ PSpace (Fin 2)
abbrev proj : space S ⟶ S := prod.fst
abbrev absProj : space S ⟶ PSpace (Fin 2) := prod.snd

def tautological : (space S).Line := (absProj S).lineMap (PSpace.O1 (Fin 2))

def sectionRaw (i : Fin 2) : (space S).Raw := (absProj S).rawMap (PSpace.X i)

def coordinateRaw (i : Fin 2) : (space S).Raw :=
  (space S).rawOf (PSpace.relChart S i) (PSpace.relRatio S i (Ambient.second i))

theorem coordinate_regular (i : Fin 2) :
    (space S).RegOn (PSpace.relChart S i) (coordinateRaw S i) :=
  Scheme.regOn_rawOf _ _ _

theorem section_regular (i : Fin 2) : (tautological S).Reg (sectionRaw S i) :=
  (PSpace.generates_pull_X (absProj S)).reg i

theorem section_unit {i : Fin 2} {x : space S} (hx : x ∈ PSpace.relChart S i) :
    IsUnit (sectionRaw S i x) :=
  ((PSpace.isUnit_X i ((absProj S) x)).mpr hx).map ((absProj S).mapOs x)

theorem section_ratio (i : Fin 2) (x : space S) (hx : x ∈ PSpace.relChart S i) :
    sectionRaw S i x * coordinateRaw S i x = sectionRaw S (Ambient.second i) x := by
  unfold sectionRaw coordinateRaw
  rw [Scheme.rawOf_apply _ _ hx, PSpace.relRatio]
  have he := (absProj S).mapOs_germOs (PSpace.chart i) x hx (PSpace.ratio i (Ambient.second i))
  calc
    _ = (absProj S).rawMap (PSpace.X i) x *
        (absProj S).mapOs x ((PSpace (Fin 2)).germOs (PSpace.chart i) _ hx
          (PSpace.ratio i (Ambient.second i))) :=
      congrArg ((absProj S).rawMap (PSpace.X i) x * ·) he.symm
    _ = _ := (PSpace.hasCoords_pull_X (absProj S)).mul_germ_ratio i (Ambient.second i) x hx

private theorem second_unique (i j : Fin 2) (h : j ≠ i) : j = Ambient.second i := by
  fin_cases i <;> fin_cases j <;> simp_all [Ambient.second]

private def complementEquiv (i : Fin 2) : Fin 1 ≃ {j : Fin 2 // j ≠ i} where
  toFun _ := ⟨Ambient.second i, Ambient.second_ne i⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv j := Subtype.ext (second_unique i j.val j.property).symm

private theorem coordinate_pull (i : Fin 2) (y : 𝔸({j : Fin 2 // j ≠ i}; S)) :
    (PSpace.ofAffine S i).mapOs y (coordinateRaw S i ((PSpace.ofAffine S i) y)) =
      AffineSpace.raw S (⟨Ambient.second i, Ambient.second_ne i⟩ : {j : Fin 2 // j ≠ i}) y := by
  let a := PSpace.ofAffine S i
  have h : ⊤ ≤ a ⁻¹ᵁ PSpace.relChart S i := (PSpace.preimage_ofAffine S i).ge
  have hx : a y ∈ PSpace.relChart S i := h trivial
  unfold coordinateRaw
  rw [Scheme.rawOf_apply _ _ hx, AffineSpace.raw_apply, ← PSpace.ofAffine_ratio S i
    (⟨Ambient.second i, Ambient.second_ne i⟩ : {j : Fin 2 // j ≠ i})]
  rw [Scheme.Hom.mapOs_germOs]
  unfold Scheme.Hom.appLE
  rw [CommRingCat.comp_apply]
  exact (Scheme.germOs_res _ (homOfLE (PSpace.preimage_ofAffine S i).ge) y trivial
    ((PSpace.ofAffine S i).app (PSpace.relChart S i) (PSpace.relRatio S i (Ambient.second i)))).symm

theorem coordinate_chart (i : Fin 2) (x : space S) (hx : x ∈ PSpace.relChart S i) :
    (proj S).Chart x (fun (_ : Fin 1) => coordinateRaw S i x) := by
  rw [← PSpace.opensRange_ofAffine] at hx
  obtain ⟨y,rfl⟩ := hx
  have ch := (AffineSpace.chart y).reindex (complementEquiv i)
  have eq : (fun j : Fin 1 => AffineSpace.raw S ((complementEquiv i) j) y) =
      ((PSpace.ofAffine S i).mapOs y ∘ (fun _ : Fin 1 => coordinateRaw S i ((PSpace.ofAffine S i) y))) :=
    funext fun _ => (coordinate_pull S i y).symm
  change (𝔸({j : Fin 2 // j ≠ i}; S) ↘ S).Chart y
    (fun j : Fin 1 => AffineSpace.raw S ((complementEquiv i) j) y) at ch
  rw [eq, ← PSpace.ofAffine_fst] at ch
  exact Scheme.Hom.Chart.of_open ch

theorem cover_charts (x : space S) :
    x ∈ PSpace.relChart S (0 : Fin 2) ∨ x ∈ PSpace.relChart S (1 : Fin 2) := by
  obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart S x
  have e : i=0 ∨ i=1 := by omega
  rcases e with rfl | rfl
  · exact Or.inl hi
  · exact Or.inr hi

theorem relative_smoothN : SmoothN (proj S) 1 := by
  have h (x : space S) : ∃ i : Fin 2,
      (proj S).Chart x (fun (_ : Fin 1) => coordinateRaw S i x) := by
    obtain ⟨i,hi⟩ := PSpace.exists_mem_relChart S x
    exact ⟨i,coordinate_chart S i x hi⟩
  refine ⟨Scheme.Hom.smooth_iff_forall_smoothAt.mpr (fun x => ?_),fun x => ?_⟩
  · obtain ⟨i,hi⟩ := h x
    exact hi.smoothAt
  · obtain ⟨i,hi⟩ := h x
    simpa only [Nat.card_fin] using hi.rdim_eq

/-- The relative projective line has canonical bundle O(-2). -/
theorem relative_canonical :
    (canonical (proj S)).Isomorphic (((tautological S)^2)⁻¹) := by
  refine canonical_of_two_charts (relative_smoothN S) (tautological S)
    (sectionRaw S 0) (sectionRaw S 1) (coordinateRaw S 0) (coordinateRaw S 1)
    (PSpace.relChart S 0) (PSpace.relChart S 1) (cover_charts S)
    (section_regular S 0) (section_regular S 1)
    (fun x hx => section_unit S hx) (fun x hx => section_unit S hx)
    (coordinate_regular S 0) (coordinate_regular S 1)
    (coordinate_chart S 0) (coordinate_chart S 1) (fun x hx hy => ?_)
  exact ⟨section_ratio S 0 x hx,section_ratio S 1 x hy⟩

end Relative

/-- Transfer the canonical computation through the comparison isomorphism. -/
theorem native_canonical (p : LineSections.LineProjection)
    (hi : IsIso (prod.lift (Ambient.projection goldenField) p.g)) :
    (canonical (Ambient.projection goldenField)).Isomorphic
      (((LineSections.lineBundle p.g)^2)⁻¹) := by
  let S := sp goldenField
  let j := prod.lift (Ambient.projection goldenField) p.g
  let : IsIso j := hi
  let : Smooth (proj S) := (relative_smoothN S).smooth
  have pre := canonical_precomp (f := proj S) j ⟨1,(relative_smoothN S).rdim⟩
  have e : j ≫ proj S = Ambient.projection goldenField := prod.lift_fst _ _
  rw [e] at pre
  have pull := (relative_canonical S).pull j
  have hj : j ≫ absProj S = p.g := prod.lift_snd _ _
  have eq : j.lineMap (tautological S) = LineSections.lineBundle p.g := by
    unfold tautological LineSections.lineBundle
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap,hj]
  rw [map_inv,map_pow,eq] at pull
  exact pre.trans pull
end CanonicalLine
end A245046

#print axioms A245046.CanonicalLine.weighted_differential_change
#print axioms A245046.CanonicalLine.canonical_of_two_charts



#print axioms A245046.CanonicalLine.relative_canonical
#print axioms A245046.CanonicalLine.native_canonical



