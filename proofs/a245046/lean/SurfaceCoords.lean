import SurfaceCharts
import ChartCoords
import BoundaryChart
import QuarticAxes
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence
open A245046.Ambient A245046.LineSections A245046.IntegralModel
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 450000
noncomputable section
namespace A245046
local notation "K" => goldenField
local notation "T" => Polynomial (Polynomial goldenField)

theorem axis_raw (i : Bool) :
    ∃ u : (sp K[X]).Rawˣ, ∀ m : Bool,
      u.val * (affineChart K (index i)).rawMap (lineRaw goldenProjection.g m) =
        Sp.raw (axis i m (X : K[X])) := by
  obtain ⟨u,hu⟩ := affineChart_hasCoords K (index i)
  refine ⟨u,fun m => ?_⟩
  have h := hu (index m)
  have eg : lineMap (Int.castRingHom K) = goldenProjection.g := by
    change lineMap (Int.castRingHom K) = lineMap (algebraMap ℤ K)
    congr 1
  rw [eg,Scheme.Hom.comp_rawMap] at h
  change u.val * (affineChart K (index i)).rawMap (lineRaw goldenProjection.g m) =
    Sp.raw (coords K (index i) (index m)) at h
  have he : coords K (index i) (index m) = axis i m X := by
    cases i <;> cases m <;> simp [coords,axis,index]
  rw [he] at h
  exact h

theorem plane_coordinates (i j : Bool) :
    ∃ u : (sp T).Rawˣ, ∀ m n : Bool,
      u.val * (planeChart i j).rawMap (surfaceRaw goldenProjection.g (m,n)) =
        Sp.raw (gridEntry i j (X : T) (C X) m n) := by
  obtain ⟨u,hu⟩ := axis_raw i
  obtain ⟨v,hv⟩ := axis_raw j
  let l := planeX.rawMap
  let r := planeY.rawMap
  refine ⟨Units.map l.toMonoidHom u * Units.map r.toMonoidHom v, fun m n => ?_⟩
  have hL : planeX.rawMap (Sp.raw (axis i m (X : K[X]))) = Sp.raw (axis i m (X : T)) := by
    unfold planeX planeXOver
    rw [raw_map]
    by_cases hh : m = i <;> simp [axis,hh]
  have hR : planeY.rawMap (Sp.raw (axis j n (X : K[X]))) = Sp.raw (axis j n (C X : T)) := by
    unfold planeY planeYOver
    rw [raw_map]
    by_cases hh : n = j <;> simp [axis,hh]
  change (l u.val * r v.val) * _ = _
  have hL' := congrArg (fun f : sp T ⟶ Ambient.line K =>
    f.rawMap (lineRaw goldenProjection.g m)) (planeChart_fst i j)
  simp only [Scheme.Hom.comp_rawMap, RingHom.comp_apply] at hL'
  rw [surfaceRaw,map_mul]
  dsimp only
  rw [hL']
  have hR' := congrArg (fun f : sp T ⟶ Ambient.line K =>
    f.rawMap (lineRaw goldenProjection.g n)) (planeChart_snd i j)
  simp only [Scheme.Hom.comp_rawMap, RingHom.comp_apply] at hR'
  rw [hR',mul_mul_mul_comm]
  unfold l r
  rw [← map_mul,← map_mul,hu,hv,hL,hR,gridEntry,map_mul]

theorem surface_unit_range (B : ℕ) (a b : Bool) (x : Ambient.surface K)
    (hu : IsUnit (surfaceSection goldenProjection B a b x)) :
    x ∈ Set.range (planeChart false false) := by
  unfold surfaceSection quartic at hu
  simp only [Pi.mul_apply, IsUnit.mul_iff] at hu
  have hv := hu.1.1
  unfold surfaceRaw at hv
  rw [Pi.mul_apply,IsUnit.mul_iff,Scheme.Hom.isUnit_rawMap,Scheme.Hom.isUnit_rawMap,
    line_unit_range,line_unit_range] at hv
  rw [planeChart_range]
  exact hv

def planePoly (B : ℕ) (a b i j : Bool) : T :=
  (X * C X) * ((X^2 - C (C (flipSign a (1 : K)))) *
    ((C X)^2 - C (C (flipSign b (1 : K)))) -
      C (C (flipSign (switchSign i j a b) (5 * (B : K)))) * X * C X)

theorem base_poly (B : ℕ) (a b : Bool) :
    mapRingHom (mapRingHom incK) (boundary B a b) = planePoly B a b false false := by
  have hs (i : Bool) : incK (sgn i) = flipSign i 1 := by cases i <;> simp [sgn,flipSign]
  have hC (r : RK) : mapRingHom (mapRingHom incK) (C (C r)) = C (C (incK r)) := by simp
  have hX : mapRingHom (mapRingHom incK) (X : R₂) = X := by simp
  have hY : mapRingHom (mapRingHom incK) (C X) = C X := by simp
  have ht : switchSign false false a b = false := by simp [switchSign]
  have hf (z : K) : flipSign false z = z := rfl
  simp only [boundary,G,planePoly,ht,hf,map_mul,map_pow,map_sub,map_ofNat,map_natCast,hC,hX,hY,hs,
    flip_map,map_one]

theorem quartic_pullback {F A R : Type} [CommRing F] [CommRing A] [CommRing R]
    (B : ℕ) (a b i j : Bool) (φ : A →+* R) (ψ : F[X][X] →+* R)
    (s : Bool × Bool → A) (u : Rˣ)
    (h : ∀ m n : Bool, u.val * φ (s (m,n)) = ψ (gridEntry i j X (C X) m n)) :
    ∃ v : Rˣ, v.val * φ (quartic B a b (s (false,false)) (s (true,false))
        (s (false,true)) (s (true,true))) =
      ψ ((X * C X) * ((X^2 - C (C (flipSign a (1 : F)))) *
        ((C X)^2 - C (C (flipSign b (1 : F)))) -
          C (C (flipSign (switchSign i j a b) (5 * (B : F)))) * X * C X)) := by
  let t := switchSign i j a b
  let e := flip_unit (R := R) t
  refine ⟨e.unit * u^4,?_⟩
  rw [Units.val_mul, Units.val_pow_eq_pow_val, IsUnit.unit_spec,mul_assoc]
  rw [quartic_map,quartic_scaling,h,h,h,h,← quartic_map]
  have he : flipSign t (1 : R) = ψ (flipSign t (1 : F[X][X])) := by
    rw [flip_map,map_one]
  rw [he,← map_mul]
  unfold t
  rw [quartic_axes B a b i j (X : F[X][X]) (C X)]
  apply congrArg ψ
  simp only [flip_map,map_one,map_mul,map_ofNat,map_natCast]

theorem surface_chart_equation (B : ℕ) (a b i j : Bool) :
    ∃ u : (sp T).Rawˣ, u.val * (planeChart i j).rawMap (surfaceSection goldenProjection B a b) =
      Sp.raw (planePoly B a b i j) := by
  obtain ⟨u,h⟩ := plane_coordinates i j
  exact quartic_pullback (F := K) B a b i j (planeChart i j).rawMap Sp.raw
    (surfaceRaw goldenProjection.g) u h

theorem surface_boundary (B : ℕ) (a b : Bool) :
    OnBoundary (surfaceCut integersBase B a b) (surfaceSection goldenProjection B a b) := by
  have h := surface_chart_equation B a b false false
  rw [← base_poly] at h
  exact @boundary_chart _ _ _ _ _ _ integersBase.productModel integersBase.chart (chartOpen integersBase) (planeChart false false)
    (mapRingHom (mapRingHom incK)) (boundary B a b) _ planeChart_base planeChart_preimage
      (surface_unit_range B a b) h
end A245046
#print axioms A245046.surface_boundary
#print axioms A245046.surface_chart_equation

#print axioms A245046.plane_coordinates
#print axioms A245046.surface_unit_range

