import CurveSection
import ChartCoords
import BoundaryChart
import SurfaceCharts
import PlaneCrossing
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence A245046.Ambient A245046.LineSections A245046.IntegralModel
open scoped BigOperators
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 3000000

namespace A245046
local notation "K" => goldenField

private theorem reverse_sum (W : K[X]) :
    W.reverse = ∑ i ∈ Finset.range (W.natDegree+1), C (W.coeff i) * X^(W.natDegree-i) := by
  let r : K[X] →+ K[X] :=
    { toFun := fun p => p.reflect W.natDegree
      map_zero' := Polynomial.reflect_zero
      map_add' := fun p q => Polynomial.reflect_add p q W.natDegree }
  have h := congrArg r W.as_sum_range_C_mul_X_pow
  rw [map_sum] at h
  change W.reverse = ∑ i ∈ Finset.range (W.natDegree+1),
    (C (W.coeff i) * X^i).reflect W.natDegree at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [reflect_C_mul_X_pow, revAt_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

def curveChartPolynomial (W : K[X]) (i : Fin 2) : K[X] :=
  if i = 0 then X * W else X * W.reverse

private theorem normalized_eq (W : K[X]) (i : Fin 2) :
    coords K i 0 * coords K i 1 * ∑ j ∈ Finset.range (W.natDegree+1),
      C (W.coeff j) * ((coords K i 0)^(W.natDegree-j) * (coords K i 1)^j) =
    curveChartPolynomial W i := by
  fin_cases i
  · simp [coords, curveChartPolynomial, ← W.as_sum_range_C_mul_X_pow]
  · simp [coords, curveChartPolynomial, reverse_sum]

private theorem scale_homogeneous {A : Type} [CommRing A]
    (u a b : A) (d : ℕ) (c : ℕ → A) :
    u^(2+d) * (a*b*∑ i ∈ Finset.range (d+1), c i * (a^(d-i)*b^i)) =
      (u*a)*(u*b)*∑ i ∈ Finset.range (d+1), c i * ((u*a)^(d-i)*(u*b)^i) := by
  have hs : (∑ i ∈ Finset.range (d+1), c i * ((u*a)^(d-i)*(u*b)^i)) =
      u^d * ∑ i ∈ Finset.range (d+1), c i * (a^(d-i)*b^i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,mul_pow]
    calc
      _ = c i * (u^(d-i)*u^i)*(a^(d-i)*b^i) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]; ring
  rw [hs,pow_add]
  ring

private theorem coeff_chart (i : Fin 2) (r : K) :
    (affineChart K i).rawMap (curveCoeff r) = Sp.raw (C r) := by
  rw [curveCoeff, ← Scheme.Hom.comp_spCoord, affineChart_over]
  change (Sp.map (Polynomial.C : K →+* K[X])).spCoord r = _
  have h := Scheme.Hom.spCoord_comp_map (𝟙 (sp K[X])) (Polynomial.C : K →+* K[X]) r
  rw [Category.id_comp] at h
  have h0 : Scheme.Hom.spCoord (𝟙 (sp K[X])) (C r) = Sp.raw (C r) := by
    simp [Scheme.Hom.spCoord]
  exact h.trans h0

/-- The two native curve equations on the actual arithmetic-model charts,
up to a unit in the raw stalk functions. -/
theorem native_curve_chart (W : K[X]) (i : Fin 2) :
    ∃ u : (sp K[X]).Rawˣ,
      u.val * (affineChart K i).rawMap (curveSection goldenProjection W) =
        Sp.raw (curveChartPolynomial W i) := by
  obtain ⟨u,hu⟩ := affineChart_hasCoords K i
  have eg : lineMap (Int.castRingHom K) = goldenProjection.g := by
    change lineMap (Int.castRingHom K) = lineMap (algebraMap ℤ K)
    congr 1
  have h0 := hu 0
  have h1 := hu 1
  rw [eg, Scheme.Hom.comp_rawMap] at h0 h1
  change u.val * (affineChart K i).rawMap (lineRaw goldenProjection.g false) = Sp.raw (coords K i 0) at h0
  change u.val * (affineChart K i).rawMap (lineRaw goldenProjection.g true) = Sp.raw (coords K i 1) at h1
  refine ⟨u^(2+W.natDegree),?_⟩
  simp only [curveSection, Units.val_pow_eq_pow_val, map_mul, map_sum, map_pow]
  rw [scale_homogeneous, h0, h1]
  simp_rw [coeff_chart]
  simp only [← map_mul (Sp.raw : K[X] →+* (sp K[X]).Raw),
    ← map_pow (Sp.raw : K[X] →+* (sp K[X]).Raw),
    ← map_sum (Sp.raw : K[X] →+* (sp K[X]).Raw)]
  rw [normalized_eq]

private theorem squarefree_X_mul (W : K[X]) (hs : Squarefree W) (h0 : W.coeff 0 ≠ 0) :
    Squarefree (X * W) := by
  refine squarefree_mul_iff.mpr ⟨Polynomial.irreducible_X.isRelPrime_iff_not_dvd.mpr
    (fun h => h0 (Polynomial.X_dvd_iff.mp h)), Polynomial.irreducible_X.squarefree, hs⟩

private theorem reverse_degree_of_coeff (W : K[X]) (h0 : W.coeff 0 ≠ 0) :
    W.reverse.natDegree = W.natDegree := by
  rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (.inr h0), Nat.sub_zero]

private theorem reverse_reverse_of_coeff (W : K[X]) (h0 : W.coeff 0 ≠ 0) :
    W.reverse.reverse = W := by
  change W.reverse.reflect W.reverse.natDegree = W
  rw [reverse_degree_of_coeff W h0]
  exact Polynomial.reflect_reflect

/-- Reversal preserves squarefreeness when the constant term is nonzero. -/
theorem squarefree_reverse (W : K[X]) (hs : Squarefree W) (h0 : W.coeff 0 ≠ 0) :
    Squarefree W.reverse := by
  intro f hf
  obtain ⟨g,he⟩ := hf
  have hrf : f.reverse * f.reverse ∣ W := by
    refine ⟨g.reverse,?_⟩
    calc
      W = W.reverse.reverse := (reverse_reverse_of_coeff W h0).symm
      _ = (f*f*g).reverse := congrArg Polynomial.reverse he
      _ = _ := by rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_mul_of_domain]
  have hfu := hs f.reverse hrf
  have hn : W ≠ 0 := fun e => h0 (by rw [e,coeff_zero])
  have hf0 : f.coeff 0 ≠ 0 := by
    intro hfz
    have hz := congrArg (fun p : K[X] => p.coeff 0) he
    rw [Polynomial.coeff_zero_reverse, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
      hfz, zero_mul, zero_mul] at hz
    exact (Polynomial.leadingCoeff_ne_zero.mpr hn) hz
  have hfd : f.natDegree = 0 := (reverse_degree_of_coeff f hf0).symm.trans
    (Polynomial.natDegree_eq_zero_of_isUnit hfu)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hfd]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hf0)

/-- Each of the two affine polynomials generates a radical ideal. -/
theorem native_curve_polynomial_radical (W : K[X]) (hs : Squarefree W) (h0 : W.eval 0 ≠ 0)
    (i : Fin 2) : (Ideal.span {curveChartPolynomial W i}).IsRadical := by
  have h : W.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have hn : W ≠ 0 := fun e => h (by rw [e,coeff_zero])
  have hsf : Squarefree (curveChartPolynomial W i) := by
    fin_cases i
    · simpa [curveChartPolynomial] using squarefree_X_mul W hs h
    · have hr : W.reverse.coeff 0 ≠ 0 := by
        rw [Polynomial.coeff_zero_reverse]; exact Polynomial.leadingCoeff_ne_zero.mpr hn
      simpa [curveChartPolynomial] using squarefree_X_mul W.reverse (squarefree_reverse W hs h) hr
  exact isRadical_iff_span_singleton.mp hsf.isRadical

/-- The native section is reduced on the entire projective line. -/
theorem native_curve_reduced (W : K[X]) (hs : Squarefree W) (h0 : W.eval 0 ≠ 0) :
    ReducedSection (curveSection goldenProjection W) := by
  intro x
  obtain ⟨i,y,rfl⟩ := affineChart_cover K x
  let : y.asIdeal.IsPrime := y.isPrime
  have h := (A245046.PlaneCrossing.raw_chart_iff (affineChart K i) (curveSection goldenProjection W)
    (curveChartPolynomial W i) (native_curve_chart W i) y).2
  apply h.mpr
  have hm := IsLocalization.map_radical y.asIdeal.primeCompl (Localization.AtPrime y.asIdeal)
    (Ideal.span {curveChartPolynomial W i})
  rw [(native_curve_polynomial_radical W hs h0 i).radical, Ideal.map_span, Set.image_singleton] at hm
  exact Ideal.radical_eq_iff.mp hm.symm

/-- The homogeneous section cuts out the chosen reduced boundary on the curve. -/
theorem native_curve_equation : CurveEquation integersBase goldenProjection := by
  intro W hs hd h0 q hq U he
  have eqn := native_curve_chart W 0
  have he0 : ∃ u : (sp K[X]).Rawˣ, u.val * (affineChart K 0).rawMap (curveSection goldenProjection W) =
      Sp.raw (X * W) := by simpa [curveChartPolynomial] using eqn
  obtain ⟨u,hu⟩ := he0
  have hq' : (q : K) ≠ 0 := fun e => hq (Subtype.ext e)
  have hunit : IsUnit (Sp.raw (C ((q:K)^2))) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hq'))).map Sp.raw
  obtain ⟨v,hv⟩ := hunit
  have hmap : (Polynomial.mapRingHom incK) (X*U) = C ((q:K)^2) * (X*W) := by
    change (X*U).map incK = _
    rw [Polynomial.map_mul, Polynomial.map_X, he]
    ring
  have he' : ∃ u : (sp K[X]).Rawˣ, u.val * (affineChart K 0).rawMap (curveSection goldenProjection W) =
      Sp.raw ((Polynomial.mapRingHom incK) (X*U)) := by
    refine ⟨v*u,?_⟩
    rw [Units.val_mul, mul_assoc, hu, hv, ← map_mul, hmap]
  have hc : affineChart K 0 ≫ integersBase.lineModel.j =
      spMap (Polynomial.mapRingHom incK) ≫ integersBase.j := affineChart_base incK 0
  have hr : Set.range (affineChart K 0) = integersBase.lineModel.j ⁻¹' Set.range integersBase.j :=
    affineChart_preimage RK incK 0
  have hb : OnBoundary (curveCut integersBase U) (curveSection goldenProjection W) := by
    refine @boundary_chart _ _ _ _ _ _ integersBase.lineModel integersBase.j integersBase.imm (affineChart K 0)
      (Polynomial.mapRingHom incK) (X*U) (curveSection goldenProjection W) hc hr ?_ he'
    intro x hx
    simp only [curveSection, Pi.mul_apply, IsUnit.mul_iff] at hx
    exact (line_unit_range false x).mp hx.1.1
  exact ⟨curveSection goldenProjection W,
    section_cuts (curveSection_reg goldenProjection W) hb (native_curve_reduced W hs h0)⟩

end A245046
#print axioms A245046.native_curve_equation
