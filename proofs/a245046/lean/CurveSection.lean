import LineSections

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open A245046.Ambient A245046.LineSections
open scoped BigOperators
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 2000000

namespace A245046

local notation "K" => goldenField
local notation "P" => Ambient.line K
local notation "π" => Ambient.projection K

/-- Scalar coefficients of a curve section, pulled back from the base field. -/
def curveCoeff : K →+* (P).Raw := (π).spCoord

/-- Homogenization of `X * W`, with one additional boundary factor at infinity. -/
def curveSection (p : LineProjection) (W : K[X]) : (P).Raw :=
  lineRaw p.g false * lineRaw p.g true *
    ∑ i ∈ Finset.range (W.natDegree + 1),
      curveCoeff (W.coeff i) *
        (lineRaw p.g false ^ (W.natDegree - i) * lineRaw p.g true ^ i)

/-- All the terms of the homogenized polynomial are regular sections of
`O(2+deg W)`. -/
theorem curveSection_reg (p : LineProjection) (W : K[X]) :
    ((lineBundle p.g)^(2+W.natDegree)).Reg (curveSection p W) := by
  have h0 := (line_generates p.g).reg false
  have h1 := (line_generates p.g).reg true
  have hsum : ((lineBundle p.g)^W.natDegree).Reg
      (∑ i ∈ Finset.range (W.natDegree + 1),
        curveCoeff (W.coeff i) *
          (lineRaw p.g false ^ (W.natDegree - i) * lineRaw p.g true ^ i)) := by
    apply LineBundle.reg_sum
    intro i hi
    have hdegree : W.natDegree - i + i = W.natDegree :=
      Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have hm := (h0.pow (W.natDegree-i)).mul (h1.pow i)
    rw [← pow_add, hdegree] at hm
    exact hm.left_mul' (fun x => (π).regAt_spCoord (W.coeff i) x)
  have hp := (h0.mul h1).mul hsum
  rw [← pow_two, ← pow_add] at hp
  exact hp

private theorem homogeneousEval {A : Type} [CommRing A] (c : K →+* A)
    (W : K[X]) (a u : A) :
    a * (a*u) * ∑ i ∈ Finset.range (W.natDegree+1),
      c (W.coeff i) * (a^(W.natDegree-i)*(a*u)^i) =
        a^(2+W.natDegree) * u * W.eval₂ c u := by
  have hsum : (∑ i ∈ Finset.range (W.natDegree+1),
      c (W.coeff i) * (a^(W.natDegree-i)*(a*u)^i)) =
        a^W.natDegree * W.eval₂ c u := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow]
    calc
      _ = c (W.coeff i) * (a^(W.natDegree-i)*a^i) * u^i := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]; ring
  rw [hsum,pow_add]
  ring

private theorem homogeneousEvalReverse {A : Type} [CommRing A] (c : K →+* A)
    (W : K[X]) (a u : A) :
    (a*u) * a * ∑ i ∈ Finset.range (W.natDegree+1),
      c (W.coeff i) * ((a*u)^(W.natDegree-i)*a^i) =
        a^(2+W.natDegree) * u * ∑ i ∈ Finset.range (W.natDegree+1),
          c (W.coeff i) * u^(W.natDegree-i) := by
  have hsum : (∑ i ∈ Finset.range (W.natDegree+1),
      c (W.coeff i) * ((a*u)^(W.natDegree-i)*a^i)) =
        a^W.natDegree * ∑ i ∈ Finset.range (W.natDegree+1),
          c (W.coeff i) * u^(W.natDegree-i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow]
    calc
      _ = c (W.coeff i) * (a^(W.natDegree-i)*a^i) * u^(W.natDegree-i) := by ring
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]; ring
  rw [hsum,pow_add]
  ring

/-- Evaluate the section at a ring point for which the affine ratio is `u`. -/
theorem curveSection_eval {A : Type} [CommRing A] [IsLocalRing A]
    (p : LineProjection) (W : K[X]) (x : (P).pt A) (u : A)
    (hu : x.eval (lineRaw p.g true) = x.eval (lineRaw p.g false) * u) :
    x.eval (curveSection p W) = (x.eval (lineRaw p.g false))^(2+W.natDegree) * u *
      W.eval₂ ((π).pt x).toRingHom u := by
  simp only [curveSection, map_mul, map_sum, map_pow, curveCoeff, Scheme.Hom.eval_spCoord, hu]
  exact homogeneousEval ((π).pt x).toRingHom W (x.eval (lineRaw p.g false)) u

/-- Evaluate on the complementary chart with ratio `u = X₀/X₁`. -/
theorem curveSection_eval_reverse {A : Type} [CommRing A] [IsLocalRing A]
    (p : LineProjection) (W : K[X]) (x : (P).pt A) (u : A)
    (hu : x.eval (lineRaw p.g false) = x.eval (lineRaw p.g true) * u) :
    x.eval (curveSection p W) = (x.eval (lineRaw p.g true))^(2+W.natDegree) * u *
      ∑ i ∈ Finset.range (W.natDegree+1), ((π).pt x).toRingHom (W.coeff i) * u^(W.natDegree-i) := by
  simp only [curveSection, map_mul, map_sum, map_pow, curveCoeff, Scheme.Hom.eval_spCoord, hu]
  exact homogeneousEvalReverse ((π).pt x).toRingHom W (x.eval (lineRaw p.g true)) u

/-- In the first projective chart the local polynomial is `u * W(u)`. -/
theorem curveSection_local (p : LineProjection) (W : K[X]) (x : P)
    (hx : p.g x ∈ PSpace.chart (0 : Fin 2)) :
    let u := p.g.mapOs x ((PSpace (Fin 2)).germOs _ (p.g x) hx (PSpace.ratio 0 1))
    curveSection p W x = (lineRaw p.g false x)^(2+W.natDegree) * u *
      W.eval₂ ((π).pt ((P).ptOs x)).toRingHom u := by
  dsimp only
  let u := p.g.mapOs x ((PSpace (Fin 2)).germOs _ (p.g x) hx (PSpace.ratio 0 1))
  have e := (PSpace.hasCoords_pull_X p.g).mul_germ_ratio 0 1 x hx
  change lineRaw p.g false x * u = lineRaw p.g true x at e
  have hu : ((P).ptOs x).eval (lineRaw p.g true) = ((P).ptOs x).eval (lineRaw p.g false) * u := by
    simpa only [Scheme.pt.eval_ptOs] using e.symm
  simpa only [Scheme.pt.eval_ptOs] using curveSection_eval p W ((P).ptOs x) u hu

/-- In the second chart the local polynomial is the reverse homogenization. -/
theorem curveSection_local_reverse (p : LineProjection) (W : K[X]) (x : P)
    (hx : p.g x ∈ PSpace.chart (1 : Fin 2)) :
    let u := p.g.mapOs x ((PSpace (Fin 2)).germOs _ (p.g x) hx (PSpace.ratio 1 0))
    curveSection p W x = (lineRaw p.g true x)^(2+W.natDegree) * u *
      ∑ i ∈ Finset.range (W.natDegree+1),
        ((π).pt ((P).ptOs x)).toRingHom (W.coeff i) * u^(W.natDegree-i) := by
  dsimp only
  let u := p.g.mapOs x ((PSpace (Fin 2)).germOs _ (p.g x) hx (PSpace.ratio 1 0))
  have e := (PSpace.hasCoords_pull_X p.g).mul_germ_ratio 1 0 x hx
  change lineRaw p.g true x * u = lineRaw p.g false x at e
  have hu : ((P).ptOs x).eval (lineRaw p.g false) = ((P).ptOs x).eval (lineRaw p.g true) * u := by
    simpa only [Scheme.pt.eval_ptOs] using e.symm
  simpa only [Scheme.pt.eval_ptOs] using curveSection_eval_reverse p W ((P).ptOs x) u hu

/-- At a rational point this is `z*W(z)` times a nonzero homogeneous factor. -/
theorem curveSection_values (p : LineProjection) (W : K[X]) (z : K) :
    ∃ a : K, a ≠ 0 ∧ (schemePoint (linePoint K z)).eval (curveSection p W) =
      a^(2+W.natDegree) * z * W.eval z := by
  obtain ⟨a,ha,he⟩ := line_values p z
  let x := schemePoint (linePoint K z)
  have h0 : x.eval (lineRaw p.g false) = a := by
    simpa [x, two] using congrFun he false
  have h1 : x.eval (lineRaw p.g true) = a*z := by
    simpa [x, two] using congrFun he true
  have hπ : (π).pt x = Sp.pt (RingHom.id K) := by
    apply Scheme.pt.ext
    change (linePoint K z).val ≫ projection K = spMap (RingHom.id K)
    exact (linePoint K z).property
  refine ⟨a,ha,?_⟩
  change x.eval _ = _
  rw [curveSection_eval p W x z (by rw [h0,h1]),h0,hπ,Sp.toRingHom_pt]
  rfl

end A245046
#print axioms A245046.curveSection_reg
#print axioms A245046.curveSection_local
#print axioms A245046.curveSection_values
