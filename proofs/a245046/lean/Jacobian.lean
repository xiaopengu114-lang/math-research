import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Local equation checks. This file does not assert the scheme-level
normal crossings predicate, which also requires an ideal sheaf and its stalks. -/
open Polynomial
namespace A245046.Jacobian
variable {K : Type} [Field K] [CharZero K]
theorem simple_root {L : Type} [Field L] (f : K →+* L)
    {W : K[X]} (h : Squarefree W) {z : L} (hz : W.eval₂ f z = 0) :
    W.derivative.eval₂ f z ≠ 0 :=
  Polynomial.Separable.eval₂_derivative_ne_zero f
    (PerfectField.separable_iff_squarefree.mpr h) hz

def equation (a b c x y : K) := (x^2-a)*(y^2-b)-c*x*y
def dx (_a b c x y : K) := 2*x*(y^2-b)-c*y
def dy (a _b c x y : K) := 2*y*(x^2-a)-c*x

theorem inv_x (a b c x y : K) (ha : a^2=1) (hx : x ≠ 0) :
    (-a)*x^2*equation a b c x⁻¹ y = equation a b (-a*c) x y := by
  have h : x^2*(x⁻¹)^2=1 := by rw [←mul_pow,mul_inv_cancel₀ hx,one_pow]
  unfold equation
  linear_combination -a*(y^2-b)*h + (y^2-b)*x^2*ha + a*c*x*y*(mul_inv_cancel₀ hx)

theorem inv_y (a b c x y : K) (hb : b^2=1) (hy : y ≠ 0) :
    (-b)*y^2*equation a b c x y⁻¹ = equation a b (-b*c) x y := by
  have h : y^2*(y⁻¹)^2=1 := by rw [←mul_pow,mul_inv_cancel₀ hy,one_pow]
  unfold equation
  linear_combination -b*(x^2-a)*h + (x^2-a)*y^2*hb + b*c*x*y*(mul_inv_cancel₀ hy)

theorem regular_equation {a b c x y : K} (ha : a^2=1) (hb : b^2=1)
    (hc : c ≠ 0) (hd : c^4 ≠ 256) (h : equation a b c x y = 0) :
    (x = 0 → y ≠ 0 ∧ dy a b c x y ≠ 0) ∧
    (y = 0 → x ≠ 0 ∧ dx a b c x y ≠ 0) ∧
    (dx a b c x y ≠ 0 ∨ dy a b c x y ≠ 0) := by
  have na : a ≠ 0 := by intro e; rw [e] at ha; norm_num at ha
  have nb : b ≠ 0 := by intro e; rw [e] at hb; norm_num at hb
  unfold equation at h
  have atX : x = 0 → y ≠ 0 ∧ dy a b c x y ≠ 0 := by
    intro e
    have ny : y ≠ 0 := by intro ey; simp [e,ey,na,nb] at h
    refine ⟨ny,?_⟩
    simp [dy,e,na,ny]
  have atY : y = 0 → x ≠ 0 ∧ dx a b c x y ≠ 0 := by
    intro e
    have nx : x ≠ 0 := by intro ex; simp [e,ex,na,nb] at h
    refine ⟨nx,?_⟩
    simp [dx,e,nb,nx]
  refine ⟨atX,atY,?_⟩
  by_contra! bad
  obtain ⟨ex,ey⟩ := bad
  have nx : x ≠ 0 := fun e => (atX e).2 ey
  have ny : y ≠ 0 := fun e => (atY e).2 ex
  have hn : (x^2-a)*(y^2-b) ≠ 0 := by
    rw [sub_eq_zero.mp h]
    exact mul_ne_zero (mul_ne_zero hc nx) ny
  unfold dx at ex
  unfold dy at ey
  have ax : (x^2+a)*(y^2-b) = 0 := by linear_combination x*ex-h
  have by' : (x^2-a)*(y^2+b) = 0 := by linear_combination y*ey-h
  have hx : x^2 = -a := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp ax).resolve_right (right_ne_zero_of_mul hn))
  have hy : y^2 = -b := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp by').resolve_left (left_ne_zero_of_mul hn))
  have z : c*x*y = 4*a*b := by rw [← sub_eq_zero.mp h,hx,hy]; ring
  have e := congrArg (fun t : K => t^2) z
  simp only [mul_pow,hx,hy,ha,hb,mul_neg,neg_mul,neg_neg,mul_one] at e
  have z' : c^2 = 16*a*b := by
    calc
      _ = c^2 * (a^2*b^2) := by rw [ha,hb,mul_one,mul_one]
      _ = (c^2*a*b)*a*b := by ring
      _ = _ := by rw [e]; ring
  apply hd
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,z',mul_pow,mul_pow,ha,hb]
  norm_num

omit [CharZero K] in
theorem flip_sign {a c : K} (ha : a^2=1) (hc : c^4 ≠ 256) :
    (-a*c)^4 ≠ 256 := by
  rw [mul_pow,show (-a)^4 = 1 by rw [show (4:ℕ)=2*2 from rfl,pow_mul,neg_sq,ha,one_pow],one_mul]
  exact hc

theorem fiveB (B : ℕ) (h : 0 < B) : (5 * (B:K))^4 ≠ 256 := by
  have hn : (5*B)^4 ≠ 256 := by
    have ht : 5^4 ≤ (5*B)^4 := Nat.pow_le_pow_left (by omega) 4
    omega
  exact_mod_cast hn
end A245046.Jacobian
#print axioms A245046.Jacobian.regular_equation
#print axioms A245046.Jacobian.simple_root
