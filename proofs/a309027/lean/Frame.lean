import Local
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.IsAlgClosed.Basic

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
open Shape

noncomputable section
namespace A309027

structure Frame (K : Type*) [Field K] (x : ℤ) (Y : ℕ) where
  s : K
  a : K
  c : K
  b : K
  hs : s^2 = -8
  ha : a^2 = x+s
  hc : c^2 = - (x:K)+s
  hb : b^2 = 2*s
  eqn : (x:K)^2+8=3*(Y:K)

namespace Frame

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
  {x : ℤ} {Y : ℕ} (f : Frame K x Y)

def map (σ : K →+* L) : Frame L x Y where
  s := σ f.s
  a := σ f.a
  c := σ f.c
  b := σ f.b
  hs := by simpa only [map_pow,map_neg,map_ofNat] using congrArg σ f.hs
  ha := by simpa using congrArg σ f.ha
  hc := by simpa using congrArg σ f.hc
  hb := by simpa only [map_pow,map_mul,map_ofNat] using congrArg σ f.hb
  eqn := by simpa only [map_pow,map_mul,map_add,map_intCast,map_natCast,map_ofNat] using congrArg σ f.eqn

theorem exists_frame (x : ℤ) (Y : ℕ) (h : x^2+8=3*(Y:ℤ)) :
    Nonempty (Frame Qbar x Y) := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-8:Qbar) (by decide : 0 < 2)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((x:Qbar)+s) (by decide : 0 < 2)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(x:Qbar)+s) (by decide : 0 < 2)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (2*s) (by decide : 0 < 2)
  exact ⟨⟨s,a,c,b,hs,ha,hc,hb,by exact_mod_cast h⟩⟩

theorem s_ne : f.s ≠ 0 := by
  intro h
  have e := f.hs
  rw [h] at e
  norm_num at e

theorem b_ne : f.b ≠ 0 := by
  intro h
  have e := f.hb
  rw [h] at e
  norm_num at e
  exact f.s_ne e

def t : K := f.a / f.b
def u : K := f.c / f.b

theorem t_sq : f.t^2 = ((x:K)+f.s)/(2*f.s) := by rw [t,div_pow,f.ha,f.hb]
theorem u_sq : f.u^2 = (-(x:K)+f.s)/(2*f.s) := by rw [u,div_pow,f.hc,f.hb]

theorem add_sq : f.t^2 + f.u^2 = 1 := by
  rw [f.t_sq,f.u_sq,← add_div]
  field_simp [f.s_ne]
  ring

theorem mul_sq : f.t^2*f.u^2 = 3*(Y:K)/32 := by
  rw [f.t_sq,f.u_sq]
  field_simp [f.s_ne]
  linear_combination -32*f.eqn+ (32-12*(Y:K))*f.hs

theorem good (hY : 0 < Y) : (f.t ≠ 0 ∧ f.t ≠ 1 ∧ f.t ≠ -1) ∧
    (f.u ≠ 0 ∧ f.u ≠ 1 ∧ f.u ≠ -1) := by
  have hn : 3*(Y:K)/32 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hY.ne')) (by norm_num)
  have hnon : f.t^2 * f.u^2 ≠ 0 := by rw [f.mul_sq]; assumption
  have h := f.add_sq
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> intro e <;> rw [e] at h hnon <;>
    norm_num at h hnon <;> contradiction

theorem orbit (g : Frame K x Y) : g.t^2 = f.t^2 ∨ g.t^2 = f.u^2 := by
  have he : (g.s-f.s)*(g.s+f.s)=0 := by linear_combination g.hs-f.hs
  rcases mul_eq_zero.mp he with he|he
  · left
    rw [g.t_sq,f.t_sq,sub_eq_zero.mp he]
  · right
    have hh : g.s = -f.s := by linear_combination he
    rw [g.t_sq,f.u_sq,hh]
    field_simp [f.s_ne]
    ring

theorem orbit_u (g : Frame K x Y) : g.u^2 = f.t^2 ∨ g.u^2 = f.u^2 := by
  rcases f.orbit g with h|h
  · right
    linear_combination g.add_sq - f.add_sq - h
  · left
    linear_combination g.add_sq - f.add_sq - h

def aFamily (i : Fin 4) : K := ![f.a,-f.a,f.c,-f.c] i
def bFamily (_ : Fin 4) : K := f.b

def ratioSet [DecidableEq K] : Finset K :=
  {f.t,-f.t,f.u,-f.u,f.t⁻¹,(-f.t)⁻¹,f.u⁻¹,(-f.u)⁻¹}

theorem card_le [DecidableEq K] : f.ratioSet.card ≤ 8 := by
  unfold ratioSet
  repeat (apply (Finset.card_insert_le _ _).trans; apply Nat.succ_le_succ)
  simp

end Frame
end A309027

