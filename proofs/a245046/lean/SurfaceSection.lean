import LineSections
open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle
open A245046.Ambient A245046.LineSections
noncomputable section
set_option maxHeartbeats 2600000
namespace A245046

def flipSign {R : Type*} [Neg R] (b : Bool) (s : R) := if b then -s else s

theorem flipSign_reg {Y : Scheme.{0}} {L : Y.Line} {s : Y.Raw}
    (h : L.Reg s) (b : Bool) : L.Reg (flipSign b s) := by
  cases b
  · exact h
  · exact h.neg

theorem multiple_reg {Y : Scheme.{0}} {L : Y.Line} {s : Y.Raw}
    (h : L.Reg s) (n : ℕ) : L.Reg (n • s) := by
  induction n with
  | zero => rw [zero_smul]; exact reg_zero _
  | succ n ih => rw [succ_nsmul]; exact ih.add h

def quartic {R : Type*} [CommRing R] (B : ℕ) (a b : Bool) (u r v w : R) :=
  u * w * (w^2 - flipSign a (v^2) - flipSign b (r^2)
    + flipSign a (flipSign b (u^2)) - (5*B) • (u*w))

def surfaceSection (p : LineProjection) (B : ℕ) (a b : Bool) :
    (Ambient.surface goldenField).Raw :=
  let f := surfaceRaw p.g
  quartic B a b (f (false,false)) (f (true,false)) (f (false,true)) (f (true,true))

theorem surfaceSection_reg (p : LineProjection) (B : ℕ) (a b : Bool) :
    ((surfaceBundle p.g)^4).Reg (surfaceSection p B a b) := by
  have h := (surface_generates p.g).reg
  have hu := h (false,false)
  have hr := h (true,false)
  have hv := h (false,true)
  have hw := h (true,true)
  have hup := hu.mul hw
  rw [← pow_two] at hup
  have hg := ((((hw.pow 2).sub (flipSign_reg (hv.pow 2) a)).sub
    (flipSign_reg (hr.pow 2) b)).add (flipSign_reg (flipSign_reg (hu.pow 2) b) a)).sub
      (multiple_reg hup (5*B))
  have ht := hup.mul hg
  rw [← pow_add] at ht
  exact ht

theorem quartic_chart {R : Type*} [CommRing R] (B : ℕ) (a b : Bool) (u x y : R) :
    quartic B a b u (u*x) (u*y) (u*x*y) =
    u^4 * ((x*y) * ((x^2 - flipSign a 1) * (y^2 - flipSign b 1) - 5 * (B : R) * x * y)) := by
  cases a <;> cases b <;> simp [quartic,flipSign,nsmul_eq_mul] <;> ring
end A245046
#print axioms A245046.surfaceSection_reg
#print axioms A245046.quartic_chart

