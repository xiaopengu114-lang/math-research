import OAI.NumberTheory.Beal.Cyclic.Local
import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import OAI.NumberTheory.Beal.Jets.Peel
import Mathlib.Tactic.Linarith

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
open Shape

noncomputable section
namespace A309027

variable {l : ℕ} [Fact l.Prime]

/-- An integer square root represented in the p-adic algebraic closure. -/
theorem sqrtVal {z : PadicAlgCl l} {a : ℝ} (h : VExact l (z^2) a) :
    VExact l z (a/2) := by
  simpa using h.of_pow (by decide : (2:ℕ) ≠ 0)

theorem sqrtJet {z : PadicAlgCl l} {a d b : ℝ}
    (h : JExact (z^2) a (a-d)) (h2 : VExact l (2 : PadicAlgCl l) b) :
    JExact z (a/2) (a/2-d-b) := by
  simpa using h.of_pow (n:=2) (by exact h2)

theorem primeVal {r : ℕ} (hr : r.Prime) :
    VExact l (r : PadicAlgCl l) (if l = r then 1 else 0) := VExact.prime hr

theorem primeJet {r : ℕ} (hr : r.Prime) :
    JExact (r : PadicAlgCl l) (if l = r then 1 else 0) ((if l = r then 1 else 0)-1) := by
  exact ((JBound.natCast (p:=l) r).exact (primeVal hr)).mono (by split <;> norm_num)

theorem primeUnit {r : ℕ} (hr : r.Prime) (hne : l ≠ r) :
    JExact (r : PadicAlgCl l) 0 0 := by
  exact (JBound.natCast r).exact (by simpa [hne] using (primeVal (l:=l) hr))

theorem twoUnit (hne : l ≠ 2) : JExact (2 : PadicAlgCl l) 0 0 := by
  simpa using primeUnit (l:=l) Nat.prime_two hne

theorem twoAt (he : l = 2) : JExact (2 : PadicAlgCl l) 1 0 := by
  simpa [he] using primeJet (l:=l) Nat.prime_two

theorem oddVal (x : ℤ) (hx : Odd x) (he : l=2) :
    VExact l (x : PadicAlgCl l) 0 := by
  obtain ⟨k,hk⟩ := hx
  rw [hk]
  push_cast
  have h := (twoAt (l:=l) he).val.bound.mul (JBound.intCast (p:=l) k).val
  rw [add_zero] at h
  simpa [add_comm] using VExact.one.add_of_lt h (by norm_num : (0:ℝ)<1)

theorem sJet {s : PadicAlgCl l} (hs : s^2 = -8) (hne : l ≠ 2) :
    JExact s 0 0 := by
  have h := (show JExact (2 : PadicAlgCl l) 0 (0-0) by simpa using twoUnit hne).pow_loss 3
  norm_num at h
  have h' : JExact (s^2) 0 (0-0) := by rw [hs]; simpa using h.neg
  simpa using sqrtJet h' (twoUnit hne).val

theorem sJetTwo {s : PadicAlgCl l} (hs : s^2 = -8) (he : l = 2) :
    JExact s (3/2) (-1/2) := by
  have h := (show JExact (2 : PadicAlgCl l) 1 (1-1) by simpa using twoAt he).pow_loss 3
  norm_num at h
  have h' : JExact (s^2) 3 (3-1) := by rw [hs]; norm_num; exact h.neg
  have h'' := sqrtJet h' (twoAt he).val
  norm_num at h'' ⊢
  exact h''

theorem padMin_zero {a b : PadicAlgCl l} {v w : ℝ}
    (ha : VExact l a v) (hb : VExact l b w)
    (h : min v w = 0) : square.padMin a b = 0 := by
  simp [Shape.padMin,ha.padVal,hb.padVal,h,Shape.n]

/-- Both square roots have the same height at 2 for either choice of sign. -/
theorem atTwo {x : ℤ} (hx : Odd x) (he : l = 2)
    {s a b : PadicAlgCl l} (hs : s^2 = -8)
    (ha : a^2 = (x : PadicAlgCl l)+s) (hb : b^2=2*s) :
    square.Local ⟨l,Fact.out⟩ (12/5) (a/b) (-19/8) ∧ square.padMin a b = 0 := by
  have js := sJetTwo hs he
  have jx := (JBound.intCast (p:=l) x).exact (oddVal x hx he)
  have hv := jx.add_of_lt js.bound (by norm_num : (0:ℝ)<3/2)
  norm_num at hv
  have jn : JExact (a^2) 0 (0-2) := by
    rw [ha]
    exact hv.mono (by norm_num)
  have jd := ((twoAt he).mono (by norm_num : (1:ℝ)-2 ≤ 0)).mul_loss (js.mono (by norm_num : (3:ℝ)/2-2 ≤ -1/2))
  norm_num at jd
  have jnum : JExact ((x : PadicAlgCl l)+s) 0 (0-2) := by
    exact hv.mono (by norm_num)
  have jden : JExact (2*s) (5/2) (5/2-2) := by
    norm_num; exact jd
  have ju := jnum.div_loss jden
  have heq : (a/b)^2 = ((x : PadicAlgCl l)+s)/(2*s) := by rw [div_pow,ha,hb]
  rw [←heq] at ju
  have jt := sqrtJet ju (twoAt he).val
  norm_num at jt
  refine ⟨?_,padMin_zero (sqrtVal (show VExact l (a^2) 0 by rw [ha]; exact hv.val)) (sqrtVal (show VExact l (b^2) (5/2) by rw [hb]; exact jd.val)) (by norm_num)⟩
  apply Local.inactive (m := -5/4) (D := 3) (by norm_num at jt ⊢; exact jt) (by norm_num)
  norm_num [Shape.vd,Shape.wild,Shape.n, he,abs_of_neg (by norm_num : (-5:ℝ)/4<0)]

end A309027



