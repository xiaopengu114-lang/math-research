/- A075127. H3 and H4 follow from the indicated specialization of
   Chang Liu, Perfect Powers in Homogeneous Prime Cyclotomic Forms,
   Theorem 1.1, via CyclotomicForms.Aligned.support (lean-v1.0.0).
   H3 and H4 are from @lastguru-net's reduction for Left to Solve,
   lefttosolve2/open-math-agents, Apache-2.0. The input below is explicit. -/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Safe127
open Finset

/-- Untwisted Nagell–Ljunggren with prescribed base and prime factors. -/
def H3 : Prop :=
  ∀ p q m a b : ℕ, p.Prime → Odd p → q.Prime → Odd q → p ≠ q → 5 ≤ p →
    1 ≤ a → 2 ≤ b → Nat.Coprime p a → Nat.Coprime a b →
    (∀ l : ℕ, l.Prime → l ∣ b → p ∣ l-1) →
    m = 2*a^q+1 → (∑ i ∈ range p, m^i) ≠ b^q

/-- The p-twist with the additional factor p^(q-1) in the base minus one. -/
def H4 : Prop :=
  ∀ p q m a b : ℕ, p.Prime → Odd p → q.Prime → Odd q → p ≠ q → 5 ≤ p →
    1 ≤ a → 2 ≤ b → Nat.Coprime p b → Nat.Coprime a b →
    (∀ l : ℕ, l.Prime → l ∣ b → p ∣ l-1) →
    m = 2*(p^(q-1)*a^q)+1 → (∑ i ∈ range p, m^i) ≠ p*b^q

/-- Only the implication n = 2 is needed from Liu's support theorem. -/
def Support : Prop :=
  ∀ (p : ℕ) (x y z : ℤ) (e n : ℕ), 5 ≤ p → p.Prime → Odd p →
    Int.gcd x y = 1 → x*y*(x+y) ≠ 0 → (e = 0 ∨ e = 1) → 1 < n →
    (∑ j ∈ range p, (-1 : ℤ)^j * x^(p-1-j) * y^j) = (p : ℤ)^e * z^n →
    |x| ≠ |y| → n = 2

theorem specialize (p m : ℕ) :
    (∑ j ∈ range p, (-1 : ℤ)^j * (m : ℤ)^(p-1-j) * (-1 : ℤ)^j) =
      ((∑ j ∈ range p, m^j : ℕ) : ℤ) := by
  simp only [Nat.cast_sum, Nat.cast_pow]
  rw [← sum_range_reflect (fun i => (m : ℤ)^i) p]
  apply sum_congr rfl
  intro i _
  rw [mul_right_comm, ← mul_pow]
  norm_num

theorem exclude (h : Support) {p m e b q : ℕ} (hp : p.Prime)
    (ho : Odd p) (h5 : 5 ≤ p) (hm : 2 ≤ m) (he : e = 0 ∨ e = 1)
    (hq : 3 ≤ q) : (∑ i ∈ range p, m^i) ≠ p^e * b^q := by
  intro eq
  have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
  have hc : Int.gcd (m : ℤ) (-1) = 1 := by simp [Int.gcd]
  have hd : (m : ℤ) * (-1) * ((m : ℤ) + (-1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by omega) (by decide)) (by omega)
  have ha : |(m : ℤ)| ≠ |(-1 : ℤ)| := by
    rw [abs_of_nonneg (show (0 : ℤ) ≤ m by omega), abs_neg, abs_one]
    omega
  have h2 := h p m (-1) b e q h5 hp ho hc hd he (by omega) (by
    rw [specialize, eq]
    push_cast
    rfl) ha
  omega

theorem plain (h : Support) : H3 := by
  intro p q m a b hp ho hq oq _ h5 ha _ _ _ _ hm
  have := hq.two_le
  have := Nat.odd_iff.mp oq
  have : 0 < a^q := by positivity
  simpa using exclude (b := b) (m := m) (e := 0) (q := q) h hp ho h5
    (by omega) (Or.inl rfl) (by omega)

theorem twisted (h : Support) : H4 := by
  intro p q m a b hp ho hq oq _ h5 ha _ _ _ _ hm
  have := hq.two_le
  have := Nat.odd_iff.mp oq
  have : 0 < p^(q-1)*a^q := by positivity
  simpa using exclude (b := b) (m := m) (e := 1) (q := q) h hp ho h5
    (by omega) (Or.inr rfl) (by omega)

#print axioms plain
#print axioms twisted
end Safe127
