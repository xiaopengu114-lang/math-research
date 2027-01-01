import OAI.NumberTheory.Beal.PrimitiveSum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MO450771

open OAI.NumberTheory.Beal

theorem discriminant {n k : ℕ}
    (h : n.factorial + 1 = k * (k + 1) / 2) :
    (2*k+1)^2 = 8*n.factorial+9 := by
  have hm : k * (k+1) % 2 = 0 := by
    rw [Nat.mul_mod]
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hk with hk | hk
    · simp [hk]
    · have hk' : (k+1) % 2 = 0 := by omega
      simp [hk']
  have hmul : k * (k+1) = 2 * (n.factorial+1) := by omega
  nlinarith only [hmul]

theorem split {n k : ℕ} (hn : 3 ≤ n)
    (h : n.factorial + 1 = k * (k + 1) / 2) :
    ∃ X : ℕ, 0 < X ∧ 2 * n.factorial = 9 * (X * (X+1)) ∧
      PrimitiveSum X (X+1) 1 := by
  have he := discriminant h
  obtain ⟨a, ha⟩ := Nat.dvd_factorial (by decide : 0 < 3) hn
  have hd : 3 ∣ (2*k+1)^2 := by
    rw [he, ha]
    exact ⟨8*a+3, by ring⟩
  obtain ⟨t, ht⟩ := Nat.prime_three.dvd_of_dvd_pow hd
  let X := k/3
  have hk : k = 3*X+1 := by dsimp [X]; omega
  have hf : 2 * n.factorial = 9 * (X * (X+1)) := by
    rw [hk] at he
    nlinarith only [he]
  have hx : 0 < X := by
    by_contra! hzero
    have hx0 : X = 0 := by omega
    have hpos := Nat.factorial_pos n
    simp [hx0] at hf
    omega
  exact ⟨X,hx,hf,hx,by omega,by omega,by simp [Nat.coprime_self_add_right],
    by simp, by simp, Or.inr (Or.inl rfl)⟩

theorem not_square_17 (m : ℕ) : m^2 ≠ 17 := by
  intro h
  by_cases hm : m ≤ 4
  · have hh : m^2 ≤ 4^2 := Nat.pow_le_pow_left hm _
    omega
  · have hh : 5^2 ≤ m^2 := Nat.pow_le_pow_left (by omega) _
    omega

theorem early {n k : ℕ} (hn : n < 3)
    (h : n.factorial + 1 = k * (k + 1) / 2) : n.factorial+1 = 3 := by
  have he := discriminant h
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact False.elim (not_square_17 _ (by simpa using he))
  · exact False.elim (not_square_17 _ (by simpa using he))
  · decide

#print axioms discriminant
#print axioms split
#print axioms early

end MO450771
