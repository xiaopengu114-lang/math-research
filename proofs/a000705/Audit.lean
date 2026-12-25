import A000705

/- Signature checks only. No OAI modules required.
   Extracted from the Left to Solve statement, R1, R1.H2.R2 (@joe-salamy)
   and FormalConjectures/Wikipedia/Exponentials.lean (Apache-2.0,
   Copyright 2025 The Formal Conjectures Authors).
   The declarations below define propositions without assuming proofs. -/
namespace A000705.Audit
open OMA.S_oeis_a000705

def Target : Prop :=
    ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → (∀ k, m < k → k < n → ¬ IsSHC k) →
      ∃ p : ℕ, p.Prime ∧ n = p * m

def H2 : Prop :=
∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
    0 < a → 0 < b → ∀ ε : ℝ, 0 < ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)
def H3 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 6 → Irrational ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)
open Complex in
def Four : Prop := ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
    (_h1 : LinearIndependent ℚ x) (_h2 : LinearIndependent ℚ y),
    ∃ i j : Fin 2, Transcendental ℚ (exp (x i * y j))

example : Four = A000705.FourExponentials := rfl
example : H2 = OMA.R_oeis_a000705_R1.H2 := rfl

theorem checkedH3 (h : Four) : H3 := by
  intro p q a b hp hq hne _ _ t _ _ hi hpa hqb
  exact A000705.irrational_case h hp hq hne hi hpa hqb

theorem checkedH2 : Four → H2 := A000705.no_collision
theorem checkedTarget : Four → Target := A000705.prime_ratio

#print axioms checkedH3
#print axioms checkedH2
#print axioms checkedTarget
end A000705.Audit
