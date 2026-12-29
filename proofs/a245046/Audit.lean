import A245046

-- Definition from lefttosolve2/open-math-agents, statements/oeis-a245046.lean
-- Credit: Sudharsan Rajendiran. The original placeholder theorem is not imported.
namespace CheckOriginal
def solutions (n : ℕ) : Set ℕ :=
  {k | (¬ ∃ m, Nat.fib m = k) ∧
    ∃ i j : ℕ, Nat.fib i ≠ Nat.fib j ∧ k ^ 2 + Nat.fib n ^ 2 = Nat.fib i * Nat.fib j}


example (n : ℕ) : solutions n = A245046.solutions n := rfl

theorem exact_target_with_inputs
    (hc : A245046.CurveEstimate ((1 + Real.sqrt 5)/2))
    (he : ∀ n : ℕ, 1 ≤ n → A245046.SurfaceEstimate ((1 + Real.sqrt 5)/2) (Nat.fib n ^ 2)) :
    ∀ n : ℕ, 1 ≤ n → (solutions n).Finite :=
  A245046.conditional_main hc he

#print axioms A245046.torus_gradient
#print axioms A245046.boundary_simple
#print axioms A245046.equalGap
#print axioms A245046.exponential_zeros_finite_lines
#print axioms A245046.finite_line
#print axioms A245046.fixed_factor_not_square
#print axioms A245046.golden_unequalSlope_not_square
#print axioms A245046.finite_rays
#print axioms A245046.conditional_main
#print axioms exact_target_with_inputs
#check A245046.conditional_main
end CheckOriginal

