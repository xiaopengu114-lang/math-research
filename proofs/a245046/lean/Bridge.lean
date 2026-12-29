import CurveGeometry
import SurfaceGeometry

namespace A245046

/-- The exact catalogue set, credited to Sudharsan Rajendiran. -/
def catalogue (n : ℕ) : Set ℕ :=
  {k | (¬ ∃ m, Nat.fib m = k) ∧
    ∃ i j : ℕ, Nat.fib i ≠ Nat.fib j ∧ k ^ 2 + Nat.fib n ^ 2 = Nat.fib i * Nat.fib j}

example (n : ℕ) : catalogue n = solutions n := rfl

theorem via_geometry (v : Truncated) (surface : SurfaceGeometry) (curve : CurveGeometry) :
    ∀ n : ℕ, 1 ≤ n → (catalogue n).Finite := by
  refine via_points v emb alpha rfl (from_curve_geometry curve) ?_
  intro n hn
  rw [emb_alpha]
  exact from_surface_geometry surface _ (pow_pos (Nat.fib_pos.mpr hn) 2)

end A245046
#print axioms A245046.via_geometry
#check A245046.via_geometry
