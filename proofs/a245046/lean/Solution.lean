import NativeSurface
import NativeCurve
import CanonicalLine

/-!
OEIS A245046. The proposition for each fixed positive index.
Sequence credited to Sudharsan Rajendiran. Conjecture of Michel Lagneau.
The definition in Bridge.lean reproduces the catalogue predicate.
No statement file or unproved reduction is imported.
-/
namespace OMA
open A245046

theorem solution : ∀ n : ℕ, 1 ≤ n → (catalogue n).Finite :=
  by_equations (CanonicalLine.native_canonical goldenProjection absolutePair)
    native_curve_equation native_surface_equation native_surface_crossings

/-- Fully expanded catalogue check by definitional equality. -/
example : ∀ n : ℕ, 1 ≤ n →
    {k : ℕ | (¬ ∃ m, Nat.fib m = k) ∧
      ∃ i j : ℕ, Nat.fib i ≠ Nat.fib j ∧ k ^ 2 + Nat.fib n ^ 2 = Nat.fib i * Nat.fib j}.Finite :=
  solution

end OMA
#print OMA.solution
#print axioms OMA.solution
#check OMA.solution

