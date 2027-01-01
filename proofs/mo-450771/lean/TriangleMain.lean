import TriangleBound
import TriangleFinite

/- The exact current Left to Solve statement, copied as a type to avoid
   relying on the upstream placeholder theorem. -/
theorem OMA.solution : ∀ n k : ℕ, n.factorial + 1 = k * (k + 1) / 2 → n.factorial + 1 = 3 := by
  intro n k h
  by_cases hn : n < 3
  · exact MO450771.early hn h
  · exact False.elim (MO450771.finite (by omega) (MO450771.bounded h)
        (MO450771.discriminant h).symm)

#check OMA.solution
#print axioms OMA.solution
