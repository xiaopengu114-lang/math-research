import Main

#check @OMA.solution
example : ∀ (c : ℤ) (v : ℕ), (v : ℤ) = 12 * c ^ 2 + 4 * c + 3 → IsPrimePow v → v.Prime :=
  OMA.solution

#print axioms OMA.solution
