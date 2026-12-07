module

public import Proofs.RamseyBounds35And39
public import Proofs.RamseyBound46
public import Proofs.RamseyBound52
public import Proofs.BikovAndSeymour
public import Proofs.Order53

public section

namespace Erdos151

open SimpleGraph

/-- Conditional progress on Erdős #151 for all `K₄`-free graphs with `H n ≤ 12` (including `n = 53`). -/
theorem cliqueTransversal_partial
    (ramsey28 : 8 ≤ H 28)
    (ramsey23 : 7 ≤ H 23)
    (folkman21 : FolkmanEdge334)
    (ramsey27Deg : Ramsey27MinDegreeSum)
    (n : ℕ) (G : SimpleGraph (Fin n))
    (cliqueFree : G.CliqueFree 4) (hBound : H n ≤ 12) :
    cliqueTransversalNumber G ≤ n - H n := by
  have bikov := OMA.bikovAndSeymour.1
  have throughTwelve :
      OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1.H1 := by
    intro m Q hQ hQBound hQ12 hQdeg hQS
    by_cases hm53 : m = 53
    · subst hm53
      exact Erdos151.Order53.main ramsey28 ramsey23 folkman21 ramsey27Deg OMA.bikovAndSeymour
        Q hQ hQBound hQ12 hQdeg
    · exact OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1.main
        ramsey28 OMA.ramseyBound52 OMA.bikovAndSeymour m Q hQ hm53 hQBound hQ12 hQdeg hQS
  have throughEleven := OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1.main
    throughTwelve ramsey28 OMA.ramseyBound46 bikov
  have throughTen := OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1.main
    throughEleven ramsey28 OMA.ramseyBounds35And39 bikov
  exact OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1.main
    throughTen bikov n G cliqueFree hBound

#print axioms cliqueTransversal_partial

end Erdos151
