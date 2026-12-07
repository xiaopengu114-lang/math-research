# Partial progress on the K₄-free case of Erdős Problem 151 (including n = 53)

> **Archive only; no priority claim.** Earlier public work exists on the restricted $K_4$-free case. The upstream version cited below explicitly excludes $n=53$; it is not a citation for that exact case. This bundle preserves our Lean verification under the four stated premises and does not solve the unrestricted problem.

For every \(K_4\)-free graph \(G\) on \(n\) vertices with \(H(n) \le 12\) — **including the previously excluded order \(n = 53\)** — its clique transversal number satisfies
\[\tau(G) \le n - H(n),\]
conditional on four explicit published combinatorial/catalogue premises:

1. **`8 ≤ H 28`** (\(R(3,8) = 28\), [McKay & Zhang Ke Min, 1992](https://doi.org/10.1002/jgt.3190160111)),
2. **`7 ≤ H 23`** (\(R(3,7) = 23\), Kalbfleisch 1966; Graver & Yackel 1968),
3. **`FolkmanEdge334`** (\(F_e(3,3;4) \ge 21\), [Bikov & Nenov, 2024](https://doi.org/10.1007/s00373-024-02755-y)),
4. **`Ramsey27MinDegreeSum`** (minimum \(k\)-vertex degree-sum bounds \(4, 9, 14, 20, 26\) for \(k = 1, \dots, 5\) across all 477,142 triangle-free 27-vertex graphs with \(\alpha \le 7\) in the Brinkmann–Goedgebeur catalogue `r38_27.g6.gz`, verified by [scripts/check-27.cjs](scripts/check-27.cjs)).

Here \(H(n)\) is the largest independent-set size guaranteed in every triangle-free graph on \(n\) vertices, and a clique transversal meets every inclusion-maximal clique of size at least two.

## Differences from the pinned `palomar-erdos151` version

Upstream [SanskarX10/palomar-erdos151](https://github.com/SanskarX10/palomar-erdos151/tree/71e8ad9a24d8239e4a28acc28155cf387be6a9dd) proved \(\tau(G) \le n - H(n)\) for all \(K_4\)-free graphs with \(H(n) \le 12\) and \(n \ne 53\). This repository eliminates the `n ≠ 53` exception:

- [Proofs/Degeneracy.lean](Proofs/Degeneracy.lean), [Proofs/ThroughTen.lean](Proofs/ThroughTen.lean), and [Proofs/ThroughEleven.lean](Proofs/ThroughEleven.lean) remove the unused `n ≠ 53` pass-through parameter, so \(H(53) \le 11\) is already covered with no extra Ramsey premise.
- [Proofs/Twelve.lean](Proofs/Twelve.lean) preserves the explicit star-or-square shape of the 4-anchor certificate \((A, D)\) and the uncolorability of the edge-minimal subgraph \(F\).
- [Proofs/Order53.lean](Proofs/Order53.lean) formalizes the four-step order-53 proof from [docs/erdos151-n53-proof.txt](docs/erdos151-n53-proof.txt):
  1. **Support lower bound**: `support_card_ge_21` derives \(|S| \ge 21\) from `FolkmanEdge334` (\(F_e(3,3;4) \ge 21\)).
  2. **Disjointness \(S \cap R = \emptyset\)**: `step2_disjoint` 2-edge-colors \(Q = G[R]\) (\(|R| = 27\), \(\Delta(Q) \le 7\)) via Bikov's 7-vertex link-extension lemma, forms two triangle-free 27-vertex graphs \(T_{\text{red}}, T_{\text{blue}}\) with \(\alpha \le 7\), and rules out \(|S \cap R| \ge 1\) via `Ramsey27MinDegreeSum`.
  3. **Fifth optional vertex**: `extend_with_fifth` extracts a 7-vertex optional set \(B \subseteq R \setminus N_G(y)\) using `7 ≤ H 23` whenever \(y \in S \setminus A\) keeps \(A \cup \{y\}\) optional (closing the square branch and the star branch unless \(|S| = 21\) and \(|S \cap N_G(b)| = 11\)).
  4. **Equality swap at \(|S| = 21\)**: `step4_swap_21` double-counts edges between \(C = S \cap N_G(b)\) (\(|C| = 11\)) and \(W = V \setminus S\) (\(|W| = 32\)) and swaps a shared unique neighbor \(a \in C\) for two vertices \(u, v \in W\) to obtain a 12-vertex optional set.

The main theorem is `Erdos151.cliqueTransversal_partial` in [Challenge.lean](Challenge.lean), proved without `sorry` or custom axioms in [Solution.lean](Solution.lean).

## Reproducing the 27-vertex catalogue check

Download Brinkmann & Goedgebeur's `r38_27.g6.gz` from [Brendan McKay's Ramsey data page](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) (expected SHA-256: `9a2e9723342872c95327c5bc194f5d22764b87f079047bcffcba359abf5cc7b5`) and run:

```bash
node scripts/check-27.cjs r38_27.g6.gz
```

## Verification status

- Locally verified all 12 Lean modules with Lean 4.33.1 (`0` errors, `0` `sorry` in `Solution`, `#print axioms Erdos151.cliqueTransversal_partial` = `[propext, Classical.choice, Quot.sound]`).
- Automated verification via `.github/workflows/verify.yml` runs Palomar's Comparator with pinned `leanprover/lean4:v4.35.0-rc2`, Lean's kernel, NanoDa, and con-ron.

See [formalization.yaml](formalization.yaml) for full provenance, citations, and attribution.
