/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

namespace Erdos151

open SimpleGraph
open scoped Classical

/-- $H(n)$: the largest `k` such that every triangle-free graph on `n` vertices contains an
independent set on `k` vertices. -/
noncomputable def H (n : ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

/-- The edge-Folkman lower bound $F_e(3,3;4) \ge 21$ (Bikov–Nenov, 2024): every `K₄`-free
graph on at most 20 vertices admits a symmetric 2-edge-coloring with no monochromatic
triangle. -/
def FolkmanEdge334 : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)), m ≤ 20 → F.CliqueFree 4 →
    ∃ c : Fin m → Fin m → Bool, (∀ x y, c x y = c y x) ∧
      ∀ x y z, F.Adj x y → F.Adj x z → F.Adj y z →
        ¬ (c x y = c x z ∧ c x y = c y z)

/-- Degree-sum lower bounds for every triangle-free graph on 27 vertices with independence
number at most 7 (verified across all 477,142 isomorphism classes in the Brinkmann–Goedgebeur
`R(3,8)` catalogue `r38_27.g6.gz` by `scripts/check-27.cjs`). -/
def Ramsey27MinDegreeSum : Prop :=
  ∀ (T : SimpleGraph (Fin 27)), T.CliqueFree 3 →
    (∀ s, ¬ T.IsNIndepSet 8 s) →
    ∀ (A : Finset (Fin 27)),
      (A.card = 1 → 4 ≤ ∑ x ∈ A, (Finset.univ.filter (T.Adj x)).card) ∧
      (A.card = 2 → 9 ≤ ∑ x ∈ A, (Finset.univ.filter (T.Adj x)).card) ∧
      (A.card = 3 → 14 ≤ ∑ x ∈ A, (Finset.univ.filter (T.Adj x)).card) ∧
      (A.card = 4 → 20 ≤ ∑ x ∈ A, (Finset.univ.filter (T.Adj x)).card) ∧
      (A.card = 5 → 26 ≤ ∑ x ∈ A, (Finset.univ.filter (T.Adj x)).card)

end Erdos151
