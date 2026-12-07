module

public import Proofs.Twelve

/-! Closing the remaining order-53 case (`n = 53`, `H(53) = 12`) for K₄-free
Erdős Problem 151.

Given the four-anchor star-or-square certificate `(A, D)` from `Proofs.Twelve`
with `|A| = 4` and `|D| ≤ 26`, either `|R| = |V \ D| ≥ 28` (handled by
`extend_from_28`), or `|R| = 27`. In the latter case:
1. If `R` has an 8-vertex optional set, adding `A` yields a 12-vertex optional set.
2. Otherwise `G[R]` has maximum degree `≤ 7`, admits a 2-edge-coloring with no
   monochromatic triangle via Bikov's 7-vertex link-extension lemma, and yields
   two triangle-free graphs `T_red, T_blue` on 27 vertices with `α ≤ 7`. Applying
   the Brinkmann–Goedgebeur 27-vertex degree-sum lower bounds forces `S ∩ R = ∅`,
   where `S` is the support of the minimal uncolorable subgraph `F` (`|S| ≥ 21`
   by Bikov–Nenov's edge-Folkman bound `F_e(3,3;4) ≥ 21`).
3. Any fifth vertex `y ∈ S \ A` with `A ∪ {y}` optional has at most 3 neighbors
   in `R`, leaving at least `24 ≥ 23` vertices in `R \ N_G(y)` to extract a
   7-vertex optional set `B` via `7 ≤ H(23)`. This closes the square branch and
   the star branch unless `|S| = 21` and `|S ∩ N_G(b)| = 11`.
4. In the equality case `|S| = 21`, a double-counting and pigeonhole swap in
   `V \ S` replaces one vertex of `C = S ∩ N_G(b)` by two outside vertices to
   produce a 12-vertex optional set directly. -/

@[expose] public section

open Finset SimpleGraph
open scoped Classical

namespace Erdos151.Order53

open OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1
  (H4 free_of_coloring transversal_le_of_free free_set_deletion extend_from_28
   oma151_h12_core oma151_h12_star_or_square)

private lemma neighborhood_free {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (C : Finset (Fin n)) (hC : C ⊆ univ.filter (G.Adj v)) :
    ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ C) := by
  intro K hK hKC
  have hcl : G.IsClique (↑(insert v K) : Set (Fin n)) := by
    rw [coe_insert]
    apply hK.1.1.insert
    intro w hw _
    exact (mem_filter.mp (hC (hKC hw))).2
  have hvK : v ∈ K := hK.1.2 hcl (subset_insert v K) (mem_insert_self v K)
  exact G.irrefl (mem_filter.mp (hC (hKC hvK))).2

private lemma non_F_neighbors_le_three {n : ℕ} (G F : SimpleGraph (Fin n))
    (hFG : F ≤ G)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card)
    {v : Fin n} (hv : ∃ x, F.Adj v x) :
    ((univ.filter (G.Adj v)) \ (univ.filter (F.Adj v))).card ≤ 3 := by
  obtain ⟨x, hvx⟩ := hv
  have hsub : univ.filter (F.Adj v) ⊆ univ.filter (G.Adj v) := fun z hz =>
    mem_filter.mpr ⟨mem_univ z, hFG (mem_filter.mp hz).2⟩
  rw [card_sdiff_of_subset hsub]
  have hlo := hf v x hvx
  have hhi := hd v
  omega

/-- From Bikov–Nenov's edge-Folkman bound `F_e(3,3;4) ≥ 21`, any `K₄`-free graph
that admits no monochromatic-triangle-free 2-edge-coloring has at least 21
non-isolated vertices. -/
private lemma support_card_ge_21 (folkman21 : Erdos151.FolkmanEdge334)
    {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 4)
    (hFbad : ¬ ∃ c : Fin n → Fin n → Bool, (∀ x y, c x y = c y x) ∧
      ∀ x y z, F.Adj x y → F.Adj x z → F.Adj y z →
        ¬ (c x y = c x z ∧ c x y = c y z)) :
    21 ≤ (univ.filter (fun v : Fin n => ∃ x, F.Adj v x)).card := by
  let S : Finset (Fin n) := univ.filter (fun v => ∃ x, F.Adj v x)
  by_contra hlt
  have hle : S.card ≤ 20 := by change ¬ 21 ≤ S.card at hlt; omega
  let E : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let e : Fin S.card ↪ Fin n :=
    ⟨fun i => (E i).val, fun _ _ h => E.injective (Subtype.ext h)⟩
  let F' : SimpleGraph (Fin S.card) := {
    Adj := fun i j => F.Adj (e i) (e j)
    symm := ⟨fun _ _ h => F.symm.symm _ _ h⟩
    loopless := ⟨fun _ h => F.irrefl h⟩ }
  have hF' : F'.CliqueFree 4 := by
    intro U hU
    apply hF (U.map e)
    refine ⟨?_, by simpa only [card_map] using hU.2⟩
    intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := mem_map.mp (show a ∈ U.map e from ha)
    obtain ⟨j, hj, rfl⟩ := mem_map.mp (show b ∈ U.map e from hb)
    exact hU.1 hi hj (fun h => hab (congrArg e h))
  obtain ⟨c', hc's, hc't⟩ := folkman21 S.card F' hle hF'
  let c (x y : Fin n) : Bool :=
    if hx : x ∈ S then
      if hy : y ∈ S then c' (E.symm ⟨x, hx⟩) (E.symm ⟨y, hy⟩) else false
    else false
  apply hFbad
  refine ⟨c, ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simpa [c, hx, hy] using hc's (E.symm ⟨x, hx⟩) (E.symm ⟨y, hy⟩)
    · simp [c, hx, hy]
    · simp [c, hx, hy]
    · simp [c, hx, hy]
  · intro x y z hxy hxz hyz hm
    have hx : x ∈ S := mem_filter.mpr ⟨mem_univ x, y, hxy⟩
    have hy : y ∈ S := mem_filter.mpr ⟨mem_univ y, x, hxy.symm⟩
    have hz : z ∈ S := mem_filter.mpr ⟨mem_univ z, x, hxz.symm⟩
    have hxy' : F'.Adj (E.symm ⟨x, hx⟩) (E.symm ⟨y, hy⟩) := by
      change F.Adj (E (E.symm ⟨x, hx⟩)).val (E (E.symm ⟨y, hy⟩)).val
      simpa only [Equiv.apply_symm_apply] using hxy
    have hxz' : F'.Adj (E.symm ⟨x, hx⟩) (E.symm ⟨z, hz⟩) := by
      change F.Adj (E (E.symm ⟨x, hx⟩)).val (E (E.symm ⟨z, hz⟩)).val
      simpa only [Equiv.apply_symm_apply] using hxz
    have hyz' : F'.Adj (E.symm ⟨y, hy⟩) (E.symm ⟨z, hz⟩) := by
      change F.Adj (E (E.symm ⟨y, hy⟩)).val (E (E.symm ⟨z, hz⟩)).val
      simpa only [Equiv.apply_symm_apply] using hyz
    simp only [c, dif_pos hx, dif_pos hy, dif_pos hz] at hm
    exact hc't _ _ _ hxy' hxz' hyz' hm

/-- Any `K₄`-free graph of maximum degree at most 7 admits a symmetric
2-edge-coloring with no monochromatic triangle, by iterating Bikov's 7-vertex
link-extension lemma. -/
private lemma color_max_deg_7
    (bikov : ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
      ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
        ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y))
    {m : ℕ} (Q : SimpleGraph (Fin m)) (hQ : Q.CliqueFree 4)
    (hdeg : ∀ w : Fin m, (univ.filter (Q.Adj w)).card ≤ 7) :
    ∃ c : Fin m → Fin m → Bool, (∀ x y, c x y = c y x) ∧
      ∀ x y z, Q.Adj x y → Q.Adj x z → Q.Adj y z →
        ¬ (c x y = c x z ∧ c x y = c y z) := by
  classical
  have noFour (w x y z : Fin m) (hwx : Q.Adj w x) (hwy : Q.Adj w y)
      (hwz : Q.Adj w z) (hxy : Q.Adj x y) (hxz : Q.Adj x z) (hyz : Q.Adj y z) : False := by
    have hwN : w ∉ ({x, y, z} : Finset (Fin m)) := by simp [hwx.ne, hwy.ne, hwz.ne]
    have hxN : x ∉ ({y, z} : Finset (Fin m)) := by simp [hxy.ne, hxz.ne]
    have hyN : y ∉ ({z} : Finset (Fin m)) := by simp [hyz.ne]
    apply hQ ({w, x, y, z} : Finset (Fin m))
    constructor
    · intro a ha b hb hab
      simp only [mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl <;>
        first | exact (hab rfl).elim | assumption | exact Q.symm.symm _ _ (by assumption)
    · rw [card_insert_of_notMem hwN, card_insert_of_notMem hxN, card_insert_of_notMem hyN]
      simp
  let Good (U : Finset (Fin m)) (c : Fin m → Fin m → Bool) : Prop :=
    ∀ x y z, x ∈ U → y ∈ U → z ∈ U → Q.Adj x y → Q.Adj x z → Q.Adj y z →
      ¬ (c x y = c x z ∧ c x y = c y z)
  have build (U : Finset (Fin m)) :
      ∃ c : Fin m → Fin m → Bool, (∀ x y, c x y = c y x) ∧ Good U c := by
    induction U using Finset.induction_on with
    | empty =>
      refine ⟨fun _ _ => false, fun _ _ => rfl, ?_⟩
      intro x _ _ hx
      simp at hx
    | @insert w U hw ih =>
      obtain ⟨c, hs, hc⟩ := ih
      let P := U.filter (Q.Adj w)
      have hp : P.card ≤ 7 := by
        have hsub : P ⊆ univ.filter (Q.Adj w) := fun a ha =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
        exact (card_le_card hsub).trans (hdeg w)
      let J : Fin P.card ≃ ↥P := (Fintype.equivFinOfCardEq (by simp)).symm
      let L : SimpleGraph (Fin P.card) := {
        Adj := fun i j => Q.Adj (J i).val (J j).val
        symm := ⟨fun _ _ h => Q.symm.symm _ _ h⟩
        loopless := ⟨fun _ h => Q.irrefl h⟩ }
      have hL : L.CliqueFree 3 := by
        intro T hT
        obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hT
        have hn (i : Fin P.card) : Q.Adj w (J i).val :=
          (mem_filter.mp (J i).property).2
        exact noFour w (J x).val (J y).val (J z).val (hn x) (hn y) (hn z) hxy hxz hyz
      obtain ⟨d, hd⟩ := bikov P.card L hp hL
        (fun i j => c (J i).val (J j).val) (fun i j => hs (J i).val (J j).val)
      let paint (a : Fin m) : Bool := if ha : a ∈ P then d (J.symm ⟨a, ha⟩) else false
      have valid (a b : Fin m) (ha : a ∈ P) (hb : b ∈ P) (hab : Q.Adj a b) :
          ¬ (paint a = c a b ∧ paint b = c a b) := by
        have he : L.Adj (J.symm ⟨a, ha⟩) (J.symm ⟨b, hb⟩) := by
          change Q.Adj (J (J.symm ⟨a, ha⟩)).val (J (J.symm ⟨b, hb⟩)).val
          simpa only [Equiv.apply_symm_apply] using hab
        simpa [paint, ha, hb] using hd _ _ he
      let c' (a b : Fin m) : Bool :=
        if a = w then paint b else if b = w then paint a else c a b
      refine ⟨c', ?_, ?_⟩
      · intro a b
        by_cases ha : a = w
        · by_cases hb : b = w
          · subst a; subst b; rfl
          · simp [c', ha, hb]
        · by_cases hb : b = w
          · simp [c', ha, hb]
          · simpa [c', ha, hb] using hs a b
      · intro x y z hx hy hz hxy hxz hyz hm
        have old (a : Fin m) (ha : a ∈ insert w U) (hna : a ≠ w) : a ∈ U :=
          (mem_insert.mp ha).resolve_left hna
        have near (a : Fin m) (ha : a ∈ insert w U) (hna : a ≠ w)
            (hwa : Q.Adj w a) : a ∈ P := mem_filter.mpr ⟨old a ha hna, hwa⟩
        by_cases ex : x = w
        · subst x
          have ey : y ≠ w := hxy.ne.symm
          have ez : z ≠ w := hxz.ne.symm
          have hh : paint y = paint z ∧ paint y = c y z := by simpa [c', ey, ez] using hm
          exact valid y z (near y hy ey hxy) (near z hz ez hxz) hyz
            ⟨hh.2, hh.1.symm.trans hh.2⟩
        · by_cases ey : y = w
          · subst y
            have ez : z ≠ w := hyz.ne.symm
            have hh : paint x = c x z ∧ paint x = paint z := by simpa [c', ex, ez] using hm
            exact valid x z (near x hx ex (Q.symm.symm _ _ hxy)) (near z hz ez hyz) hxz
              ⟨hh.1, hh.2.symm.trans hh.1⟩
          · by_cases ez : z = w
            · subst z
              have hh : c x y = paint x ∧ c x y = paint y := by simpa [c', ex, ey] using hm
              exact valid x y (near x hx ex (Q.symm.symm _ _ hxz))
                (near y hy ey (Q.symm.symm _ _ hyz)) hxy ⟨hh.1.symm, hh.2.symm⟩
            · exact hc x y z (old x hx ex) (old y hy ey) (old z hz ez) hxy hxz hyz
                (by simpa [c', ex, ey, ez] using hm)
  obtain ⟨c, hs, hc⟩ := build univ
  exact ⟨c, hs, fun x y z => hc x y z (mem_univ _) (mem_univ _) (mem_univ _)⟩

/-- Every 23-vertex subset of a `K₄`-free graph contains a 7-vertex optional
set, given `7 ≤ H(23)` and Bikov's 7-vertex link-extension lemma. -/
private lemma beta_of_coloring_23 (ramsey23 : 7 ≤ Erdos151.H 23)
    (bikov : ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
      ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
        ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y))
    {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (R : Finset (Fin n)) (hR : 23 ≤ R.card) :
    ∃ B : Finset (Fin n), B ⊆ R ∧ 7 ≤ B.card ∧
      ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ (K ⊆ B) := by
  classical
  obtain ⟨S, hSR, hS⟩ := exists_subset_card_eq hR
  let E : Fin 23 ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  let e : Fin 23 ↪ Fin n :=
    ⟨fun i => (E i).val, fun _ _ h => E.injective (Subtype.ext h)⟩
  let Q : SimpleGraph (Fin 23) := {
    Adj := fun i j => G.Adj (e i) (e j)
    symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
    loopless := ⟨fun _ h => G.irrefl h⟩ }
  have mapClique (U : Finset (Fin 23)) (hU : Q.IsClique (↑U : Set (Fin 23))) :
      G.IsClique (↑(U.map e) : Set (Fin n)) := by
    intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := mem_map.mp (show a ∈ U.map e from ha)
    obtain ⟨j, hj, rfl⟩ := mem_map.mp (show b ∈ U.map e from hb)
    exact hU hi hj (fun h => hab (congrArg e h))
  have hQ : Q.CliqueFree 4 := by
    intro U hU
    exact hG (U.map e) ⟨mapClique U hU.1, by simpa only [card_map] using hU.2⟩
  have hfree : ∃ B : Finset (Fin 23), 7 ≤ B.card ∧
      ∀ K : Finset (Fin 23), Q.IsBigMaximalClique K → ¬ (K ⊆ B) := by
    by_cases hlarge : ∃ w : Fin 23, 7 ≤ (univ.filter (Q.Adj w)).card
    · obtain ⟨w, hw⟩ := hlarge
      exact ⟨univ.filter (Q.Adj w), hw, neighborhood_free Q w _ (Subset.refl _)⟩
    · have hdeg (w : Fin 23) : (univ.filter (Q.Adj w)).card ≤ 7 := by
        have hlt : ¬ 7 ≤ (univ.filter (Q.Adj w)).card := fun h => hlarge ⟨w, h⟩
        omega
      obtain ⟨c, hs, hc⟩ := color_max_deg_7 bikov Q hQ hdeg
      obtain ⟨B, hB, havoid⟩ := free_of_coloring Q c hs hc
      exact ⟨B, ramsey23.trans hB, havoid⟩
  obtain ⟨B, hB, havoid⟩ := hfree
  refine ⟨B.map e, ?_, by simpa only [card_map] using hB, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    exact hSR (E i).property
  · intro K hK hKB
    let T := univ.filter (fun i : Fin 23 => e i ∈ K)
    have hmap : T.map e = K := by
      ext a
      constructor
      · intro ha
        obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
        exact (mem_filter.mp hi).2
      · intro ha
        obtain ⟨i, _, hi⟩ := mem_map.mp (hKB ha)
        exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by simpa only [hi] using ha⟩, hi⟩
    have hTB : T ⊆ B := by
      intro i hi
      have hiK : e i ∈ K := (mem_filter.mp hi).2
      obtain ⟨j, hj, he⟩ := mem_map.mp (hKB hiK)
      exact (e.injective he) ▸ hj
    apply havoid T ?_ hTB
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi j hj hij
      exact hK.1.1 (mem_filter.mp hi).2 (mem_filter.mp hj).2 (fun he => hij (e.injective he))
    · intro U hU hTU i hi
      have hKU : K ⊆ U.map e := by
        rw [← hmap]
        intro a ha
        obtain ⟨j, hj, he⟩ := mem_map.mp ha
        exact mem_map.mpr ⟨j, hTU hj, he⟩
      have hiK : e i ∈ K := hK.1.2 (mapClique U hU) hKU (mem_map.mpr ⟨i, hi, rfl⟩)
      exact mem_filter.mpr ⟨mem_univ _, hiK⟩
    · have hcard := congrArg Finset.card hmap
      rw [card_map] at hcard
      rw [hcard]
      exact hK.2

/-- Step 2: If a 27-vertex set `R` contains no 8-vertex optional set in `G`,
then `R` is disjoint from the support `S` of the minimal uncolorable subgraph `F`. -/
private lemma step2_disjoint
    (ramsey27Deg : Erdos151.Ramsey27MinDegreeSum)
    (bikov : ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
      ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
        ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y))
    (G F : SimpleGraph (Fin 53))
    (hG : G.CliqueFree 4) (hFG : F ≤ G)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card)
    (ht : ∀ b x, F.Adj b x →
      2 ≤ (univ.filter (fun z => F.Adj b z ∧ F.Adj x z)).card)
    (R : Finset (Fin 53)) (hR : R.card = 27)
    (hNo8 : ¬ ∃ B : Finset (Fin 53), B ⊆ R ∧ 8 ≤ B.card ∧
      ∀ K : Finset (Fin 53), G.IsBigMaximalClique K → ¬ (K ⊆ B)) :
    Disjoint (univ.filter (fun v : Fin 53 => ∃ x, F.Adj v x)) R := by
  let S : Finset (Fin 53) := univ.filter (fun v => ∃ x, F.Adj v x)
  let E : Fin 27 ≃ ↥R := (Fintype.equivFinOfCardEq (by simpa using hR)).symm
  let e : Fin 27 ↪ Fin 53 :=
    ⟨fun i => (E i).val, fun _ _ h => E.injective (Subtype.ext h)⟩
  let Q : SimpleGraph (Fin 27) := {
    Adj := fun i j => G.Adj (e i) (e j)
    symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
    loopless := ⟨fun _ h => G.irrefl h⟩ }
  have mapClique (U : Finset (Fin 27)) (hU : Q.IsClique (↑U : Set (Fin 27))) :
      G.IsClique (↑(U.map e) : Set (Fin 53)) := by
    intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := mem_map.mp (show a ∈ U.map e from ha)
    obtain ⟨j, hj, rfl⟩ := mem_map.mp (show b ∈ U.map e from hb)
    exact hU hi hj (fun h => hab (congrArg e h))
  have hQ : Q.CliqueFree 4 := by
    intro U hU
    exact hG (U.map e) ⟨mapClique U hU.1, by simpa only [card_map] using hU.2⟩
  have hQdeg : ∀ w : Fin 27, (univ.filter (Q.Adj w)).card ≤ 7 := by
    intro w
    by_contra hgt
    have h8 : 8 ≤ (univ.filter (Q.Adj w)).card := by omega
    apply hNo8
    refine ⟨(univ.filter (Q.Adj w)).map e, ?_, by simpa only [card_map] using h8, ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      exact (E i).property
    · apply neighborhood_free G (e w)
      intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  obtain ⟨col, hcs, hct⟩ := color_max_deg_7 bikov Q hQ hQdeg
  let UAdj (i j : Fin 27) : Prop :=
    Q.Adj i j ∧ ¬ ∃ w : Fin 53, G.Adj (e i) w ∧ G.Adj (e j) w
  let T (b : Bool) : SimpleGraph (Fin 27) := {
    Adj := fun i j => UAdj i j ∨ (Q.Adj i j ∧ (∃ k : Fin 27, Q.Adj i k ∧ Q.Adj j k) ∧ col i j = b)
    symm := ⟨fun i j h => by
      rcases h with ⟨hij, hnt⟩ | ⟨hij, ⟨k, hik, hjk⟩, hcol⟩
      · exact Or.inl ⟨hij.symm, fun ⟨w, hwj, hwi⟩ => hnt ⟨w, hwi, hwj⟩⟩
      · exact Or.inr ⟨hij.symm, ⟨k, hjk, hik⟩, (hcs j i).trans hcol⟩⟩
    loopless := ⟨fun i h => by
      rcases h with ⟨hii, _⟩ | ⟨hii, _⟩
      · exact Q.irrefl hii
      · exact Q.irrefl hii⟩ }
  have hT_tf (b : Bool) : (T b).CliqueFree 3 := by
    intro t ht'
    obtain ⟨i, j, k, hij, hik, hjk, -⟩ := is3Clique_iff.mp ht'
    have qij : Q.Adj i j := hij.elim (fun h => h.1) (fun h => h.1)
    have qik : Q.Adj i k := hik.elim (fun h => h.1) (fun h => h.1)
    have qjk : Q.Adj j k := hjk.elim (fun h => h.1) (fun h => h.1)
    have cij : col i j = b := hij.resolve_left (fun h => h.2 ⟨e k, qik, qjk⟩) |>.2.2
    have cik : col i k = b := hik.resolve_left (fun h => h.2 ⟨e j, qij, qjk.symm⟩) |>.2.2
    have cjk : col j k = b := hjk.resolve_left (fun h => h.2 ⟨e i, qij.symm, qik.symm⟩) |>.2.2
    exact hct i j k qij qik qjk ⟨cij.trans cik.symm, cij.trans cjk.symm⟩
  have hT_no8 (b : Bool) : ∀ s : Finset (Fin 27), ¬ (T b).IsNIndepSet 8 s := by
    intro s hs
    apply hNo8
    refine ⟨s.map e, ?_, by rw [card_map, hs.card_eq], ?_⟩
    · intro a ha
      obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      exact (E i).property
    · intro K hK hKs
      have hK_le3 : K.card ≤ 3 := by
        by_contra h4
        obtain ⟨K4, hK4sub, hK4c⟩ := exists_subset_card_eq (show 4 ≤ K.card by omega)
        exact hG K4 ⟨fun a ha b hb hab => hK.1.1 (hK4sub ha) (hK4sub hb) hab, hK4c⟩
      by_cases hK3 : K.card = 3
      · obtain ⟨a, b', c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp ⟨hK.1.1, hK3⟩
        obtain ⟨i, hi, rfl⟩ := mem_map.mp (hKs (by simp : a ∈ ({a, b', c} : Finset (Fin 53))))
        obtain ⟨j, hj, rfl⟩ := mem_map.mp (hKs (by simp : b' ∈ ({e i, b', c} : Finset (Fin 53))))
        obtain ⟨k, hk, rfl⟩ := mem_map.mp (hKs (by simp : c ∈ ({e i, e j, c} : Finset (Fin 53))))
        have qij : Q.Adj i j := hab
        have qik : Q.Adj i k := hac
        have qjk : Q.Adj j k := hbc
        have hne_col {u v : Fin 27} (hu : u ∈ s) (hv : v ∈ s) (quv : Q.Adj u v)
            (htri : ∃ r : Fin 27, Q.Adj u r ∧ Q.Adj v r) : col u v = !b := by
          cases hcb : col u v
          · cases b
            · exact (hs.isIndepSet hu hv quv.ne (Or.inr ⟨quv, htri, hcb⟩)).elim
            · rfl
          · cases b
            · rfl
            · exact (hs.isIndepSet hu hv quv.ne (Or.inr ⟨quv, htri, hcb⟩)).elim
        have c1 := hne_col hi hj qij ⟨k, qik, qjk⟩
        have c2 := hne_col hi hk qik ⟨j, qij, qjk.symm⟩
        have c3 := hne_col hj hk qjk ⟨i, qij.symm, qik.symm⟩
        exact hct i j k qij qik qjk ⟨c1.trans c2.symm, c1.trans c3.symm⟩
      · have hK2 : K.card = 2 := by have := hK.2; omega
        obtain ⟨a, b', hab_ne, rfl⟩ := card_eq_two.mp hK2
        obtain ⟨i, hi, rfl⟩ := mem_map.mp (hKs (by simp : a ∈ ({a, b'} : Finset (Fin 53))))
        obtain ⟨j, hj, rfl⟩ := mem_map.mp (hKs (by simp : b' ∈ ({e i, b'} : Finset (Fin 53))))
        have qij : Q.Adj i j := hK.1.1 (by simp) (by simp) hab_ne
        have hnoW : ¬ ∃ w : Fin 53, G.Adj (e i) w ∧ G.Adj (e j) w := by
          rintro ⟨w, hwi, hwj⟩
          have hcl : G.IsClique (↑(insert w ({e i, e j} : Finset (Fin 53))) : Set (Fin 53)) := by
            rw [coe_insert]
            apply hK.1.1.insert
            intro u hu _
            simp only [mem_coe, mem_insert, mem_singleton] at hu
            exact hu.elim (fun h => h ▸ hwi.symm) (fun h => h ▸ hwj.symm)
          have hwK : w ∈ ({e i, e j} : Finset (Fin 53)) :=
            hK.1.2 hcl (subset_insert _ _) (mem_insert_self _ _)
          simp only [mem_insert, mem_singleton] at hwK
          exact hwK.elim hwi.ne.symm hwj.ne.symm
        exact hs.isIndepSet hi hj qij.ne (Or.inl ⟨qij, hnoW⟩)
  have hdeg_sum (x : Fin 27) :
      (univ.filter ((T true).Adj x)).card + (univ.filter ((T false).Adj x)).card ≤
        (univ.filter (Q.Adj x)).card + (univ.filter (UAdj x)).card := by
    let Nt := univ.filter ((T true).Adj x)
    let Nf := univ.filter ((T false).Adj x)
    have hUnion : Nt ∪ Nf ⊆ univ.filter (Q.Adj x) := by
      intro y hy
      rcases mem_union.mp hy with h | h
      · rcases (mem_filter.mp h).2 with ⟨hq, _⟩ | ⟨hq, _⟩ <;>
          exact mem_filter.mpr ⟨mem_univ _, hq⟩
      · rcases (mem_filter.mp h).2 with ⟨hq, _⟩ | ⟨hq, _⟩ <;>
          exact mem_filter.mpr ⟨mem_univ _, hq⟩
    have hInter : Nt ∩ Nf ⊆ univ.filter (UAdj x) := by
      intro y hy
      obtain ⟨h1, h2⟩ := mem_inter.mp hy
      rcases (mem_filter.mp h1).2 with hu | ⟨_, _, hct'⟩
      · exact mem_filter.mpr ⟨mem_univ _, hu⟩
      · rcases (mem_filter.mp h2).2 with hu | ⟨_, _, hcf'⟩
        · exact mem_filter.mpr ⟨mem_univ _, hu⟩
        · rw [hct'] at hcf'
          cases hcf'
    have hcard := card_union_add_card_inter Nt Nf
    have h1 := card_le_card hUnion
    have h2 := card_le_card hInter
    change Nt.card + Nf.card ≤ (univ.filter (Q.Adj x)).card + (univ.filter (UAdj x)).card
    omega
  let A : Finset (Fin 27) := univ.filter (fun i : Fin 27 => e i ∈ S)
  have hU_le3 (x : Fin 27) (hx : x ∈ A) : (univ.filter (UAdj x)).card ≤ 3 := by
    have hxS : ∃ z, F.Adj (e x) z := (mem_filter.mp (mem_filter.mp hx).2).2
    have hsub : (univ.filter (UAdj x)).map e ⊆
        (univ.filter (G.Adj (e x))) \ (univ.filter (F.Adj (e x))) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
      obtain ⟨hq, hnt⟩ := (mem_filter.mp hy).2
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hq⟩, fun hfxy => ?_⟩
      have hpos : 0 < (univ.filter (fun w => F.Adj (e x) w ∧ F.Adj (e y) w)).card :=
        lt_of_lt_of_le (by decide : 0 < 2) (ht (e x) (e y) (mem_filter.mp hfxy).2)
      obtain ⟨w, hw⟩ := card_pos.mp hpos
      obtain ⟨h1, h2⟩ := (mem_filter.mp hw).2
      exact hnt ⟨w, hFG h1, hFG h2⟩
    have hle := card_le_card hsub
    rw [card_map] at hle
    exact hle.trans (non_F_neighbors_le_three G F hFG hd hf hxS)
  have hQ_le_m2 (x : Fin 27) (hx : x ∈ A) :
      (univ.filter (Q.Adj x)).card ≤ (A.card - 1) + 3 := by
    have hxS : ∃ z, F.Adj (e x) z := (mem_filter.mp (mem_filter.mp hx).2).2
    have hsub : (univ.filter (Q.Adj x)).map e ⊆
        (A.erase x).map e ∪ ((univ.filter (G.Adj (e x))) \ (univ.filter (F.Adj (e x)))) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
      have hq : G.Adj (e x) (e y) := (mem_filter.mp hy).2
      by_cases hfxy : F.Adj (e x) (e y)
      · refine mem_union.mpr (Or.inl (mem_map.mpr ⟨y, mem_erase.mpr ⟨fun h => hq.ne (congrArg e h.symm), ?_⟩, rfl⟩))
        exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, e x, hfxy.symm⟩⟩
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hq⟩, fun h => hfxy (mem_filter.mp h).2⟩))
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_map, card_map, card_erase_of_mem hx] at hle
    have h3 := non_F_neighbors_le_three G F hFG hd hf hxS
    omega
  have hA_empty : A.card = 0 := by
    by_contra hne
    have hpos : 1 ≤ A.card := by omega
    by_cases h5 : 5 ≤ A.card
    · obtain ⟨A5, hA5sub, hA5c⟩ := exists_subset_card_eq h5
      have hlo1 : 26 ≤ ∑ x ∈ A5, (univ.filter ((T true).Adj x)).card := by
        convert (ramsey27Deg (T true) (hT_tf true) (hT_no8 true) A5).2.2.2.2 hA5c
      have hlo2 : 26 ≤ ∑ x ∈ A5, (univ.filter ((T false).Adj x)).card := by
        convert (ramsey27Deg (T false) (hT_tf false) (hT_no8 false) A5).2.2.2.2 hA5c
      have hhi : ∑ x ∈ A5, ((univ.filter ((T true).Adj x)).card +
          (univ.filter ((T false).Adj x)).card) ≤ ∑ _x ∈ A5, (10 : ℕ) :=
        sum_le_sum fun x hx => by
          have h1 := hdeg_sum x
          have h2 := hQdeg x
          have h3 := hU_le3 x (hA5sub hx)
          omega
      rw [sum_add_distrib] at hhi
      simp [hA5c] at hhi
      omega
    · have hlo := ramsey27Deg (T true) (hT_tf true) (hT_no8 true) A
      have hlo' := ramsey27Deg (T false) (hT_tf false) (hT_no8 false) A
      have hhi : ∑ x ∈ A, ((univ.filter ((T true).Adj x)).card +
          (univ.filter ((T false).Adj x)).card) ≤ ∑ _x ∈ A, (A.card + 5) :=
        sum_le_sum fun x hx => by
          have h1 := hdeg_sum x
          have h2 := hQ_le_m2 x hx
          have h3 := hU_le3 x hx
          omega
      rw [sum_add_distrib] at hhi
      simp only [sum_const, smul_eq_mul] at hhi
      have hcases : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
      rcases hcases with hc | hc | hc | hc
      · have a1 : 4 ≤ ∑ x ∈ A, (univ.filter ((T true).Adj x)).card := by convert hlo.1 hc
        have a2 : 4 ≤ ∑ x ∈ A, (univ.filter ((T false).Adj x)).card := by convert hlo'.1 hc
        rw [hc] at hhi; omega
      · have a1 : 9 ≤ ∑ x ∈ A, (univ.filter ((T true).Adj x)).card := by convert hlo.2.1 hc
        have a2 : 9 ≤ ∑ x ∈ A, (univ.filter ((T false).Adj x)).card := by convert hlo'.2.1 hc
        rw [hc] at hhi; omega
      · have a1 : 14 ≤ ∑ x ∈ A, (univ.filter ((T true).Adj x)).card := by convert hlo.2.2.1 hc
        have a2 : 14 ≤ ∑ x ∈ A, (univ.filter ((T false).Adj x)).card := by convert hlo'.2.2.1 hc
        rw [hc] at hhi; omega
      · have a1 : 20 ≤ ∑ x ∈ A, (univ.filter ((T true).Adj x)).card := by convert hlo.2.2.2.1 hc
        have a2 : 20 ≤ ∑ x ∈ A, (univ.filter ((T false).Adj x)).card := by convert hlo'.2.2.2.1 hc
        rw [hc] at hhi; omega
  refine disjoint_left.mpr fun v hvS hvR => ?_
  have hmem : E.symm ⟨v, hvR⟩ ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change (E (E.symm ⟨v, hvR⟩)).val ∈ S
    simpa only [Equiv.apply_symm_apply] using hvS
  have := card_pos.mpr ⟨_, hmem⟩
  omega

/-- Step 3 helper: given a 4-anchor certificate `(A, D)` with `|D| = 26`,
`S ∩ R = ∅`, and a fifth vertex `y ∈ S \ A` such that `insert y A` is optional,
extract a 7-vertex optional set `B ⊆ R \ N_G(y)` via `7 ≤ H(23)` to obtain a
12-vertex optional set `insert y A ∪ B`. -/
private lemma extend_with_fifth
    (ramsey23 : 7 ≤ Erdos151.H 23)
    (bikov : ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
      ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
        ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y))
    (G F : SimpleGraph (Fin 53))
    (hG : G.CliqueFree 4) (hFG : F ≤ G)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card)
    (A D : Finset (Fin 53)) (I : Fin 53 → Finset (Fin 53))
    (hAc : A.card = 4) (hDc : D.card = 26) (hAD : A ⊆ D)
    (hcov : ∀ w ∈ A, (univ.filter (G.Adj w)) \ I w ⊆ D)
    (hlink : ∀ w ∈ A, ∀ x ∈ I w, G.Adj w x ∧ ∃ z, G.Adj w z ∧ G.Adj x z)
    (hind : ∀ w ∈ A, ∀ x ∈ I w, ∀ y ∈ I w, ¬ G.Adj x y)
    (hself : ∀ w ∈ A, ∀ x ∈ A, G.Adj w x → x ∈ I w)
    (hdisjSR : Disjoint (univ.filter (fun v : Fin 53 => ∃ x, F.Adj v x)) (univ \ D))
    (y : Fin 53) (hyS : ∃ x, F.Adj y x) (hyA : y ∉ A)
    (hyOpt : ∀ K : Finset (Fin 53), G.IsBigMaximalClique K → ¬ (K ⊆ insert y A)) :
    G.cliqueTransversalNumber ≤ 53 - 12 := by
  let S : Finset (Fin 53) := univ.filter (fun v => ∃ x, F.Adj v x)
  let R : Finset (Fin 53) := univ \ D
  have hRc : R.card = 27 := by
    dsimp [R]
    rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, hDc]
  have hySm : y ∈ S := mem_filter.mpr ⟨mem_univ y, hyS⟩
  have hRNy : (R ∩ univ.filter (G.Adj y)).card ≤ 3 := by
    have hsub : R ∩ univ.filter (G.Adj y) ⊆
        (univ.filter (G.Adj y)) \ (univ.filter (F.Adj y)) := by
      intro z hz
      obtain ⟨hzR, hzNy⟩ := mem_inter.mp hz
      refine mem_sdiff.mpr ⟨hzNy, fun hfyz => ?_⟩
      have hzS : z ∈ S := mem_filter.mpr ⟨mem_univ z, y, (mem_filter.mp hfyz).2.symm⟩
      exact disjoint_left.mp hdisjSR hzS hzR
    exact (card_le_card hsub).trans (non_F_neighbors_le_three G F hFG hd hf hyS)
  have hR'c : 23 ≤ (R \ univ.filter (G.Adj y)).card := by
    have hsd := card_sdiff_add_card_inter R (univ.filter (G.Adj y))
    omega
  obtain ⟨B, hBR', hBc, hBopt⟩ := beta_of_coloring_23 ramsey23 bikov G hG _ hR'c
  have hBR : B ⊆ R := fun z hz => (mem_sdiff.mp (hBR' hz)).1
  have hBnoY : ∀ z ∈ B, ¬ G.Adj y z := fun z hz hyz =>
    (mem_sdiff.mp (hBR' hz)).2 (mem_filter.mpr ⟨mem_univ z, hyz⟩)
  have hyB : y ∉ B := fun hyb => disjoint_left.mp hdisjSR hySm (hBR hyb)
  have hdisjAB : Disjoint A B := disjoint_left.mpr fun z hzA hzB =>
    (mem_sdiff.mp (hBR hzB)).2 (hAD hzA)
  have hdisjYA_B : Disjoint (insert y A) B := disjoint_left.mpr fun z hz1 hz2 => by
    rcases mem_insert.mp hz1 with rfl | hzA
    · exact hyB hz2
    · exact disjoint_left.mp hdisjAB hzA hz2
  refine transversal_le_of_free G (insert y A ∪ B) ?_ ?_
  · rw [card_union_of_disjoint hdisjYA_B, card_insert_of_notMem hyA, hAc]
    omega
  · intro K hK hKU
    by_cases hyK : y ∈ K
    · apply hyOpt K hK
      intro z hzK
      rcases mem_union.mp (hKU hzK) with hzYA | hzB
      · exact hzYA
      · have hzy : y ≠ z := fun h => hyB (h ▸ hzB)
        exact (hBnoY z hzB (hK.1.1 hyK hzK hzy)).elim
    · apply free_set_deletion G A D B I hcov hlink hind hself hBR hBopt K hK
      intro z hzK
      rcases mem_union.mp (hKU hzK) with hzYA | hzB
      · rcases mem_insert.mp hzYA with rfl | hzA
        · exact (hyK hzK).elim
        · exact mem_union.mpr (Or.inl hzA)
      · exact mem_union.mpr (Or.inr hzB)

/-- Step 4: in the equality case `|S| = 21` and `|S ∩ N_G(b)| = 11`, an
edge-counting and pigeonhole swap produces a 12-vertex optional set directly. -/
private lemma step4_swap_21
    (G F : SimpleGraph (Fin 53)) (hFG : F ≤ G)
    (hd : ∀ v, (univ.filter (G.Adj v)).card ≤ 11)
    (hf : ∀ b x, F.Adj b x → 8 ≤ (univ.filter (F.Adj b)).card)
    (hScard : (univ.filter (fun v : Fin 53 => ∃ x, F.Adj v x)).card = 21)
    (b : Fin 53)
    (hCcard : ((univ.filter (fun v : Fin 53 => ∃ x, F.Adj v x)) ∩
      univ.filter (G.Adj b)).card = 11) :
    G.cliqueTransversalNumber ≤ 53 - 12 := by
  let S : Finset (Fin 53) := univ.filter (fun v => ∃ x, F.Adj v x)
  let C : Finset (Fin 53) := S ∩ univ.filter (G.Adj b)
  let W : Finset (Fin 53) := univ \ S
  have hCS : C ⊆ S := inter_subset_left
  have hCNb : C ⊆ univ.filter (G.Adj b) := inter_subset_right
  have hS21 : S.card = 21 := hScard
  have hC11 : C.card = 11 := hCcard
  have hWc : W.card = 32 := by
    dsimp [W]
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS21]
  have hdisjCW : Disjoint C W := disjoint_left.mpr fun z hzC hzW =>
    (mem_sdiff.mp hzW).2 (hCS hzC)
  by_cases hzero : ∃ u ∈ W, ∀ c ∈ C, ¬ G.Adj u c
  · obtain ⟨u, huW, huNo⟩ := hzero
    have huC : u ∉ C := fun h => disjoint_left.mp hdisjCW h huW
    refine transversal_le_of_free G (insert u C) ?_ ?_
    · rw [card_insert_of_notMem huC, hC11]
    · intro K hK hKuC
      by_cases huK : u ∈ K
      · have hpos : 0 < (K.erase u).card := by
          rw [card_erase_of_mem huK]
          have := hK.2
          omega
        obtain ⟨c, hc⟩ := card_pos.mp hpos
        have hcu : c ≠ u := (mem_erase.mp hc).1
        have hcK : c ∈ K := (mem_erase.mp hc).2
        have hcC : c ∈ C := (mem_insert.mp (hKuC hcK)).resolve_left hcu
        exact huNo c hcC (hK.1.1 huK hcK hcu.symm)
      · apply neighborhood_free G b C hCNb K hK
        intro z hzK
        exact (mem_insert.mp (hKuC hzK)).resolve_left (fun h => huK (h ▸ hzK))
  · have hge1 : ∀ u ∈ W, 1 ≤ (C.filter (G.Adj u)).card := by
      intro u huW
      by_contra h0
      apply hzero
      refine ⟨u, huW, fun c hcC huc => ?_⟩
      have : 0 < (C.filter (G.Adj u)).card := card_pos.mpr ⟨c, mem_filter.mpr ⟨hcC, huc⟩⟩
      omega
    have hdouble : ∑ u ∈ W, (C.filter (G.Adj u)).card =
        ∑ c ∈ C, (W.filter (G.Adj c)).card := by
      have hL : ∑ u ∈ W, (C.filter (G.Adj u)).card =
          ∑ u ∈ W, ∑ c ∈ C, (if G.Adj u c then (1 : ℕ) else 0) :=
        sum_congr rfl fun u _ => by rw [← sum_filter]; simp
      have hR : ∑ c ∈ C, (W.filter (G.Adj c)).card =
          ∑ c ∈ C, ∑ u ∈ W, (if G.Adj u c then (1 : ℕ) else 0) :=
        sum_congr rfl fun c _ => by
          rw [← sum_filter]
          have heq : W.filter (fun u => G.Adj u c) = W.filter (G.Adj c) := by
            ext u
            simp only [mem_filter]
            exact ⟨fun ⟨hu, h⟩ => ⟨hu, h.symm⟩, fun ⟨hu, h⟩ => ⟨hu, h.symm⟩⟩
          rw [heq]
          simp
      rw [hL, hR, sum_comm]
    have hsum_le33 : ∑ u ∈ W, (C.filter (G.Adj u)).card ≤ 33 := by
      rw [hdouble]
      calc ∑ c ∈ C, (W.filter (G.Adj c)).card
          ≤ ∑ _c ∈ C, (3 : ℕ) := sum_le_sum fun c hcC => by
              have hcS : ∃ x, F.Adj c x := (mem_filter.mp (hCS hcC)).2
              have hsub : W.filter (G.Adj c) ⊆
                  (univ.filter (G.Adj c)) \ (univ.filter (F.Adj c)) := by
                intro u hu
                obtain ⟨huW, hcu⟩ := mem_filter.mp hu
                refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ u, hcu⟩, fun hfcu => ?_⟩
                exact (mem_sdiff.mp huW).2
                  (mem_filter.mpr ⟨mem_univ u, c, (mem_filter.mp hfcu).2.symm⟩)
              exact (card_le_card hsub).trans (non_F_neighbors_le_three G F hFG hd hf hcS)
        _ = 33 := by simp [show C.card = 11 from hCcard]
    let W1 : Finset (Fin 53) := W.filter (fun u => (C.filter (G.Adj u)).card = 1)
    let W2 : Finset (Fin 53) := W \ W1
    have hW1sub : W1 ⊆ W := filter_subset _ _
    have hW12 : W1 ∪ W2 = W := union_sdiff_of_subset hW1sub
    have hWdisj : Disjoint W1 W2 := disjoint_sdiff
    have hW1_card : 31 ≤ W1.card := by
      have h1 : W1.card = ∑ u ∈ W1, (C.filter (G.Adj u)).card := by
        calc W1.card = ∑ _u ∈ W1, (1 : ℕ) := by simp
          _ = ∑ u ∈ W1, (C.filter (G.Adj u)).card :=
              sum_congr rfl fun u hu => ((mem_filter.mp hu).2).symm
      have h2 : 2 * W2.card ≤ ∑ u ∈ W2, (C.filter (G.Adj u)).card := by
        calc 2 * W2.card = ∑ _u ∈ W2, (2 : ℕ) := by simp [Nat.mul_comm]
          _ ≤ ∑ u ∈ W2, (C.filter (G.Adj u)).card := sum_le_sum fun u hu => by
              obtain ⟨huW, huN1⟩ := mem_sdiff.mp hu
              have hne1 : (C.filter (G.Adj u)).card ≠ 1 := fun h =>
                huN1 (mem_filter.mpr ⟨huW, h⟩)
              have h1' := hge1 u huW
              omega
      have hsumSplit : ∑ u ∈ W, (C.filter (G.Adj u)).card =
          (∑ u ∈ W1, (C.filter (G.Adj u)).card) + ∑ u ∈ W2, (C.filter (G.Adj u)).card := by
        rw [← hW12, sum_union hWdisj]
      have hWcardSplit : W1.card + W2.card = W.card := by
        rw [← card_union_of_disjoint hWdisj, hW12]
      omega
    have huniq : ∀ u ∈ W1, ∃ a ∈ C, C.filter (G.Adj u) = {a} := fun u hu => by
      obtain ⟨a, ha⟩ := card_eq_one.mp (mem_filter.mp hu).2
      have haMem : a ∈ C.filter (G.Adj u) := by simp [ha]
      exact ⟨a, (mem_filter.mp haMem).1, ha⟩
    let f (u : Fin 53) : Fin 53 := if hu : u ∈ W1 then Classical.choose (huniq u hu) else b
    have hf_spec (u : Fin 53) (hu : u ∈ W1) : f u ∈ C ∧ C.filter (G.Adj u) = {f u} := by
      simpa only [f, dif_pos hu] using Classical.choose_spec (huniq u hu)
    have hmaps : Set.MapsTo f (↑W1 : Set (Fin 53)) (↑C : Set (Fin 53)) := fun u hu =>
      (hf_spec u hu).1
    have hlt : C.card < W1.card := by omega
    obtain ⟨u, huW1, v, hvW1, huv_ne, hfuv⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    let a : Fin 53 := f u
    have haC : a ∈ C := (hf_spec u huW1).1
    have huFilt : C.filter (G.Adj u) = {a} := (hf_spec u huW1).2
    have hvFilt : C.filter (G.Adj v) = {a} := by
      have h1 := (hf_spec v hvW1).2
      rw [← hfuv] at h1
      exact h1
    have hau : G.Adj a u := (mem_filter.mp (by rw [huFilt]; simp : a ∈ C.filter (G.Adj u))).2.symm
    have hav : G.Adj a v := (mem_filter.mp (by rw [hvFilt]; simp : a ∈ C.filter (G.Adj v))).2.symm
    have huW : u ∈ W := hW1sub huW1
    have hvW : v ∈ W := hW1sub hvW1
    let Bstar : Finset (Fin 53) := C.erase a ∪ {u, v}
    have hdisj_er : Disjoint (C.erase a) ({u, v} : Finset (Fin 53)) :=
      disjoint_left.mpr fun z hz1 hz2 => by
        have hzC : z ∈ C := mem_of_mem_erase hz1
        simp only [mem_insert, mem_singleton] at hz2
        rcases hz2 with rfl | rfl
        · exact disjoint_left.mp hdisjCW hzC huW
        · exact disjoint_left.mp hdisjCW hzC hvW
    have hno_cross : ∀ x ∈ C.erase a, ∀ y ∈ ({u, v} : Finset (Fin 53)), ¬ G.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨hxa, hxC⟩ := mem_erase.mp hx
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with hyu | hyv
      · rw [hyu] at hxy
        have hxmem : x ∈ C.filter (G.Adj u) := mem_filter.mpr ⟨hxC, hxy.symm⟩
        rw [huFilt, mem_singleton] at hxmem
        exact hxa hxmem
      · rw [hyv] at hxy
        have hxmem : x ∈ C.filter (G.Adj v) := mem_filter.mpr ⟨hxC, hxy.symm⟩
        rw [hvFilt, mem_singleton] at hxmem
        exact hxa hxmem
    refine transversal_le_of_free G Bstar ?_ ?_
    · dsimp [Bstar]
      rw [card_union_of_disjoint hdisj_er, card_erase_of_mem haC, card_pair huv_ne, hC11]
    · intro K hK hKB
      by_cases hK_uv : ∃ y ∈ K, y ∈ ({u, v} : Finset (Fin 53))
      · obtain ⟨y, hyK, hyUV⟩ := hK_uv
        have hKsubUV : K ⊆ ({u, v} : Finset (Fin 53)) := by
          intro x hxK
          rcases mem_union.mp (hKB hxK) with hxC | hxUV
          · have hxy : x ≠ y := fun h => disjoint_left.mp hdisj_er hxC (h ▸ hyUV)
            exact (hno_cross x hxC y hyUV (hK.1.1 hxK hyK hxy)).elim
          · exact hxUV
        have hcl : G.IsClique (↑(insert a K) : Set (Fin 53)) := by
          rw [coe_insert]
          apply hK.1.1.insert
          intro x hx _
          have hxUV := hKsubUV hx
          simp only [mem_insert, mem_singleton] at hxUV
          exact hxUV.elim (fun h => h ▸ hau) (fun h => h ▸ hav)
        have haK : a ∈ K := hK.1.2 hcl (subset_insert a K) (mem_insert_self a K)
        have haUV := hKsubUV haK
        simp only [mem_insert, mem_singleton] at haUV
        rcases haUV with hau' | hav'
        · exact disjoint_left.mp hdisjCW haC (hau' ▸ huW)
        · exact disjoint_left.mp hdisjCW haC (hav' ▸ hvW)
      · apply neighborhood_free G b (C.erase a) ((erase_subset a C).trans hCNb) K hK
        intro x hxK
        rcases mem_union.mp (hKB hxK) with hxC | hxUV
        · exact hxC
        · exact (hK_uv ⟨x, hxK, hxUV⟩).elim

/-- Main theorem for the `n = 53`, `H(53) = 12` core case. -/
theorem main
    (ramsey28 : 8 ≤ Erdos151.H 28)
    (ramsey23 : 7 ≤ Erdos151.H 23)
    (folkman21 : Erdos151.FolkmanEdge334)
    (ramsey27Deg : Erdos151.Ramsey27MinDegreeSum)
    (h4 : H4)
    (G : SimpleGraph (Fin 53)) (hG : G.CliqueFree 4)
    (hBound : Erdos151.H 53 ≤ 12) (h12 : 12 ≤ Erdos151.H 53)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H 53) :
    cliqueTransversalNumber G ≤ 53 - Erdos151.H 53 := by
  have hH : Erdos151.H 53 = 12 := by omega
  have hd (v : Fin 53) : (univ.filter (G.Adj v)).card ≤ 11 := by
    have := hdeg v
    omega
  rw [hH]
  obtain hgood | ⟨F, hFG, he, hFbad, hf, ht, hsey⟩ :=
    oma151_h12_core G hG h12 h4
  · exact hgood
  have hF : F.CliqueFree 4 := by
    intro K hK
    exact hG K ⟨fun a ha b hb hab => hFG (hK.1 ha hb hab), hK.2⟩
  let S : Finset (Fin 53) := univ.filter (fun v => ∃ x, F.Adj v x)
  have hS21 : 21 ≤ S.card := support_card_ge_21 folkman21 F hF hFbad
  obtain ⟨A, D, I, hAc, hDc, hAD, hcov, hlink, hind, hself, hshape⟩ :=
    oma151_h12_star_or_square G F hG hFG he hd hf ht hsey
  have hcov' : ∀ w ∈ A, (univ.filter (G.Adj w)) \ I w ⊆ D := fun w hw x hx =>
    hcov w hw x (mem_filter.mp (mem_sdiff.mp hx).1).2 (mem_sdiff.mp hx).2
  by_cases hD25 : D.card ≤ 25
  · exact extend_from_28 ramsey28 h4.1 G hG A D I (k := 12)
      (by omega) (by omega) hAD hcov' hlink hind hself
  have hD26 : D.card = 26 := by omega
  let R : Finset (Fin 53) := univ \ D
  have hRc : R.card = 27 := by
    dsimp [R]
    rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, hD26]
  by_cases hHas8 : ∃ B : Finset (Fin 53), B ⊆ R ∧ 8 ≤ B.card ∧
      ∀ K : Finset (Fin 53), G.IsBigMaximalClique K → ¬ (K ⊆ B)
  · obtain ⟨B, hBR, hBc, hBopt⟩ := hHas8
    have hdisjAB : Disjoint A B := disjoint_left.mpr fun z hzA hzB =>
      (mem_sdiff.mp (hBR hzB)).2 (hAD hzA)
    refine transversal_le_of_free G (A ∪ B) ?_ ?_
    · rw [card_union_of_disjoint hdisjAB, hAc]; omega
    · exact free_set_deletion G A D B I hcov' hlink hind hself hBR hBopt
  have hdisjSR : Disjoint S R :=
    step2_disjoint ramsey27Deg h4.1 G F hG hFG hd hf ht R hRc hHas8
  rcases hshape with ⟨b, L, hbe, hLF, hLc, hLind, hAeq⟩ | ⟨p, hpe, hAp⟩
  · -- Star branch: `A = insert b L`
    let BadB : Finset (Fin 53) := S ∩ insert b (univ.filter (G.Adj b))
    let BadL (x : Fin 53) : Finset (Fin 53) :=
      S.filter (fun y => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z)
    let Excl : Finset (Fin 53) := BadB ∪ L.biUnion BadL
    have hBadB_le12 : BadB.card ≤ 12 := by
      have h1 : BadB.card ≤ (insert b (univ.filter (G.Adj b))).card :=
        card_le_card inter_subset_right
      have h2 : (insert b (univ.filter (G.Adj b))).card ≤ (univ.filter (G.Adj b)).card + 1 :=
        card_insert_le _ _
      have h3 := hd b
      omega
    have hBadL_le3 (x : Fin 53) (hx : x ∈ L) : (BadL x).card ≤ 3 := by
      have hxb : F.Adj x b := (mem_filter.mp (hLF hx)).2.symm
      have hsub : BadL x ⊆ (univ.filter (G.Adj x)) \ (univ.filter (F.Adj x)) := by
        intro y hy
        obtain ⟨_, hxy, hnt⟩ := mem_filter.mp hy
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ y, hxy⟩, fun hfxy => ?_⟩
        have hpos : 0 < (univ.filter (fun z => F.Adj x z ∧ F.Adj y z)).card :=
          lt_of_lt_of_le (by decide : 0 < 2) (ht x y (mem_filter.mp hfxy).2)
        obtain ⟨z, hz⟩ := card_pos.mp hpos
        obtain ⟨h1, h2⟩ := (mem_filter.mp hz).2
        exact hnt ⟨z, hFG h1, hFG h2⟩
      exact (card_le_card hsub).trans (non_F_neighbors_le_three G F hFG hd hf ⟨b, hxb⟩)
    have hBi_le9 : (L.biUnion BadL).card ≤ 9 := by
      calc (L.biUnion BadL).card
          ≤ ∑ x ∈ L, (BadL x).card := card_biUnion_le
        _ ≤ ∑ _x ∈ L, (3 : ℕ) := sum_le_sum hBadL_le3
        _ = 9 := by simp [hLc]
    by_cases hExistY : ∃ y ∈ S, y ∉ Excl
    · obtain ⟨y, hySm, hyNotExcl⟩ := hExistY
      have hyNotBadB : y ∉ BadB := fun h => hyNotExcl (mem_union.mpr (Or.inl h))
      have hyNeB : y ≠ b := fun h => hyNotBadB (mem_inter.mpr ⟨hySm, by simp [h]⟩)
      have hyNotAdjB : ¬ G.Adj b y := fun h =>
        hyNotBadB (mem_inter.mpr ⟨hySm, mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ y, h⟩))⟩)
      have hyNotL : y ∉ L := fun hyL => hyNotAdjB (hFG (mem_filter.mp (hLF hyL)).2)
      have hyNotA : y ∉ A := by
        rw [hAeq]
        simp [hyNeB, hyNotL]
      have hyS : ∃ x, F.Adj y x := (mem_filter.mp hySm).2
      have hyOpt : ∀ K : Finset (Fin 53), G.IsBigMaximalClique K → ¬ (K ⊆ insert y A) := by
        intro K hK hKsub
        by_cases hyK : y ∈ K
        · have hbNotK : b ∉ K := fun hbK => hyNotAdjB (hK.1.1 hbK hyK hyNeB.symm)
          have hKerSubL : K.erase y ⊆ L := by
            intro x hx
            have hxy : x ≠ y := (mem_erase.mp hx).1
            have hxK : x ∈ K := (mem_erase.mp hx).2
            have hxA : x ∈ A := (mem_insert.mp (hKsub hxK)).resolve_left hxy
            rw [hAeq] at hxA
            exact (mem_insert.mp hxA).resolve_left (fun h => hbNotK (h ▸ hxK))
          have hKerLe1 : (K.erase y).card ≤ 1 := by
            by_contra h2
            obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (by omega : 1 < (K.erase y).card)
            exact hLind x1 (hKerSubL hx1) x2 (hKerSubL hx2)
              (hK.1.1 (mem_of_mem_erase hx1) (mem_of_mem_erase hx2) hx12)
          have hKerEq1 : (K.erase y).card = 1 := by
            rw [card_erase_of_mem hyK] at hKerLe1 ⊢
            have hK2 := hK.2
            omega
          obtain ⟨x, hxEq⟩ := card_eq_one.mp hKerEq1
          have hxEr : x ∈ K.erase y := by simp [hxEq]
          have hxL : x ∈ L := hKerSubL hxEr
          have hxy_ne : x ≠ y := (mem_erase.mp hxEr).1
          have hxK : x ∈ K := (mem_erase.mp hxEr).2
          have hxy : G.Adj x y := hK.1.1 hxK hyK hxy_ne
          have hyNotBadL : y ∉ BadL x := fun h =>
            hyNotExcl (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨x, hxL, h⟩)))
          have htri : ∃ z, G.Adj x z ∧ G.Adj y z := by
            by_contra hnt
            exact hyNotBadL (mem_filter.mpr ⟨hySm, hxy, hnt⟩)
          obtain ⟨z, hxz, hyz⟩ := htri
          have hKeq : K = {y, x} := by
            ext u
            constructor
            · intro hu
              by_cases huy : u = y
              · simp [huy]
              · have huEr : u ∈ K.erase y := mem_erase.mpr ⟨huy, hu⟩
                rw [hxEq, mem_singleton] at huEr
                simp [huEr]
            · intro hu
              simp only [mem_insert, mem_singleton] at hu
              exact hu.elim (fun h => h ▸ hyK) (fun h => h ▸ hxK)
          have hcl : G.IsClique (↑(insert z K) : Set (Fin 53)) := by
            rw [coe_insert]
            apply hK.1.1.insert
            intro u hu _
            have : u = y ∨ u = x := by simpa [hKeq] using hu
            exact this.elim (fun h => h ▸ hyz.symm) (fun h => h ▸ hxz.symm)
          have hzK : z ∈ K := hK.1.2 hcl (subset_insert z K) (mem_insert_self z K)
          have : z = y ∨ z = x := by simpa [hKeq] using hzK
          exact this.elim hyz.ne.symm hxz.ne.symm
        · apply free_set_deletion G A D ∅ I hcov' hlink hind hself
            (empty_subset _) (fun _ hK' hsub => by
              have h1 := card_le_card hsub; rw [card_empty] at h1; have h2 := hK'.2; omega) K hK
          intro z hzK
          exact mem_union.mpr (Or.inl ((mem_insert.mp (hKsub hzK)).resolve_left
            (fun h => hyK (h ▸ hzK))))
      exact extend_with_fifth ramsey23 h4.1 G F hG hFG hd hf A D I hAc hD26 hAD
        hcov' hlink hind hself hdisjSR y hyS hyNotA hyOpt
    · -- Equality case: `S ⊆ Excl`, forcing `|S| = 21` and `|S ∩ N_G(b)| = 11`
      have hSsubExcl : S ⊆ Excl := fun y hy => by
        by_contra hnot
        exact hExistY ⟨y, hy, hnot⟩
      have hExclLe : Excl.card ≤ BadB.card + (L.biUnion BadL).card :=
        card_union_le BadB (L.biUnion BadL)
      have hSle : S.card ≤ Excl.card := card_le_card hSsubExcl
      have hS21eq : S.card = 21 := by omega
      have hBadB12 : BadB.card = 12 := by omega
      have hbS : b ∈ S := mem_filter.mpr ⟨mem_univ b, hbe⟩
      have hBadB_eq : BadB = insert b (S ∩ univ.filter (G.Adj b)) := by
        ext z
        simp only [BadB, mem_inter, mem_insert, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hzS, rfl | hbz⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzS, hbz⟩
        · rintro (rfl | ⟨hzS, hbz⟩)
          · exact ⟨hbS, Or.inl rfl⟩
          · exact ⟨hzS, Or.inr hbz⟩
      have hbNotInt : b ∉ S ∩ univ.filter (G.Adj b) := fun h =>
        G.irrefl (mem_filter.mp (mem_inter.mp h).2).2
      rw [hBadB_eq, card_insert_of_notMem hbNotInt] at hBadB12
      have hC11 : (S ∩ univ.filter (G.Adj b)).card = 11 := by omega
      exact step4_swap_21 G F hFG hd hf hS21eq b hC11
  · -- Square branch: `A ⊆ N_F(p)`
    obtain ⟨x0, hpx0⟩ := hpe
    have hp8 : 8 ≤ (univ.filter (F.Adj p)).card := hf p x0 hpx0
    have hdiffPos : 0 < ((univ.filter (F.Adj p)) \ A).card := by
      rw [card_sdiff_of_subset hAp, hAc]
      omega
    obtain ⟨y, hy⟩ := card_pos.mp hdiffPos
    obtain ⟨hyFp, hyNotA⟩ := mem_sdiff.mp hy
    have hpy : F.Adj p y := (mem_filter.mp hyFp).2
    have hyS : ∃ x, F.Adj y x := ⟨p, hpy.symm⟩
    have hyOpt : ∀ K : Finset (Fin 53), G.IsBigMaximalClique K → ¬ (K ⊆ insert y A) := by
      apply neighborhood_free G p (insert y A)
      intro z hz
      rcases mem_insert.mp hz with rfl | hzA
      · exact mem_filter.mpr ⟨mem_univ _, hFG hpy⟩
      · exact mem_filter.mpr ⟨mem_univ _, hFG (mem_filter.mp (hAp hzA)).2⟩
    exact extend_with_fifth ramsey23 h4.1 G F hG hFG hd hf A D I hAc hD26 hAD
      hcov' hlink hind hself hdisjSR y hyS hyNotA hyOpt

end Erdos151.Order53
