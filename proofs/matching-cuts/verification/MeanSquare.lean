/-
Mean-square sufficiency for every finite arity.
Each step adds a new matched pair, with a fresh choice of orientation on every old cut.
Nonpositive entries of a squared profile force the corresponding width to vanish.
-/
import Fusion

namespace ThreePairs.Fusion
open Filter
noncomputable section
variable {K : Type} [CommSemiring K]

private theorem fitsProd {m n : ℕ → ℕ} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hm : Fits m a) (hn : Fits n b) (hc : 2*(a+b) ≤ c) :
    Fits (fun d => m d*n d) c := by
  have hpos : 0 < c := by linarith
  refine ⟨rateMono (rateProduct hm.1 hn.1) ?_,fun h => False.elim ((not_le.mpr hpos) h)⟩
  apply (Real.le_sqrt (by positivity) hpos.le).mpr
  nlinarith [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,sq_nonneg (Real.sqrt a - Real.sqrt b)]

theorem asymmetric (hU : Crossing K) {m n : ℕ → ℕ} {a b c e : ℝ}
    (hm : Fits m a) (hn : Fits n b) (hb : 0 < b) (hce : 2*(a+b) ≤ c+e) :
    ∃ l r : ℕ → ℕ, Fits l c ∧ Fits r e ∧
      ∀ᶠ d in atTop, Two K (m d) (n d) (l d) (r d) := by
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨_,_,fitsZero _,fitsZero _,?_⟩
    filter_upwards [hm.2 ha] with d hd
    rw [hd]
    exact emptyCross _ _
  rcases le_or_gt e 0 with he | he
  · refine ⟨_,_,fitsProd ha hb hm hn (by linarith),fitsZero _,?_⟩
    exact Eventually.of_forall fun d => directCross K (m d) (n d)
  rcases le_or_gt c 0 with hc | hc
  · refine ⟨_,_,fitsZero _,fitsProd ha hb hm hn (by linarith),?_⟩
    exact Eventually.of_forall fun d => flipCross (directCross K (m d) (n d))
  obtain ⟨l,r,hl,hr,h⟩ := hU m n _ _ (Real.sqrt c) (Real.sqrt e)
    (Real.sqrt_pos_of_pos ha) (Real.sqrt_pos_of_pos hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hm.1 hn.1 (Or.inr (Or.inr
      (by rwa [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,Real.sq_sqrt hc.le,Real.sq_sqrt he.le])))
  exact ⟨l,r,⟨hl,fun hn => False.elim ((not_le.mpr hc) hn)⟩,
    ⟨hr,fun hn => False.elim ((not_le.mpr he) hn)⟩,h⟩

/-- Data of a target and all its designated row and column maps. -/
structure System (K : Type) where
  C : Type
  fin : Fintype C
  X : ℕ → Type
  A : ℕ → Type
  layout : (d : ℕ) → C → Layout (X d) (A d)
  target : (d : ℕ) → X d → K
  energy : ℝ

attribute [instance] System.fin

def Good (S : System K) : Prop :=
  ∀ p : S.C → ℝ, (Fintype.card S.C : ℝ) * S.energy ≤ ∑ i, p i →
    Profile S.layout S.target p

def wire (K : Type) [CommSemiring K] (N : ℕ → ℕ) (w : ℝ) : System K where
  C := Unit
  fin := inferInstance
  X := fun d => Fin (N d) × Fin (N d)
  A := fun d => Fin (N d)
  layout := fun _ _ => ⟨Prod.fst,Prod.snd⟩
  target := fun _ x => eqv K x.1 x.2
  energy := w^2

def append (S T : System K) : System K where
  C := S.C × T.C × Bool
  fin := inferInstance
  X := fun d => S.X d × T.X d
  A := fun d => S.A d × T.A d
  layout := fun d => join (S.layout d) (T.layout d)
  target := fun d x => S.target d x.1 * T.target d x.2
  energy := S.energy + T.energy

theorem wireGood (K : Type) [CommSemiring K] {N : ℕ → ℕ} {w : ℝ}
    (hw : 0 < w) (hn : Rate N w) : Good (wire K N w) := by
  intro p h
  change Unit → ℝ at p
  change (Fintype.card Unit : ℝ) * w^2 ≤ ∑ i : Unit, p i at h
  have h₀ : w^2 ≤ p () := by simpa using h
  have hp : 0 < p () := lt_of_lt_of_le (by positivity) h₀
  refine ⟨fun _ => N,?_,Eventually.of_forall ?_⟩
  · rintro ⟨⟩
    exact ⟨rateMono hn ((Real.le_sqrt hw.le hp.le).mpr h₀),
      fun hl => False.elim ((not_le.mpr hp) hl)⟩
  · intro d
    refine ⟨fun _ z x => eqv K x z,fun _ z x => eqv K x z,?_⟩
    rintro ⟨i,j⟩
    change eqv K i j = ∑ _ : Unit, ∑ z : Fin (N d), eqv K i z * eqv K j z
    rw [Fintype.sum_unique]
    simp [eqv, mul_ite]

/-- A single induction step. The second factor has just one cut. -/
theorem step (hU : Crossing K) {S T : System K} (hs : Good S) (ht : Good T)
    (hpos : 0 < T.energy) [Unique T.C] : Good (append S T) := by
  intro p h
  change S.C × T.C × Bool → ℝ at p
  let u : S.C → ℝ := fun i => (p (i,default,false) + p (i,default,true))/2 - T.energy
  have hsum : (Fintype.card S.C : ℝ) * S.energy ≤ ∑ i, u i := by
    change (Fintype.card (S.C × T.C × Bool) : ℝ) * (S.energy + T.energy) ≤ ∑ i, p i at h
    simp [Fintype.sum_prod_type,Finset.sum_add_distrib] at h
    simp [u,Finset.sum_sub_distrib,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
    linarith
  obtain ⟨m,hm,hf⟩ := hs u hsum
  obtain ⟨n,hn,hg⟩ := ht (fun _ => T.energy) (by simp)
  have hsplit : ∀ i j, ∃ c e : ℕ → ℕ, Fits c (p (i,j,false)) ∧ Fits e (p (i,j,true)) ∧
      ∀ᶠ d in atTop, Two K (m i d) (n j d) (c d) (e d) := by
    intro i j
    apply asymmetric hU (hm i) (hn j) hpos
    rw [Subsingleton.elim j (default : T.C)]
    dsimp [u]
    linarith
  choose c e hc he hevent using hsplit
  let l := fun (z : S.C × T.C × Bool) (d : ℕ) =>
    totalWidth (fun i j => c i j d) (fun i j => e i j d) z
  refine ⟨l,?_,?_⟩
  · rintro ⟨i,j,t⟩
    cases t
    · exact hc i j
    · exact he i j
  · have h₀ : ∀ᶠ d in atTop, ∀ i j, Two K (m i d) (n j d) (c i j d) (e i j d) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => hevent i j
    filter_upwards [hf,hg,h₀] with d hf' hg' ht'
    exact fuse (c := fun i j => c i j d) (e := fun i j => e i j d) hf' hg' ht'

/-- A list of additional matched pairs, following the initial pair. -/
structure PairData where
  N : ℕ → ℕ
  w : ℝ
  pos : 0 < w
  rate : Rate N w

def PairData.system (K : Type) [CommSemiring K] (d : PairData) := wire K d.N d.w

def grow (s : System K) (ds : List PairData) :=
  ds.foldl (fun t j => append t (j.system K)) s

theorem growGood (hU : Crossing K) (ds : List PairData) {s : System K} (hs : Good s) :
    Good (grow s ds) := by
  induction ds generalizing s with
  | nil => exact hs
  | cons d ds ih =>
    let _ : Unique (d.system K).C := inferInstanceAs (Unique Unit)
    exact ih (step hU hs (wireGood K d.pos d.rate) (by
      change 0 < d.w^2
      exact sq_pos_of_pos d.pos))

theorem meanSquare (hU : Crossing K) (d : PairData) (ds : List PairData) :
    Good (grow (d.system K) ds) :=
  growGood hU ds (wireGood K d.pos d.rate)

end
end ThreePairs.Fusion
#print axioms ThreePairs.Fusion.meanSquare
