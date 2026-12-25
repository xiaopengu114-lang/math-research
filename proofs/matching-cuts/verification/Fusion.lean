/-
A product rule for independent groups with both relative orientations.
The arrays below are indexed by arbitrary finite lists of cuts.
-/
import Tradeoff

namespace ThreePairs.Fusion
open Filter
noncomputable section
variable {K : Type} [CommSemiring K]
variable {I J X Y A B : Type}

structure Layout (X A : Type) where
  row : X → A
  col : X → A

/-- Both orientations of the second component relative to the first. -/
def join (a : I → Layout X A) (b : J → Layout Y B) :
    (I × J × Bool) → Layout (X × Y) (A × B)
  | (i,j,false) => ⟨fun z => ((a i).row z.1,(b j).row z.2),
                    fun z => ((a i).col z.1,(b j).col z.2)⟩
  | (i,j,true)  => ⟨fun z => ((a i).row z.1,(b j).col z.2),
                    fun z => ((a i).col z.1,(b j).row z.2)⟩

def totalWidth (m n : I → J → ℕ) : I × J × Bool → ℕ
  | (i,j,false) => m i j
  | (i,j,true) => n i j

def HasSum [Fintype I] (a : I → Layout X A) (m : I → ℕ) (f : X → K) : Prop :=
  ∃ P Q : (i : I) → Fin (m i) → A → K, ∀ x, f x =
    ∑ i, ∑ z, P i z ((a i).row x) * Q i z ((a i).col x)

private theorem fuseTerms {m n c e : ℕ} (h : Two K m n c e)
    (P Q : Fin m → A → K) (R T : Fin n → B → K) :
    ∃ (U V : Fin c → A × B → K) (W Z : Fin e → A × B → K),
    ∀ a b s t, (∑ i, P i a * Q i b) * (∑ j, R j s * T j t) =
      (∑ k, U k (a,s) * V k (b,t)) + (∑ k, W k (a,t) * Z k (b,s)) := by
  obtain ⟨u,v,w,z,he⟩ := h
  let H {l : ℕ} (p : Fin m → A → K) (r : Fin n → B → K)
      (g : Fin l → Fin m → Fin n → K) (k : Fin l) (x : A × B) :=
    ∑ i, ∑ j, p i x.1 * r j x.2 * g k i j
  refine ⟨H P R u,H Q T v,H P T w,H Q R z,?_⟩
  intro a b s t
  have expand {l : ℕ} (g h : Fin l → Fin m → Fin n → K)
      (r t' : Fin n → B → K) (s₀ t₀ : B) :
      (∑ k, H P r g k (a,s₀) * H Q t' h k (b,t₀)) =
      ∑ i, ∑ j, ∑ i', ∑ j', P i a * r j s₀ * (Q i' b * t' j' t₀) *
        (∑ k, g k i j * h k i' j') := by
    simp only [H, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j' _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [expand u v R T s t, expand w z T R t s]
  have swap : (∑ i, ∑ j, ∑ i', ∑ j',
      P i a * T j t * (Q i' b * R j' s) * (∑ k, w k i j * z k i' j')) =
      ∑ i, ∑ j, ∑ i', ∑ j', P i a * R j s * (Q i' b * T j' t) *
        (∑ k, w k i j' * z k i' j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i' _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro j' _
    ring
  rw [swap]
  simp only [← Finset.sum_add_distrib, ← mul_add, ← he]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [eqv, mul_ite]
  ring

theorem fuse [Fintype I] [Fintype J] {a : I → Layout X A} {b : J → Layout Y B}
    {m : I → ℕ} {n : J → ℕ} {c e : I → J → ℕ} {f : X → K} {g : Y → K}
    (hf : HasSum a m f) (hg : HasSum b n g) (h : ∀ i j, Two K (m i) (n j) (c i j) (e i j)) :
    HasSum (join a b) (totalWidth c e) (fun x => f x.1 * g x.2) := by
  obtain ⟨P,Q,hP⟩ := hf
  obtain ⟨R,T,hR⟩ := hg
  have hh := fun i j => fuseTerms (h i j) (P i) (Q i) (R j) (T j)
  choose U V W Z hUV using hh
  let l : (z : I × J × Bool) → Fin (totalWidth c e z) → A × B → K
    | (i,j,false) => U i j
    | (i,j,true) => W i j
  let r : (z : I × J × Bool) → Fin (totalWidth c e z) → A × B → K
    | (i,j,false) => V i j
    | (i,j,true) => Z i j
  refine ⟨l,r,?_⟩
  rintro ⟨x,y⟩
  simp only [hP,hR,Fintype.sum_prod_type,Fintype.sum_bool]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [add_comm]
  exact hUV i j _ _ _ _

/-- A nonpositive squared allowance is realized by omitting the summand. -/
def Fits (m : ℕ → ℕ) (b : ℝ) : Prop :=
  Rate m (Real.sqrt b) ∧ (b ≤ 0 → ∀ᶠ d in atTop, m d = 0)

theorem fitsZero (b : ℝ) : Fits (fun _ => 0) b :=
  ⟨emptyRate _,fun _ => Eventually.of_forall fun _ => rfl⟩

theorem fuseWidths (hU : Crossing K) {m n : ℕ → ℕ} {a b : ℝ}
    (hm : Fits m a) (hn : Fits n b) :
    ∃ c e : ℕ → ℕ, Fits c (a+b) ∧ Fits e (a+b) ∧
      ∀ᶠ d in atTop, Two K (m d) (n d) (c d) (e d) := by
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨_,_,fitsZero _,fitsZero _,?_⟩
    filter_upwards [hm.2 ha] with d hd
    rw [hd]
    exact emptyCross _ _
  rcases le_or_gt b 0 with hb | hb
  · refine ⟨_,_,fitsZero _,fitsZero _,?_⟩
    filter_upwards [hn.2 hb] with d hd
    rw [hd]
    refine ⟨0,0,0,0,?_⟩
    intro i j k
    exact Fin.elim0 k
  have hs : 0 < a + b := by linarith
  obtain ⟨c,e,hc,he,h⟩ := hU m n _ _ (Real.sqrt (a+b)) (Real.sqrt (a+b))
    (Real.sqrt_pos_of_pos ha) (Real.sqrt_pos_of_pos hb)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hm.1 hn.1
    (Or.inr (Or.inr (by rw [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,Real.sq_sqrt hs.le]; linarith)))
  exact ⟨c,e,⟨hc,fun hl => False.elim ((not_le.mpr hs) hl)⟩,
    ⟨he,fun hl => False.elim ((not_le.mpr hs) hl)⟩,h⟩

def Profile [Fintype I] {X A : ℕ → Type}
    (a : (d : ℕ) → I → Layout (X d) (A d))
    (f : (d : ℕ) → X d → K) (p : I → ℝ) : Prop :=
  ∃ m : I → ℕ → ℕ, (∀ i, Fits (m i) (p i)) ∧
    ∀ᶠ d in atTop, HasSum (a d) (fun i => m i d) (f d)

/-- For arbitrary finite lists of cuts the product is feasible at the sum of
the two squared profiles. Only the two-cut upper input is assumed. -/
theorem product [Fintype I] [Fintype J] {X A Y B : ℕ → Type}
    {a : (d : ℕ) → I → Layout (X d) (A d)}
    {b : (d : ℕ) → J → Layout (Y d) (B d)}
    {f : (d : ℕ) → X d → K} {g : (d : ℕ) → Y d → K}
    {p : I → ℝ} {q : J → ℝ} (hU : Crossing K)
    (hf : Profile a f p) (hg : Profile b g q) :
    Profile (X := fun d => X d × Y d) (A := fun d => A d × B d)
      (fun d => join (a d) (b d)) (fun d z => f d z.1 * g d z.2)
      (fun z => p z.1 + q z.2.1) := by
  obtain ⟨m,hm,hf⟩ := hf
  obtain ⟨n,hn,hg⟩ := hg
  have h := fun i j => fuseWidths hU (hm i) (hn j)
  choose c e hc he ht using h
  let l := fun (z : I × J × Bool) (d : ℕ) =>
    totalWidth (fun i j => c i j d) (fun i j => e i j d) z
  refine ⟨l,?_,?_⟩
  · rintro ⟨i,j,t⟩
    cases t
    · exact hc i j
    · exact he i j
  · have h₀ : ∀ᶠ d in atTop, ∀ i j, Two K (m i d) (n j d) (c i j d) (e i j d) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => ht i j
    filter_upwards [hf,hg,h₀] with d hf' hg' ht'
    exact fuse (c := fun i j => c i j d) (e := fun i j => e i j d) hf' hg' ht'

/-- An attained max-min, stated by its upper and lower certificates.
F already includes the subtraction of the cut-dependent offset. -/
def Value {U I : Type} (F : U → I → ℝ) (x : ℝ) : Prop :=
  (∀ u, ∃ i, F u i ≤ x) ∧ (∃ u, ∀ i, x ≤ F u i)

section Geometry
variable {U V W : Type} {F : U → I → ℝ} {G : V → J → ℝ}
variable {x y : ℝ}

/-- The two signs of the cross term in a squared Euclidean norm. -/
def sums (F : U → I → ℝ) (G : V → J → ℝ)
    (left : W → U) (right : W → V) (cross : W → I → J → ℝ)
    (w : W) (z : I × J × Bool) : ℝ :=
  F (left w) z.1 + G (right w) z.2.1 +
    if z.2.2 then -(cross w z.1 z.2.1) else cross w z.1 z.2.1

/-- The only geometric hypothesis is simultaneous orthogonal realization.
In a Euclidean direct sum all cross terms are zero. -/
theorem valueSum (hx : Value F x) (hy : Value G y)
    (left : W → U) (right : W → V) (cross : W → I → J → ℝ)
    (orth : ∀ u v, ∃ w, left w = u ∧ right w = v ∧ ∀ i j, cross w i j = 0) :
    Value (sums F G left right cross) (x+y) := by
  constructor
  · intro w
    obtain ⟨i,hi⟩ := hx.1 (left w)
    obtain ⟨j,hj⟩ := hy.1 (right w)
    rcases le_total 0 (cross w i j) with hp | hn
    · refine ⟨(i,j,true),?_⟩
      simp [sums]
      linarith
    · refine ⟨(i,j,false),?_⟩
      simp [sums]
      linarith
  · obtain ⟨u,hu⟩ := hx.2
    obtain ⟨v,hv⟩ := hy.2
    obtain ⟨w,h₁,h₂,h₃⟩ := orth u v
    refine ⟨w,?_⟩
    rintro ⟨i,j,b⟩
    simpa [sums,h₁,h₂,h₃] using (add_le_add (hu i) (hv j))
end Geometry

theorem fitsMono {m : ℕ → ℕ} {a b : ℝ} (hm : Fits m a) (h : a ≤ b) : Fits m b :=
  ⟨rateMono hm.1 (Real.sqrt_le_sqrt h),fun h' => hm.2 (h.trans h')⟩

theorem profileMono [Fintype I] {X A : ℕ → Type}
    {a : (d : ℕ) → I → Layout (X d) (A d)}
    {f : (d : ℕ) → X d → K} {p q : I → ℝ} (h : Profile a f p)
    (hle : ∀ i, p i ≤ q i) : Profile a f q := by
  obtain ⟨m,hm,hf⟩ := h
  exact ⟨m,fun i => fitsMono (hm i) (hle i),hf⟩

/-- The product threshold from local endpoint constructions and a direction test.
Nonpositive squared budgets mean actual omission in Profile. -/
theorem productIff [Fintype I] [Fintype J] {X A Y B : ℕ → Type} {U V : Type}
    {a : (d : ℕ) → I → Layout (X d) (A d)}
    {b : (d : ℕ) → J → Layout (Y d) (B d)}
    {f : (d : ℕ) → X d → K} {g : (d : ℕ) → Y d → K}
    {p : I → ℝ} {q : J → ℝ} {F : U → I → ℝ} {G : V → J → ℝ}
    {x y t : ℝ} (hU : Crossing K)
    (hx : Value F x) (hy : Value G y)
    (hf : Profile a f (fun i => p i+x)) (hg : Profile b g (fun j => q j+y))
    (hL : (∃ u v, ∀ i j, t < F u i + G v j) →
      ¬ Profile (X := fun d => X d × Y d) (A := fun d => A d × B d)
        (fun d => join (a d) (b d)) (fun d z => f d z.1 * g d z.2)
        (fun z => p z.1 + q z.2.1 + t)) :
    Profile (X := fun d => X d × Y d) (A := fun d => A d × B d)
      (fun d => join (a d) (b d)) (fun d z => f d z.1 * g d z.2)
      (fun z => p z.1 + q z.2.1 + t) ↔ x+y ≤ t := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨u,hu⟩ := hx.2
    obtain ⟨v,hv⟩ := hy.2
    apply hL _ h
    exact ⟨u,v,fun i j => (lt_of_not_ge hn).trans_le (add_le_add (hu i) (hv j))⟩
  · intro h
    refine profileMono (product hU hf hg) ?_
    intro z
    linarith

end
end ThreePairs.Fusion
#print axioms ThreePairs.Fusion.fuse
#print axioms ThreePairs.Fusion.product
#print axioms ThreePairs.Fusion.valueSum
#print axioms ThreePairs.Fusion.productIff
