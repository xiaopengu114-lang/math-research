import Mathlib

/-!
# MathOverflow 156846 with the corrected constant

The coordinate formula is from `notes/mo-156846/result.md` in
`xiaopengu114-lang/math-research`. Natural-number arguments of the formula
are one-based. Matrix and vector indices use `Fin n` and are zero-based.
The existence argument uses the augmented row operator described in issue
#293285 of `lefttosolve2/open-math-agents`. A maximum argument shows that
its homogeneous row system has only constant solutions. The paired-row
identity and telescoping sums identify the existing solution with the formula.
-/

namespace MO156846
noncomputable section
open Finset
open scoped BigOperators

/-- The sum at `lo, lo + 1, …, lo + count - 1`. -/
def segment (f : ℕ → ℝ) (lo count : ℕ) : ℝ :=
  ∑ j ∈ range count, f (lo + j)

private theorem segment_add (f : ℕ → ℝ) (lo m k : ℕ) :
    segment f lo (m + k) = segment f lo m + segment f (lo + m) k := by
  simp only [segment, sum_range_add, Nat.add_assoc]

@[simp] private theorem segment_zero (f : ℕ → ℝ) (lo : ℕ) : segment f lo 0 = 0 := by
  simp [segment]

@[simp] private theorem segment_one (f : ℕ → ℝ) (lo : ℕ) : segment f lo 1 = f lo := by
  simp [segment]

private theorem segment_succ (f : ℕ → ℝ) (lo m : ℕ) :
    segment f lo (m + 1) = segment f lo m + f (lo + m) := by
  rw [segment_add, segment_one]

private theorem segment_congr {f g : ℕ → ℝ} {lo m : ℕ}
    (h : ∀ i, lo ≤ i → i < lo + m → f i = g i) :
    segment f lo m = segment g lo m := by
  unfold segment
  exact sum_congr rfl fun j hj => h (lo + j) (by omega) (by simpa using mem_range.mp hj)

private theorem segment_eq_zero {f : ℕ → ℝ} {lo m : ℕ}
    (h : ∀ i, lo ≤ i → i < lo + m → f i = 0) : segment f lo m = 0 := by
  calc
    segment f lo m = segment (fun _ => 0) lo m := segment_congr h
    _ = 0 := by simp [segment]

private theorem segment_sub (f g : ℕ → ℝ) (lo m : ℕ) :
    segment (fun i => f i - g i) lo m = segment f lo m - segment g lo m := by
  simp only [segment, sum_sub_distrib]

private theorem segment_mul_left (c : ℝ) (f : ℕ → ℝ) (lo m : ℕ) :
    segment (fun i => c * f i) lo m = c * segment f lo m := by
  simp only [segment, mul_sum]

private theorem segment_mul_right (f : ℕ → ℝ) (c : ℝ) (lo m : ℕ) :
    segment (fun i => f i * c) lo m = segment f lo m * c := by
  simp only [segment, sum_mul]

private theorem segment_const (c : ℝ) (lo m : ℕ) : segment (fun _ => c) lo m = m * c := by
  simp [segment, nsmul_eq_mul]

private theorem segment_fin (f : ℕ → ℝ) (n : ℕ) :
    (∑ i : Fin n, f ((i : ℕ) + 1)) = segment f 1 n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1)) n]
  simp only [segment, Nat.add_comm]

private theorem segment_swap (f : ℕ → ℕ → ℝ) (lo m hi k : ℕ) :
    segment (fun i => segment (f i) hi k) lo m =
      segment (fun j => segment (fun i => f i j) lo m) hi k := by
  exact sum_comm

private theorem segment_skew (f : ℕ → ℕ → ℝ) (lo m : ℕ)
    (h : ∀ i j, f j i = -f i j) :
    segment (fun i => segment (f i) lo m) lo m = 0 := by
  let s := segment (fun i => segment (f i) lo m) lo m
  have hs : s = -s := by
    calc
      s = segment (fun j => segment (fun i => f i j) lo m) lo m :=
        segment_swap f lo m lo m
      _ = segment (fun i => segment (fun j => -f i j) lo m) lo m :=
        segment_congr fun i _ _ => segment_congr fun j _ _ => h i j
      _ = -s := by simp only [s, segment, sum_neg_distrib]
  change s = 0
  linarith

private theorem segment_filter_ge (f : ℕ → ℝ) {lo m q : ℕ}
    (hlo : lo ≤ q) (hhi : q ≤ lo + m) :
    segment (fun i => if q ≤ i then f i else 0) lo m =
      segment f q (lo + m - q) := by
  have hm : m = (q - lo) + (lo + m - q) := by omega
  conv_lhs => rw [hm, segment_add]
  have hz : segment (fun i => if q ≤ i then f i else 0) lo (q - lo) = 0 := by
    apply segment_eq_zero
    intro i _ hi
    rw [if_neg (by omega)]
  rw [hz, zero_add, show lo + (q - lo) = q by omega]
  exact segment_congr fun i hi _ => if_pos hi

private theorem segment_filter_lt (f : ℕ → ℝ) {lo m q : ℕ}
    (hlo : lo ≤ q) (hhi : q ≤ lo + m) :
    segment (fun i => if i < q then f i else 0) lo m = segment f lo (q - lo) := by
  have hm : m = (q - lo) + (lo + m - q) := by omega
  conv_lhs => rw [hm, segment_add]
  have hz : segment (fun i => if i < q then f i else 0)
      (lo + (q - lo)) (lo + m - q) = 0 := by
    apply segment_eq_zero
    intro i hi _
    rw [if_neg (by omega)]
  rw [hz, add_zero]
  exact segment_congr fun i _ hi => if_pos (by omega)

/-- The harmonic number `H_m`, with `H_0 = 0`. -/
def harmonic (m : ℕ) : ℝ := segment (fun j => 1 / (j : ℝ)) 1 m

/-- The compatible constant, using `H_(n+1)`. -/
def constant (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1 - harmonic (n + 1)) / ((n : ℝ) * ((n : ℝ) + 1))

/-- The forcing at one-based index `i`. -/
def forcing (n i : ℕ) : ℝ := 1 / ((i : ℝ) + 1) - constant n

/-- The centered harmonic number `h_i` from the formula. -/
def centered (n i : ℕ) : ℝ :=
  harmonic i - (i : ℝ) / ((n : ℝ) + 1) * harmonic (n + 1)

/-- The increment `u_k` of the formula, used for `2 ≤ k ≤ n`. -/
def increment (n k : ℕ) : ℝ :=
  let q := n + 1 - k
  (forcing n q + (centered n k - centered n q) / ((k : ℝ) * (q : ℝ))) / ((k : ℝ) - 1)

private def incrementWeight (n k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) - 1) * increment n k

/-- The explicit solution at one-based index `1 ≤ i ≤ n`. -/
def coordinate (n i : ℕ) : ℝ :=
  forcing n i + segment (incrementWeight n) 2 (n - 1) / ((n : ℝ) * ((n : ℝ) + 1))
    - segment (increment n) (i + 1) (n - i)

/-- The closed form viewed as an `n`-dimensional vector. -/
def closedForm (n : ℕ) (i : Fin n) : ℝ := coordinate n ((i : ℕ) + 1)

/-- The transition matrix in the question. -/
def transition (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if n ≤ (i : ℕ) + (j : ℕ) + 1 then 1 / ((i : ℕ) + 1 : ℝ) else 0

/-- Every row of `(I - P)w = a`, together with `(1, …, n)w = 0`. -/
def Solves (n : ℕ) (w : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, w i - ∑ j : Fin n, transition n i j * w j =
    forcing n ((i : ℕ) + 1)) ∧
  (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * w i) = 0

private theorem harmonic_succ (m : ℕ) :
    harmonic (m + 1) = harmonic m + 1 / ((m : ℝ) + 1) := by
  unfold harmonic
  rw [segment_succ]
  push_cast
  rw [add_comm (1 : ℝ)]

private theorem triangular (m : ℕ) :
    segment (fun i => (i : ℝ)) 1 m = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [segment_succ, ih]
    push_cast
    ring

private theorem fraction_sum (m : ℕ) :
    segment (fun i => (i : ℝ) * (1 / ((i : ℝ) + 1))) 1 m =
      (m : ℝ) + 1 - harmonic (m + 1) := by
  induction m with
  | zero => norm_num [harmonic]
  | succ m ih =>
    rw [segment_succ, ih, harmonic_succ (m + 1)]
    push_cast
    have h : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h' : 1 + (m : ℝ) + 1 = (m : ℝ) + 1 + 1 := by ring
    rw [h']
    field_simp
    ring

private def weighted (w : ℕ → ℝ) (m : ℕ) : ℝ := segment (fun i => (i : ℝ) * w i) 1 m

private theorem prefix_forcing (n m : ℕ) :
    weighted (forcing n) m =
      (m : ℝ) + 1 - harmonic (m + 1) - constant n * ((m : ℝ) * ((m : ℝ) + 1) / 2) := by
  unfold weighted
  simp only [forcing, mul_sub, segment_sub, fraction_sum, segment_mul_right, triangular]
  ring

private theorem compatible {n : ℕ} (hn : 0 < n) : weighted (forcing n) n = 0 := by
  rw [prefix_forcing]
  unfold constant
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private def edge (n : ℕ) (w : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if n + 1 ≤ i + j then w i - w j else 0

private theorem edge_skew (n : ℕ) (w : ℕ → ℝ) (i j : ℕ) :
    edge n w j i = -edge n w i j := by
  unfold edge
  rw [Nat.add_comm j i]
  split_ifs <;> ring

private def row (n : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ := segment (edge n w i) 1 n

private def tail (n : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ := segment w (n + 1 - i) i

private theorem edge_eq_filter {n i : ℕ} (hi : i ≤ n) (w : ℕ → ℝ) (j : ℕ) :
    edge n w i j = if n + 1 - i ≤ j then w i - w j else 0 := by
  unfold edge
  split_ifs <;> first | rfl | omega

private theorem row_eq {n i : ℕ} (hi : 0 < i) (hin : i ≤ n) (w : ℕ → ℝ) :
    row n w i = (i : ℝ) * w i - tail n w i := by
  unfold row
  rw [show edge n w i = (fun j => if n + 1 - i ≤ j then w i - w j else 0) from
    funext (edge_eq_filter hin w)]
  rw [segment_filter_ge _ (by omega) (by omega), show 1 + n - (n + 1 - i) = i by omega]
  rw [segment_sub, segment_const]
  rfl

private def oneBased {n : ℕ} (w : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i - 1 < n then w ⟨i - 1, h⟩ else 0

@[simp] private theorem oneBased_index {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    oneBased w ((i : ℕ) + 1) = w i := by
  simp [oneBased, i.isLt]

private def finEdge {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if n ≤ (i : ℕ) + (j : ℕ) + 1 then w i - w j else 0

private theorem row_fin {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    row n (oneBased w) ((i : ℕ) + 1) = ∑ j : Fin n, finEdge w i j := by
  unfold row
  rw [← segment_fin]
  apply sum_congr rfl
  intro j _
  simp only [edge, finEdge, oneBased_index]
  split_ifs <;> first | rfl | omega

private theorem weighted_fin {n : ℕ} (w : Fin n → ℝ) :
    weighted (oneBased w) n = ∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * w i := by
  unfold weighted
  rw [← segment_fin]
  simp only [oneBased_index, Nat.cast_add, Nat.cast_one]

private theorem transition_sum {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, transition n i j * w j) =
      tail n (oneBased w) ((i : ℕ) + 1) / ((i : ℕ) + 1 : ℝ) := by
  let c : ℝ := 1 / ((i : ℕ) + 1 : ℝ)
  let q := n + 1 - ((i : ℕ) + 1)
  have hi := i.isLt
  calc
    _ = segment (fun j => if q ≤ j then c * oneBased w j else 0) 1 n := by
      rw [← segment_fin]
      apply sum_congr rfl
      intro j _
      simp only [transition, oneBased_index]
      have hq : q ≤ (j : ℕ) + 1 ↔ n ≤ (i : ℕ) + (j : ℕ) + 1 := by
        dsimp [q]
        constructor <;> omega
      simp only [hq]
      split_ifs <;> simp [c]
    _ = _ := by
      rw [segment_filter_ge _ (by dsimp [q]; omega) (by dsimp [q]; omega), segment_mul_left]
      rw [show 1 + n - q = (i : ℕ) + 1 by dsimp [q]; omega]
      unfold tail
      dsimp [q, c]
      ring

private theorem solves_iff {n : ℕ} (w : Fin n → ℝ) :
    Solves n w ↔
      (∀ i : Fin n, row n (oneBased w) ((i : ℕ) + 1) =
        ((i : ℕ) + 1 : ℝ) * forcing n ((i : ℕ) + 1)) ∧ weighted (oneBased w) n = 0 := by
  unfold Solves
  rw [weighted_fin]
  apply and_congr_left'
  apply forall_congr'
  intro i
  have hi := i.isLt
  rw [transition_sum, row_eq (by omega) (by omega), oneBased_index]
  push_cast
  have hc : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    field_simp [hc] at h
    linarith
  · intro h
    field_simp [hc]
    linarith

private theorem row_total {n : ℕ} (w : Fin n → ℝ) :
    (∑ i : Fin n, row n (oneBased w) ((i : ℕ) + 1)) = 0 := by
  rw [segment_fin]
  exact segment_skew (edge n (oneBased w)) 1 n (edge_skew n (oneBased w))

/-- The last coordinate shares an edge with every coordinate.
A homogeneous row system attains its maximum there and is constant. -/
private theorem kernel_constant {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ)
    (h : ∀ i : Fin n, ∑ j : Fin n, finEdge w i j = 0) :
    ∃ c : ℝ, ∀ i, w i = c := by
  let z : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨m, _, hm⟩ := exists_max_image univ w ⟨z, mem_univ z⟩
  have link (j : Fin n) : n ≤ (j : ℕ) + (z : ℕ) + 1 := by
    dsimp [z]
    omega
  have nonneg {i : Fin n} (hi : ∀ j, w j ≤ w i) :
      ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ finEdge w i j := by
    intro j _
    unfold finEdge
    split_ifs
    · exact sub_nonneg.mpr (hi j)
    · exact le_refl _
  have hmz := (sum_eq_zero_iff_of_nonneg (nonneg fun j => hm j (mem_univ j))).mp
    (h m) z (mem_univ z)
  rw [finEdge, if_pos (link m)] at hmz
  have hz : ∀ j, w j ≤ w z := fun j => by
    have := hm j (mem_univ j)
    linarith
  refine ⟨w z, fun j => ?_⟩
  have hj := (sum_eq_zero_iff_of_nonneg (nonneg hz)).mp (h z) j (mem_univ j)
  rw [finEdge, if_pos (by simpa [Nat.add_comm _ (z : ℕ)] using link j)] at hj
  linarith

private def rowMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  let proj (j : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
  LinearMap.pi fun i =>
    (∑ j : Fin n, if n ≤ (i : ℕ) + (j : ℕ) + 1 then proj i - proj j else 0) +
    ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) • proj j

private theorem rowMap_apply {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    rowMap n w i = row n (oneBased w) ((i : ℕ) + 1) + weighted (oneBased w) n := by
  rw [row_fin, weighted_fin]
  simp only [rowMap, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold finEdge
  split_ifs <;> simp

private theorem rowMap_total {n : ℕ} (w : Fin n → ℝ) :
    (∑ i : Fin n, rowMap n w i) = (n : ℝ) * weighted (oneBased w) n := by
  simp only [rowMap_apply, sum_add_distrib, row_total, zero_add,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem rowMap_injective {n : ℕ} (hn : 0 < n) : Function.Injective (rowMap n) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs := rowMap_total w
  rw [hw, show (∑ i : Fin n, (0 : Fin n → ℝ) i) = 0 by simp] at hs
  have hwgt : weighted (oneBased w) n = 0 :=
    (mul_eq_zero.mp hs.symm).resolve_left hn'
  have hr (i : Fin n) : ∑ j : Fin n, finEdge w i j = 0 := by
    have hh := congrFun hw i
    rw [rowMap_apply, hwgt, add_zero, row_fin] at hh
    exact hh
  obtain ⟨c, hc⟩ := kernel_constant hn w hr
  rw [weighted_fin] at hwgt
  have he : weighted (fun _ => c) n = 0 := by
    unfold weighted
    rw [← segment_fin]
    have heq : (fun _ : Fin n => c) = w := funext fun i => (hc i).symm
    rw [← heq] at hwgt
    simpa only [Nat.cast_add, Nat.cast_one] using hwgt
  rw [weighted, segment_mul_right, triangular] at he
  have hpos : (n : ℝ) * ((n : ℝ) + 1) / 2 ≠ 0 := by positivity
  have hzero := (mul_eq_zero.mp he).resolve_left hpos
  funext i
  exact (hc i).trans hzero

private theorem exists_solution {n : ℕ} (hn : 0 < n) : ∃ w, Solves n w := by
  have hs : Function.Surjective (rowMap n) :=
    LinearMap.injective_iff_surjective.mp (rowMap_injective hn)
  obtain ⟨w, hw⟩ := hs (fun i => ((i : ℕ) + 1 : ℝ) * forcing n ((i : ℕ) + 1))
  have hsum := rowMap_total w
  rw [hw] at hsum
  have hfin : (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * forcing n ((i : ℕ) + 1)) = 0 := by
    simpa only [weighted, ← segment_fin, Nat.cast_add, Nat.cast_one] using compatible hn
  rw [hfin] at hsum
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hwgt := (mul_eq_zero.mp hsum.symm).resolve_left hn'
  refine ⟨w, (solves_iff w).mpr ⟨fun i => ?_, hwgt⟩⟩
  have hi := congrFun hw i
  rwa [rowMap_apply, hwgt, add_zero] at hi

private def shifted (n : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℝ := w i - forcing n i

private theorem tail_shifted {n : ℕ} {w : ℕ → ℝ}
    (hr : ∀ i, 0 < i → i ≤ n → row n w i = (i : ℝ) * forcing n i)
    {i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    tail n w i = (i : ℝ) * shifted n w i := by
  have h := hr i hi hin
  rw [row_eq hi hin] at h
  unfold shifted
  linarith only [h]

private theorem middle_row {n i q j : ℕ} (w : ℕ → ℝ)
    (hpaired : i + q = n + 1) (hi : 0 < i) (hij : i ≤ j) (hjq : j < q) :
    row n w j = segment (edge n w j) i (q - i) + ((i : ℝ) * w j - segment w q i) := by
  have hlow : segment (edge n w j) 1 (i - 1) = 0 := by
    apply segment_eq_zero
    intro k _ hk
    simp [edge, if_neg (show ¬ n + 1 ≤ j + k by omega)]
  have hhigh : segment (edge n w j) q i = (i : ℝ) * w j - segment w q i := by
    calc
      _ = segment (fun k => w j - w k) q i := by
        apply segment_congr
        intro k hk _
        simp [edge, if_pos (show n + 1 ≤ j + k by omega)]
      _ = _ := by rw [segment_sub, segment_const]
  unfold row
  calc
    segment (edge n w j) 1 n =
        segment (edge n w j) 1 ((i - 1) + ((q - i) + i)) :=
      congrArg (segment (edge n w j) 1) (by omega)
    _ = _ := by
      rw [segment_add, hlow, zero_add, show 1 + (i - 1) = i by omega, segment_add,
        show i + (q - i) = q by omega, hhigh]

private theorem paired_prefix_ordered {n i q : ℕ} {w : ℕ → ℝ}
    (hr : ∀ j, 0 < j → j ≤ n → row n w j = (j : ℝ) * forcing n j)
    (hpaired : i + q = n + 1) (hi : 0 < i) (hiq : i ≤ q) :
    (i : ℝ) * (q : ℝ) * (shifted n w i - shifted n w q) =
      weighted (forcing n) (i - 1) - weighted (forcing n) (q - 1) := by
  have hprefix : segment (row n w) i (q - i) =
      weighted (forcing n) (q - 1) - weighted (forcing n) (i - 1) := by
    have hsplit : weighted (forcing n) (q - 1) =
        weighted (forcing n) (i - 1) +
          segment (fun j => (j : ℝ) * forcing n j) i (q - i) := by
      unfold weighted
      conv_lhs => rw [show q - 1 = (i - 1) + (q - i) by omega, segment_add,
        show 1 + (i - 1) = i by omega]
    have hcongr : segment (row n w) i (q - i) =
        segment (fun j => (j : ℝ) * forcing n j) i (q - i) :=
      segment_congr fun j hj hj' => hr j (by omega) (by omega)
    linarith only [hsplit, hcongr]
  have hwindow : segment (row n w) i (q - i) =
      (i : ℝ) * segment w i (q - i) - ((q - i : ℕ) : ℝ) * tail n w i := by
    have htail : tail n w i = segment w q i := by
      unfold tail
      rw [show n + 1 - i = q by omega]
    calc
      _ = segment (fun j => segment (edge n w j) i (q - i) +
          ((i : ℝ) * w j - segment w q i)) i (q - i) :=
        segment_congr fun j hj hj' => middle_row w hpaired hi hj (by omega)
      _ = _ := by
        have hcancel := segment_skew (edge n w) i (q - i) (edge_skew n w)
        have hadd (f g : ℕ → ℝ) :
            segment (fun j => f j + g j) i (q - i) =
              segment f i (q - i) + segment g i (q - i) := by
          simp only [segment, sum_add_distrib]
        rw [hadd, hcancel, zero_add, segment_sub, segment_mul_left, segment_const, htail]
  have hsplit : tail n w q = segment w i (q - i) + tail n w i := by
    unfold tail
    rw [show n + 1 - q = i by omega, show n + 1 - i = q by omega]
    conv_lhs => rw [show q = (q - i) + i by omega, segment_add,
      show i + (q - i) = q by omega]
  have hti := tail_shifted hr hi (by omega : i ≤ n)
  have htq := tail_shifted hr (by omega : 0 < q) (by omega : q ≤ n)
  have hm : segment w i (q - i) = (q : ℝ) * shifted n w q - (i : ℝ) * shifted n w i := by
    linarith only [hsplit, hti, htq]
  rw [hm, hti, Nat.cast_sub hiq] at hwindow
  calc
    _ = -((i : ℝ) * ((q : ℝ) * shifted n w q - (i : ℝ) * shifted n w i) -
        ((q : ℝ) - (i : ℝ)) * ((i : ℝ) * shifted n w i)) := by ring
    _ = _ := by rw [← hwindow, hprefix]; ring

private theorem prefix_difference {n i q : ℕ}
    (hi : 0 < i) (hq : 0 < q) (hpaired : i + q = n + 1) :
    weighted (forcing n) (i - 1) - weighted (forcing n) (q - 1) =
      centered n q - centered n i := by
  have hn : (n : ℝ) ≠ 0 := by
    have hn' : n ≠ 0 := by omega
    exact_mod_cast hn'
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have hc : 1 - (n : ℝ) * constant n / 2 = harmonic (n + 1) / ((n : ℝ) + 1) := by
    unfold constant
    field_simp
    ring
  have hreal : (i : ℝ) + (q : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hpaired
  have hprod : ((i : ℝ) - 1) * (i : ℝ) - ((q : ℝ) - 1) * (q : ℝ) =
      ((i : ℝ) - (q : ℝ)) * (n : ℝ) := by
    linear_combination ((i : ℝ) - (q : ℝ)) * hreal
  simp only [prefix_forcing, Nat.cast_sub (show 1 ≤ i by omega),
    Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one,
    show i - 1 + 1 = i by omega, show q - 1 + 1 = q by omega]
  calc
    _ = harmonic q - harmonic i + ((i : ℝ) - (q : ℝ)) *
        (1 - (n : ℝ) * constant n / 2) := by
      linear_combination -(constant n / 2) * hprod
    _ = _ := by rw [hc]; unfold centered; ring

private theorem paired_difference {n : ℕ} {w : ℕ → ℝ}
    (hr : ∀ j, 0 < j → j ≤ n → row n w j = (j : ℝ) * forcing n j)
    {i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    let q := n + 1 - i
    shifted n w i - shifted n w q =
      (centered n q - centered n i) / ((i : ℝ) * (q : ℝ)) := by
  let q := n + 1 - i
  change shifted n w i - shifted n w q = _
  have hq : 0 < q := by dsimp [q]; omega
  have hpaired : i + q = n + 1 := by dsimp [q]; omega
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  apply (eq_div_iff (mul_ne_zero hi'.ne' hq'.ne')).2
  rw [mul_comm _ ((i : ℝ) * (q : ℝ)), ← prefix_difference hi hq hpaired]
  by_cases hle : i ≤ q
  · exact paired_prefix_ordered hr hpaired hi hle
  · have hh := paired_prefix_ordered hr (by omega : q + i = n + 1) hq
      (by omega : q ≤ i)
    linear_combination -hh

private theorem adjacent_difference {n : ℕ} {w : ℕ → ℝ}
    (hr : ∀ j, 0 < j → j ≤ n → row n w j = (j : ℝ) * forcing n j)
    {i : ℕ} (hi : 0 < i) (hin : i + 1 ≤ n) :
    shifted n w (i + 1) - shifted n w i = increment n (i + 1) := by
  let k := i + 1
  let q := n + 1 - k
  have hk : 0 < k := by dsimp [k]; omega
  have hin' : k ≤ n := hin
  have htail : tail n w k = w q + tail n w i := by
    unfold tail
    change segment w q k = _
    rw [show k = 1 + i by dsimp [k]; omega]
    rw [segment_add, segment_one, show q + 1 = n + 1 - i by dsimp [q, k]; omega]
  rw [tail_shifted hr hk hin', tail_shifted hr hi (by omega)] at htail
  have hpair := paired_difference hr hk hin'
  change shifted n w k - shifted n w q =
    (centered n q - centered n k) / ((k : ℝ) * (q : ℝ)) at hpair
  change shifted n w k - shifted n w i = increment n k
  unfold increment
  change _ = (forcing n q + (centered n k - centered n q) / _) / _
  have hden : (k : ℝ) - 1 = (i : ℝ) := by
    simp [k, Nat.cast_add]
  have hi' : 0 < (i : ℝ) := by exact_mod_cast hi
  rw [hden]
  apply (eq_div_iff hi'.ne').2
  have hrev : (centered n k - centered n q) / ((k : ℝ) * (q : ℝ)) =
      -(shifted n w k - shifted n w q) := by rw [hpair, ← neg_div]; congr 1; ring
  rw [hrev]
  have hkcast : (k : ℝ) = (i : ℝ) + 1 := by simp [k]
  rw [hkcast] at htail
  unfold shifted at htail ⊢
  linarith only [htail]

private theorem telescoping {n : ℕ} {w : ℕ → ℝ}
    (hr : ∀ j, 0 < j → j ≤ n → row n w j = (j : ℝ) * forcing n j)
    {i d : ℕ} (hi : 0 < i) (hid : i + d ≤ n) :
    shifted n w (i + d) = shifted n w i + segment (increment n) (i + 1) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [segment_succ, show i + 1 + d = (i + d) + 1 by omega,
      show i + (d + 1) = (i + d) + 1 by omega]
    have hstep := adjacent_difference hr (by omega : 0 < i + d) hid
    have hstart := ih (by omega)
    linarith only [hstep, hstart]

private theorem weighted_tails (u : ℕ → ℝ) (n : ℕ) :
    weighted (fun i => segment u (i + 1) (n - i)) n =
      segment (fun k => (k : ℝ) * ((k : ℝ) - 1) * u k) 2 (n - 1) / 2 := by
  let f := fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * u k
  have hswap : weighted (fun i => segment u (i + 1) (n - i)) n =
      segment (fun k => segment (fun i => if i < k then (i : ℝ) * u k else 0) 1 n) 1 n := by
    unfold weighted
    rw [← segment_swap]
    apply segment_congr
    intro i _ hi
    change (i : ℝ) * segment u (i + 1) (n - i) =
      segment (fun k => if i + 1 ≤ k then (i : ℝ) * u k else 0) 1 n
    rw [segment_filter_ge (q := i + 1) (fun k => (i : ℝ) * u k) (by omega) (by omega),
      segment_mul_left, show 1 + n - (i + 1) = n - i by omega]
  have hdrop : segment f 1 n = segment f 2 (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [show m + 1 = 1 + m by omega, segment_add, segment_one]
      simp [f]
  calc
    _ = segment f 1 n / 2 := by
      rw [hswap, div_eq_mul_inv, ← segment_mul_right]
      apply segment_congr
      intro k hk hk'
      rw [segment_filter_lt _ hk (by omega), segment_mul_right, triangular,
        Nat.cast_sub hk, Nat.cast_one]
      dsimp [f]
      ring
    _ = _ := by rw [hdrop]

private theorem coordinate_of_rows {n : ℕ} {w : ℕ → ℝ} (hn : 0 < n)
    (hr : ∀ j, 0 < j → j ≤ n → row n w j = (j : ℝ) * forcing n j)
    (hw : weighted w n = 0) {i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    w i = coordinate n i := by
  have hrepr (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
      shifted n w j = shifted n w n - segment (increment n) (j + 1) (n - j) := by
    have h := telescoping hr hj (d := n - j) (by omega)
    rw [show j + (n - j) = n by omega] at h
    linarith only [h]
  have hwt : weighted (shifted n w) n = 0 := by
    change segment (fun j => (j : ℝ) * (w j - forcing n j)) 1 n = 0
    simp only [mul_sub, segment_sub]
    change weighted w n - weighted (forcing n) n = 0
    rw [hw, compatible hn, sub_zero]
  have hnorm : weighted (shifted n w) n =
      ((n : ℝ) * ((n : ℝ) + 1) / 2) * shifted n w n -
        segment (incrementWeight n) 2 (n - 1) / 2 := by
    calc
      _ = segment (fun j => (j : ℝ) *
          (shifted n w n - segment (increment n) (j + 1) (n - j))) 1 n := by
        unfold weighted
        exact segment_congr fun j hj hj' => by rw [hrepr j (by omega) (by omega)]
      _ = _ := by
        simp only [mul_sub, segment_sub, segment_mul_right, triangular]
        rw [← weighted, weighted_tails]
        rfl
  have hpos : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  have hend : shifted n w n =
      segment (incrementWeight n) 2 (n - 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
    apply (eq_div_iff hpos).2
    linear_combination 2 * (hwt - hnorm)
  have h := hrepr i hi hin
  rw [hend] at h
  unfold shifted at h
  unfold coordinate
  linarith only [h]

/-- Every normalized solution agrees with the harmonic-number closed form. -/
theorem solution_eq_closedForm {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} (hw : Solves n w) :
    w = closedForm n := by
  obtain ⟨hr, hwgt⟩ := (solves_iff w).mp hw
  have hrows (i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
      row n (oneBased w) i = (i : ℝ) * forcing n i := by
    let k : Fin n := ⟨i - 1, by omega⟩
    have hk : (k : ℕ) + 1 = i := by dsimp [k]; omega
    have he := hr k
    have hcast : ((k : ℕ) + 1 : ℝ) = (i : ℝ) := by exact_mod_cast hk
    rwa [hk, hcast] at he
  funext i
  have h := coordinate_of_rows hn hrows hwgt (i := (i : ℕ) + 1) (by omega) (by omega)
  simpa only [closedForm, oneBased_index] using h

/-- The displayed closed form satisfies every matrix row and the normalization. -/
theorem closedForm_solves {n : ℕ} (hn : 0 < n) : Solves n (closedForm n) := by
  obtain ⟨w, hw⟩ := exists_solution hn
  rwa [← solution_eq_closedForm hn hw]

/-- The corrected equation in matrix form, with the weighted normalization. -/
theorem closedForm_matrix {n : ℕ} (hn : 0 < n) :
    Matrix.mulVec ((1 : Matrix (Fin n) (Fin n) ℝ) - transition n) (closedForm n) =
        (fun i : Fin n => forcing n ((i : ℕ) + 1)) ∧
      (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) * closedForm n i) = 0 := by
  obtain ⟨hrows, hnorm⟩ := closedForm_solves hn
  refine ⟨?_, hnorm⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  funext i
  exact hrows i

/-- In every positive dimension there is exactly one normalized solution. -/
theorem existsUnique_solution {n : ℕ} (hn : 0 < n) : ∃! w, Solves n w :=
  ⟨closedForm n, closedForm_solves hn, fun _ hw => solution_eq_closedForm hn hw⟩

/-- The single coordinate in dimension one is zero. -/
theorem dimension_one (i : Fin 1) : closedForm 1 i = 0 := by
  have hi : (i : ℕ) = 0 := by omega
  norm_num [closedForm, hi, coordinate, forcing, constant, harmonic, segment_succ]

#print axioms solution_eq_closedForm
#print axioms closedForm_solves
#print axioms closedForm_matrix
#print axioms existsUnique_solution
#print axioms dimension_one

end
end MO156846
