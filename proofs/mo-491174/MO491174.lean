import AffineElliott.Model
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! ## CollisionFourier -/
section

open Filter Finset
open scoped Topology BigOperators
noncomputable section
namespace MO491174Review

/-- The exact normalized collision numerator in R1.H2. -/
def collisionCount {q : ℕ} (g : ℕ → ZMod q) (h N : ℕ) : ℕ :=
  ((range N).filter (fun t => g ((t + 1).ascFactorial h) = 0)).card

def correlation {q : ℕ} [NeZero q] (g : ℕ → ZMod q) (s : ZMod q) (h N : ℕ) : ℝ :=
  (∑ t ∈ range N, (ZMod.stdAddChar (s * g ((t + 1).ascFactorial h))).re) / (N : ℝ)

/-- Character orthogonality at each residue, including composite q. -/
theorem char_orthogonality {q : ℕ} [NeZero q] (x : ZMod q) :
    (∑ s : ZMod q, (ZMod.stdAddChar (s * x)).re) =
      if x = 0 then (q : ℝ) else 0 := by
  have h : (∑ s : ZMod q, ZMod.stdAddChar (s * x)) =
      if x = 0 then (q : ℂ) else 0 := by
    by_cases hx : x = 0
    · simp [hx, ZMod.card]
    · simp only [hx, if_false, mul_comm _ x]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q hx)
  simpa only [Complex.re_sum, Complex.natCast_re, Complex.zero_re,
    apply_ite] using congrArg Complex.re h

/-- Exact finite identity, with no asymptotic assumption. -/
theorem collision_fourier {q : ℕ} [NeZero q] (g : ℕ → ZMod q) (h N : ℕ) :
    (collisionCount g h N : ℝ) / N =
      (∑ s : ZMod q, correlation g s h N) / q := by
  classical
  unfold correlation collisionCount
  rw [← sum_div, sum_comm]
  simp_rw [char_orthogonality]
  have he (t : ℕ) : (if g ((t + 1).ascFactorial h) = 0 then (q : ℝ) else 0) =
      (if g ((t + 1).ascFactorial h) = 0 then (1 : ℝ) else 0) * q := by
    split <;> simp_all
  simp_rw [he]
  rw [← sum_mul, sum_boole]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  field_simp

/-- The trivial character always has correlation one once the interval is nonempty. -/
theorem correlation_zero {q : ℕ} [NeZero q] (g : ℕ → ZMod q) (h : ℕ) :
    Tendsto (fun N => correlation g 0 h N) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp [correlation, hN']

/-- Weighted character energy for a given family of correlation limits. -/
def energy (L : ℕ → ℝ) (H : ℕ) : ℝ :=
  ((H : ℝ) + 2 * ∑ j ∈ range H, ((H : ℝ) - (j + 1)) * L (j + 1)) / (H : ℝ)^2

/-- Limit of the normalized exact R1.H2 expression given fixed-shift correlation limits. -/
theorem collision_limit {q : ℕ} [NeZero q] (g : ℕ → ZMod q)
    (L : ZMod q → ℕ → ℝ)
    (hL : ∀ s h, 0 < h → Tendsto (fun N => correlation g s h N) atTop (𝓝 (L s h)))
    (H : ℕ) (hH : 0 < H) :
    Tendsto (fun N : ℕ => ((N : ℝ) * H + 2 * ∑ j ∈ range H,
        ((H : ℝ) - (j + 1)) * (collisionCount g (j + 1) N : ℝ)) /
        ((N : ℝ) * (H : ℝ)^2)) atTop
      (𝓝 ((∑ s : ZMod q, energy (L s) H) / q)) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hh : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  have hc (j : ℕ) : Tendsto (fun N => (collisionCount g (j + 1) N : ℝ) / N)
      atTop (𝓝 ((∑ s : ZMod q, L s (j + 1)) / q)) := by
    simp_rw [collision_fourier]
    exact (tendsto_finsetSum _ fun s _ => hL s (j + 1) (by omega)).div_const _
  have ht := (tendsto_const_nhds (x := (H : ℝ))).add
    ((tendsto_finsetSum (range H) fun j _ =>
      (hc j).const_mul ((H : ℝ) - (j + 1))).const_mul 2)
  have hfinal := ht.div_const ((H : ℝ)^2)
  have heq : ((H : ℝ) + 2 * ∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
      ((∑ s : ZMod q, L s (j + 1)) / q)) / (H : ℝ)^2 =
      (∑ s : ZMod q, energy (L s) H) / q := by
    have hs : (∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
        ((∑ s : ZMod q, L s (j + 1)) / q)) =
        (∑ s : ZMod q, ∑ j ∈ range H, ((H : ℝ) - (j + 1)) * L s (j + 1)) / q := by
      simp_rw [← mul_div_assoc, mul_sum, ← sum_div]
      rw [sum_comm]
    rw [hs]
    unfold energy
    simp only [← sum_div, sum_add_distrib, ← mul_sum,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  rw [← heq]
  apply hfinal.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  change ((H : ℝ) + 2 * ∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
      ((collisionCount g (j + 1) N : ℝ) / N)) / (H : ℝ)^2 = _
  have hs : (∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
      ((collisionCount g (j + 1) N : ℝ) / N)) =
      (∑ j ∈ range H, ((H : ℝ) - (j + 1)) * (collisionCount g (j + 1) N : ℝ)) / N := by
    simp_rw [← mul_div_assoc, ← sum_div]
  rw [hs]
  field_simp
/-- Sum of the triangular weights (written without division). -/
theorem diagonal_weights (H : ℕ) :
    (H : ℝ) + 2 * ∑ j ∈ range H, ((H : ℝ) - (j + 1)) = (H : ℝ)^2 := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hs : (∑ j ∈ range (H + 1), ((H : ℝ) + 1 - (j + 1))) =
        (∑ j ∈ range H, ((H : ℝ) - (j + 1))) + H := by
      rw [sum_range_succ]
      simp only [sub_self, add_zero]
      calc
        ∑ j ∈ range H, ((H : ℝ) + 1 - (j + 1)) =
            ∑ j ∈ range H, (((H : ℝ) - (j + 1)) + 1) := by
              apply sum_congr rfl
              intro j hj
              ring
        _ = _ := by simp [sum_add_distrib]
    rw [Nat.cast_succ, hs]
    nlinarith [ih]

/-- The exact conclusion required by R1.H2, valid for arbitrary g if its
character correlation limits exist and the nontrivial energies tend to zero. -/
theorem collision_bound_of_energy {q : ℕ} [NeZero q] (g : ℕ → ZMod q)
    (L : ZMod q → ℕ → ℝ)
    (hL : ∀ s h, 0 < h → Tendsto (fun N => correlation g s h N) atTop (𝓝 (L s h)))
    (hE : ∀ s : ZMod q, s ≠ 0 → Tendsto (energy (L s)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, 0 < H ∧ ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * H + 2 * (∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
        (collisionCount g (j + 1) N : ℝ)) ≤
      (N : ℝ) * H ^ 2 * (1 / (q : ℝ) + ε) := by
  have hzero (h : ℕ) (hh : 0 < h) : L 0 h = 1 :=
    tendsto_nhds_unique (hL 0 h hh) (correlation_zero g h)
  have h0 : Tendsto (energy (L 0)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with H hH
    have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
    unfold energy
    simp_rw [hzero _ (Nat.succ_pos _), mul_one]
    rw [diagonal_weights, div_self (pow_ne_zero _ hH')]
  have hforall (s : ZMod q) : Tendsto (energy (L s)) atTop (𝓝 (if s = 0 then 1 else 0)) := by
    by_cases hs : s = 0
    · simpa [hs] using h0
    · simpa [hs] using hE s hs
  have hall : Tendsto (fun H => (∑ s : ZMod q, energy (L s) H) / q) atTop (𝓝 (1 / (q : ℝ))) := by
    simpa using (tendsto_finsetSum univ fun s _ => hforall s).div_const (q : ℝ)
  have hsmall := hall.eventually (Iio_mem_nhds (lt_add_of_pos_right (1 / (q : ℝ)) hε))
  obtain ⟨H, hH, hlim⟩ := (eventually_ge_atTop (1 : ℕ)).and hsmall |>.exists
  have hH' : 0 < H := by omega
  refine ⟨H, hH', ?_⟩
  have hN := (collision_limit g L hL H hH').eventually (Iio_mem_nhds hlim)
  filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with N hn hNpos
  have hd : 0 < (N : ℝ) * (H : ℝ)^2 := by positivity
  simpa only [mul_comm (1 / (q : ℝ) + ε)] using ((div_lt_iff₀ hd).mp hn).le

/-- The exact analytic obligations in the original argument expressed using
limits of real parts of finite-order character correlations. -/
def VanishingWindowLimits {q : ℕ} [NeZero q] (g : ℕ → ZMod q) : Prop :=
  ∃ L : ZMod q → ℕ → ℝ,
    (∀ s h, 0 < h → Tendsto (fun N => correlation g s h N) atTop (𝓝 (L s h))) ∧
    ∀ s : ZMod q, s ≠ 0 → Tendsto (energy (L s)) atTop (𝓝 0)

/-- Case A of the mathematical proof after its ordinary correlations are
available: zero correlations at every nonzero character give the analytic
window assertion. -/
theorem vanishingWindowLimits_of_zero_correlations {q : ℕ} [NeZero q]
    (g : ℕ → ZMod q)
    (hc : ∀ (s : ZMod q), s ≠ 0 → ∀ h : ℕ, 0 < h →
      Tendsto (fun N => correlation g s h N) atTop (𝓝 0)) : VanishingWindowLimits g := by
  refine ⟨fun s _ => if s = 0 then 1 else 0, ?_, ?_⟩
  · intro s h hh
    by_cases hs : s = 0
    · simpa [hs] using correlation_zero g h
    · simpa [hs] using hc s hs h hh
  · intro s hs
    have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with H hH
    have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
    simp [energy, hs]
    field_simp

/-- Elementary last step of Case B. Here D is the limsup of the window
energies, with its usual eventual upper-bound property. The contraction
inequality forces D = 0 and hence the full window limit. -/
theorem vanishing_of_limsup_contraction (B : ℕ → ℝ) (D ρ : ℝ)
    (hB : ∀ H, 0 ≤ B H) (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hupper : ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop, B H ≤ D + δ)
    (hcontract : ∀ H : ℕ, 0 < H → D ≤ ((1 + ρ) / 2) * B H) :
    D = 0 ∧ Tendsto B atTop (𝓝 0) := by
  have hz : D = 0 := by
    by_contra hn
    have hd : 0 < D := lt_of_le_of_ne hD (Ne.symm hn)
    let δ := (1 - ρ) * D / 4
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨H, hH, hBH⟩ := (eventually_ge_atTop (1 : ℕ)).and (hupper δ hδ) |>.exists
    have hstep := (hcontract H (by omega)).trans
      (mul_le_mul_of_nonneg_left hBH (by positivity : 0 ≤ (1 + ρ) / 2))
    have hdelta_le : ((1 + ρ) / 2) * δ ≤ δ := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hρ'.le) hδ.le]
    have hstrict : 0 < (1 - ρ) * D := mul_pos (sub_pos.mpr hρ') hd
    dsimp [δ] at hstep hdelta_le
    nlinarith only [hstep, hdelta_le, hstrict]
  refine ⟨hz, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := (hupper (ε / 2) (half_pos hε)).exists_forall_of_atTop
  refine ⟨M, fun n hn => ?_⟩
  have hb := hM n hn
  rw [hz, zero_add] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hB n)]
  linarith

/-- Conditional statement of the remaining analytic assertion; no axiom. -/
def WindowHypothesis : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ g : ℕ → ZMod q,
    (∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a + g b) →
    (∃ m : ℕ, 0 < m ∧ g m = 1) → VanishingWindowLimits g

/-- Exact R1.H2 conclusion, conditional only on WindowHypothesis. -/
theorem R1_H2_of_window_hypothesis (hyp : WindowHypothesis) :
    ∀ q : ℕ, 1 < q → ∀ g : ℕ → ZMod q,
      (∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a + g b) →
      (∃ m : ℕ, 0 < m ∧ g m = 1) →
      {p : ℕ | p.Prime ∧ g p ≠ 0}.Infinite →
      ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ N : ℕ in atTop,
        (N : ℝ) * H + 2 * (∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
          (((range N).filter (fun t => g ((t + 1).ascFactorial (j + 1)) = 0)).card : ℝ))
          ≤ (N : ℝ) * H ^ 2 * (1 / (q : ℝ) + ε) := by
  intro q hq g hg hgen _ ε hε
  let : NeZero q := ⟨by omega⟩
  obtain ⟨L, hL, hE⟩ := hyp q hq g hg hgen
  exact collision_bound_of_energy g L hL hE ε hε

/- The following discrete density reduction is adapted verbatim from OMA's
   public reduction mo-491174.R1.lean (credited to @walterreade), together with
   the exact official Balanced definition. It is rechecked locally and has
   no dependency on the original placeholder main declaration. -/
def Balanced (F : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 1 < n → ∀ r : ZMod n,
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun j => ((F j : ℤ) : ZMod n) = r)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / (n : ℝ)))

theorem additive_one {f : ℕ → ℤ}
    (ha : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) : f 1 = 0 := by
  have h := ha 1 1 (by decide) (by decide)
  simp only [one_mul] at h
  omega

theorem factorial_value {f : ℕ → ℤ}
    (ha : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) (j : ℕ) :
    ∑ i ∈ Icc 1 j, f i = f j.factorial := by
  induction j with
  | zero => simp [additive_one ha]
  | succ j ih =>
    have hset : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hset, sum_insert (by simp), ih, Nat.factorial_succ,
      ha _ _ (Nat.succ_pos _) (Nat.factorial_pos _)]

theorem shift_bound (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (a N : ℕ) :
    |(∑ k ∈ range N, v (a + k)) - ∑ k ∈ range N, v k| ≤ a := by
  have bounds (b : ℕ) :
      0 ≤ ∑ i ∈ range a, v (b + i) ∧ (∑ i ∈ range a, v (b + i)) ≤ a := by
    constructor
    · exact sum_nonneg fun i _ => (hv _).1
    · calc
        _ ≤ ∑ _i ∈ range a, (1 : ℝ) := sum_le_sum fun i _ => (hv _).2
        _ = _ := by simp
  have hzero := bounds 0
  simp only [Nat.zero_add] at hzero
  have hN := bounds N
  have h : (∑ i ∈ range N, v i) + ∑ i ∈ range a, v (N + i) =
      (∑ i ∈ range a, v i) + ∑ i ∈ range N, v (a + i) := by
    rw [← sum_range_add, ← sum_range_add, Nat.add_comm N a]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Comparing the global count with its H translates costs at most H². -/
theorem window_boundary (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (N H : ℕ) :
    |(∑ t ∈ range N, ∑ a ∈ range H, v (t + a)) - H * ∑ t ∈ range N, v t| ≤ (H : ℝ)^2 := by
  let D := fun a => (∑ t ∈ range N, v (a + t)) - ∑ t ∈ range N, v t
  have heq : (∑ t ∈ range N, ∑ a ∈ range H, v (t + a)) - H * ∑ t ∈ range N, v t =
      ∑ a ∈ range H, D a := by
    simp only [D, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [Finset.sum_comm]
    simp [Nat.add_comm]
  rw [heq]
  calc
    _ ≤ ∑ a ∈ range H, |D a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ range H, (H : ℝ) := by
      apply sum_le_sum
      intro a ha
      exact (shift_bound v hv a N).trans (by exact_mod_cast (mem_range.mp ha).le)
    _ = _ := by simp [pow_two]

/-- The excess collision count is the sum of the squared deviations of the
residue counts from H/q. It controls each individual deviation. -/
theorem window_variance {q : ℕ} [NeZero q] (v : ℕ → ZMod q) (r : ZMod q) (H : ℕ) :
    ((∑ a ∈ range H, if v a = r then (1 : ℝ) else 0) - (H : ℝ)/q)^2 ≤
      (∑ a ∈ range H, ∑ b ∈ range H, if v a = v b then (1 : ℝ) else 0) - (H : ℝ)^2/q := by
  classical
  let mark (s x : ZMod q) : ℝ := if x = s then 1 else 0
  let count (s : ZMod q) := ∑ a ∈ range H, mark s (v a)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hsum : ∑ s, count s = H := by
    unfold count
    rw [sum_comm]
    simp [mark]
  have hpairs : ∑ s, count s ^ 2 = ∑ a ∈ range H, ∑ b ∈ range H, mark (v b) (v a) := by
    have hdouble (s : ZMod q) : count s ^ 2 =
        ∑ a ∈ range H, ∑ b ∈ range H, mark s (v a) * mark s (v b) := by
      simp only [count, pow_two, sum_mul, mul_sum]
      exact sum_comm
    have hpair (x y : ZMod q) : ∑ s, mark s x * mark s y = mark y x := by simp [mark]
    simp_rw [hdouble]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    exact sum_congr rfl fun b _ => hpair _ _
  calc
    _ ≤ ∑ s, (count s - (H : ℝ)/q)^2 :=
      single_le_sum (fun s _ => sq_nonneg _) (mem_univ r)
    _ = _ := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hsum, hpairs]
      simp [ZMod.card, mark]
      field_simp
      ring

/-- A finite-alphabet form of the sliding-window second-moment criterion. -/
theorem density_of_short_collisions {q : ℕ} [NeZero q] (u : ℕ → ZMod q)
    (hColl : ∀ δ : ℝ, 0 < δ → ∃ H : ℕ, 0 < H ∧ ∀ᶠ N : ℕ in atTop,
      (∑ t ∈ range N, ∑ a ∈ range H, ∑ b ∈ range H,
        if u (t + a + 1) = u (t + b + 1) then (1 : ℝ) else 0) ≤
        (N : ℝ) * H ^ 2 * (1 / (q : ℝ) + δ)) (r : ZMod q) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun j => u j = r)).card : ℝ)/N)
      atTop (𝓝 (1 / (q : ℝ))) := by
  let v (j : ℕ) : ℝ := if u (j + 1) = r then 1 else 0
  have hv (j : ℕ) : 0 ≤ v j ∧ v j ≤ 1 := by dsimp [v]; split <;> norm_num
  have hcount (N : ℕ) : ∑ j ∈ range N, v j = (((Icc 1 N).filter (fun j => u j = r)).card : ℝ) := by
    have h := sum_Ico_add' (fun j => if u j = r then (1 : ℝ) else 0) 0 N 1
    rw [Nat.zero_add, Finset.Ico_add_one_right_eq_Icc] at h
    change (∑ j ∈ range N, if u (j + 1) = r then (1 : ℝ) else 0) = _
    rw [range_eq_Ico, h]
    exact Finset.sum_boole _ _
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let d := ε / 2
  have hd : 0 < d := half_pos hε
  obtain ⟨H, hH, hCollH⟩ := hColl (d^2) (sq_pos_of_pos hd)
  obtain ⟨M, hM⟩ := hCollH.exists_forall_of_atTop
  obtain ⟨K, hK⟩ := exists_nat_gt ((H : ℝ)/d)
  refine ⟨max (max M K) 1, fun N hN => ?_⟩
  have hMN : M ≤ N := by omega
  have hKN : K ≤ N := by omega
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hsmall : (H : ℝ) < (N : ℝ) * d :=
    (div_lt_iff₀ hd).mp (hK.trans_le (by exact_mod_cast hKN))
  let B (t : ℕ) := ∑ a ∈ range H, v (t + a)
  let C (t : ℕ) := ∑ a ∈ range H, ∑ b ∈ range H,
    if u (t + a + 1) = u (t + b + 1) then (1 : ℝ) else 0
  let S := ∑ t ∈ range N, B t
  have hvar (t : ℕ) : (B t - (H : ℝ)/q)^2 ≤ C t - (H : ℝ)^2/q :=
    window_variance (fun a => u (t + a + 1)) r H
  have hsq : (S - (N : ℝ) * ((H : ℝ)/q))^2 ≤ ((N : ℝ) * H * d)^2 := by
    calc
      _ ≤ (N : ℝ) * ∑ t ∈ range N, (B t - (H : ℝ)/q)^2 := by
        simpa [S, sum_sub_distrib] using
          (sq_sum_le_card_mul_sum_sq (s := range N) (f := fun t => B t - (H : ℝ)/q))
      _ ≤ (N : ℝ) * ∑ t ∈ range N, (C t - (H : ℝ)^2/q) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hvar t) hN'.le
      _ = (N : ℝ) * ((∑ t ∈ range N, C t) - N * ((H : ℝ)^2/q)) := by simp [sum_sub_distrib]
      _ ≤ (N : ℝ) * ((N : ℝ) * H ^ 2 * (1 / (q : ℝ) + d^2) - N * ((H : ℝ)^2/q)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hM _ hMN) _) hN'.le
      _ = _ := by ring
  have hcenter := abs_le_of_sq_le_sq hsq (by positivity)
  let A := ∑ j ∈ range N, v j
  have hboundary : |(H : ℝ) * A - S| ≤ (H : ℝ)^2 := by
    rw [abs_sub_comm]
    exact window_boundary v hv N H
  have htotal : |(H : ℝ) * A - (N : ℝ) * ((H : ℝ)/q)| ≤
      (H : ℝ)^2 + (N : ℝ) * H * d := by
    calc
      _ = |((H : ℝ) * A - S) + (S - (N : ℝ) * ((H : ℝ)/q))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hboundary hcenter)
  have hfactor : (H : ℝ) * A - (N : ℝ) * ((H : ℝ)/q) =
      (N : ℝ) * H * (A/N - 1/(q : ℝ)) := by field_simp
  rw [hfactor, abs_mul, abs_of_pos (mul_pos hN' hH')] at htotal
  have hcut : (H : ℝ)^2 < (N : ℝ) * H * d := by
    nlinarith only [mul_lt_mul_of_pos_left hsmall hH']
  rw [Real.dist_eq, ← hcount]
  apply (mul_lt_mul_iff_right₀ (mul_pos hN' hH')).mp
  calc
    _ ≤ _ := htotal
    _ < (N : ℝ) * H * d + (N : ℝ) * H * d := by linarith only [hcut]
    _ = _ := by dsimp [d]; ring

/-- There are H diagonal pairs, and each positive length h occurs in
2(H-h) ordered pairs. -/
theorem window_lengths (w : ℕ → ℝ) (H : ℕ) :
    (∑ a ∈ range H, ∑ b ∈ range H, w (max a b - min a b)) =
      H * w 0 + 2 * ∑ j ∈ range H, ((H : ℝ) - (j + 1)) * w (j + 1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hedge : (∑ i ∈ range H, w (H - i)) = ∑ i ∈ range H, w (i + 1) := by
      rw [← sum_range_reflect (fun i => w (i + 1)) H]
      apply sum_congr rfl
      intro i hi
      congr 1
      have := mem_range.mp hi
      omega
    have hrow : (∑ i ∈ range H, w (max H i - min H i)) = ∑ i ∈ range H, w (i + 1) := by
      rw [← hedge]
      apply sum_congr rfl
      intro i hi
      have hi' := (mem_range.mp hi).le
      rw [max_eq_left hi', min_eq_right hi']
    have hcol : (∑ i ∈ range H, w (max i H - min i H)) = ∑ i ∈ range H, w (i + 1) := by
      simpa only [max_comm H, min_comm H] using hrow
    have hweights : (∑ j ∈ range H, ((H : ℝ) + 1 - (j + 1)) * w (j + 1)) =
        (∑ j ∈ range H, ((H : ℝ) - (j + 1)) * w (j + 1)) + ∑ j ∈ range H, w (j + 1) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    simp only [sum_range_succ, sum_add_distrib, max_self, min_self, Nat.sub_self,
      Nat.cast_succ, sub_self, zero_mul, add_zero]
    rw [ih, hrow, hcol, hweights]
    ring

/-- Moving all starting points of a given length to [1,N] changes their
weighted total by at most H³, independently of g and N. -/
theorem collision_comparison {q : ℕ} (g : ℕ → ZMod q) (hg : g 1 = 0) (N H : ℕ) :
    (∑ t ∈ range N, ∑ a ∈ range H, ∑ b ∈ range H,
      if g ((t + min a b + 2).ascFactorial (max a b - min a b)) = 0 then (1 : ℝ) else 0) ≤
      (N : ℝ) * H + 2 * (∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
        (((range N).filter (fun t => g ((t + 1).ascFactorial (j + 1)) = 0)).card : ℝ)) + H^3 := by
  let v (d t : ℕ) : ℝ := if g ((t + 1).ascFactorial d) = 0 then 1 else 0
  let w (d : ℕ) := ∑ t ∈ range N, v d t
  have hzero : w 0 = N := by simp [w, v, hg]
  have hcount (d : ℕ) : w d =
      (((range N).filter (fun t => g ((t + 1).ascFactorial d) = 0)).card : ℝ) :=
    sum_boole _ _
  have hv (d t : ℕ) : 0 ≤ v d t ∧ v d t ≤ 1 := by dsimp [v]; split <;> norm_num
  have hshift (a b : ℕ) (ha : a ∈ range H) :
      (∑ t ∈ range N, v (max a b - min a b) (min a b + 1 + t)) ≤
        w (max a b - min a b) + H := by
    have e := (abs_le.mp (shift_bound (v (max a b - min a b)) (hv _) (min a b + 1) N)).2
    have hm : min a b + 1 ≤ H := (Nat.succ_le_succ (min_le_left a b)).trans (mem_range.mp ha)
    change _ - w _ ≤ _ at e
    have hm' : ((min a b + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast hm
    linarith
  have hbase (t a b : ℕ) : t + min a b + 2 = (min a b + 1 + t) + 1 := by omega
  simp only [hbase]
  change (∑ t ∈ range N, ∑ a ∈ range H, ∑ b ∈ range H,
    v (max a b - min a b) (min a b + 1 + t)) ≤ _
  calc
    _ = ∑ a ∈ range H, ∑ b ∈ range H, ∑ t ∈ range N,
          v (max a b - min a b) (min a b + 1 + t) := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    _ ≤ ∑ a ∈ range H, ∑ b ∈ range H, (w (max a b - min a b) + H) :=
      sum_le_sum fun a ha => sum_le_sum fun b _ => hshift a b ha
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      rw [window_lengths w H, hzero]
      simp only [hcount]
      ring

theorem factorial_collision_iff {q : ℕ} (g : ℕ → ZMod q)
    (hg : ∀ i j : ℕ, 0 < i → 0 < j → g (i * j) = g i + g j) (t a b : ℕ) :
    g (t + a + 1).factorial = g (t + b + 1).factorial ↔
      g ((t + min a b + 2).ascFactorial (max a b - min a b)) = 0 := by
  have heq {x y : ℕ} (h : x ≤ y) : g (t + x + 1).factorial = g (t + y + 1).factorial ↔
      g ((t + x + 2).ascFactorial (y - x)) = 0 := by
    have he : t + x + 1 + (y - x) = t + y + 1 := by omega
    have hprod := Nat.factorial_mul_ascFactorial (t + x + 1) (y - x)
    rw [he] at hprod
    rw [← hprod, hg _ _ (Nat.factorial_pos _) (Nat.ascFactorial_pos _ _)]
    simp
  rcases le_total a b with hab | hba
  · simpa only [min_eq_left hab, max_eq_right hab] using heq hab
  · simpa only [min_eq_right hba, max_eq_left hba] using eq_comm.trans (heq hba)

/-- Formal main target, conditional on the analytic window assertion.
The proof does not distinguish finite and infinite prime support. -/
theorem main_of_window_hypothesis (hyp : WindowHypothesis) : ∀ f : ℕ → ℤ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ z : ℤ, ∃ m : ℕ, 0 < m ∧ f m = z) →
    Balanced (fun j => ∑ i ∈ Finset.Icc 1 j, f i) := by
  intro f ha hf q hq r
  simp_rw [factorial_value ha]
  let : NeZero q := ⟨by omega⟩
  let g := fun j => (f j : ZMod q)
  have hg (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : g (i * j) = g i + g j := by
    simp [g, ha i j hi hj]
  obtain ⟨m, hm, hm'⟩ := hf 1
  have hgen : ∃ m : ℕ, 0 < m ∧ g m = 1 := ⟨m, hm, by simp [g, hm']⟩
  have hg1 : g 1 = 0 := by simp [g, additive_one ha]
  obtain ⟨L, hL, hE⟩ := hyp q hq g hg hgen
  apply density_of_short_collisions (fun j => g j.factorial) _ r
  intro δ hδ
  obtain ⟨H, hH, hB⟩ := collision_bound_of_energy g L hL hE (δ / 2) (half_pos hδ)
  obtain ⟨K, hK⟩ := exists_nat_gt ((H : ℝ) / (δ / 2))
  refine ⟨H, hH, ?_⟩
  filter_upwards [hB, eventually_ge_atTop K] with N hB hKN
  have hsmall : (H : ℝ) ≤ (N : ℝ) * (δ / 2) :=
    (div_lt_iff₀ (half_pos hδ)).mp (hK.trans_le (by exact_mod_cast hKN)) |>.le
  simp only [factorial_collision_iff g hg]
  calc
    _ ≤ _ := collision_comparison g hg1 N H
    _ ≤ (N : ℝ) * H ^ 2 * (1 / (q : ℝ) + δ / 2) + H ^ 3 := add_le_add_left hB _
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg (H : ℝ))]

#print axioms char_orthogonality
#print axioms collision_fourier
#print axioms collision_limit
#print axioms collision_bound_of_energy
#print axioms vanishingWindowLimits_of_zero_correlations
#print axioms vanishing_of_limsup_contraction
#print axioms R1_H2_of_window_hypothesis
#print axioms main_of_window_hypothesis

end MO491174Review







end
end

/-! ## ElliottSpecialization437 -/
section

/- This version imports the actual fixed-commit Model, so the ordinary
interface uses the registered definitions, without duplicating them. Its
ordinary theorem remains an explicit premise until the proof module is
locally rebuilt. -/
open Finset Real Filter AffineElliott
open scoped Classical Topology ComplexConjugate BigOperators
noncomputable section
namespace MO491174Elliott437

/-- The complete type of AffineElliott.Registration.ordinary. -/
def RegisteredOrdinary : Prop :=
  ∀ {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ},
    Forms a b → 0 < M → ∀ {j : Fin k} {g : ℕ → ℂ}, Strong g →
    ∀ (f : ℝ → Fin k → ℕ → ℂ) (w : ℝ → ℕ → ℂ),
      (∀ X, ∀ i, MultiplicativeDisk (f X i)) → (∀ X, Weight M (w X)) →
      (∀ X, f X j = g) →
      Tendsto (fun X : ℝ => partialSum (entry a b (f X) (w X)) ⌊X⌋₊ / (X:ℂ)) atTop (𝓝 0)

/-- Ordinary correlations of any positive fixed length of a completely
multiplicative disk-valued strongly nonpretentious sequence. -/
theorem ordinary_ascFactorial
    (ordinary : RegisteredOrdinary) (b : ℕ → ℂ)
    (hb : MultiplicativeDisk b)
    (hmul : ∀ m n : ℕ, 0 < m → 0 < n → b (m*n) = b m*b n)
    (hs : Strong b) (h : ℕ) (hh : 0 < h) :
    Tendsto (fun N : ℕ => (∑ t ∈ range N, b ((t+1).ascFactorial h)) / (N:ℂ)) atTop (𝓝 0) := by
  let a : Fin h → ℕ := fun _ => 1
  let shift : Fin h → ℤ := fun i => i.val
  have ha : Forms a shift := by
    refine ⟨hh, fun _ => by simp [a], ?_⟩
    intro i j hij
    simp [beta, a, shift] at hij
    exact Fin.ext (by exact_mod_cast hij)
  have hw : ∀ X : ℝ, Weight 1 (fun _ : ℕ => (1 : ℂ)) := by
    intro X
    exact ⟨fun _ => rfl, fun _ => by norm_num⟩
  have ht := ordinary (k := h) (M := 1) ha (by omega) (j := ⟨0, hh⟩) hs
    (fun _ _ => b) (fun _ _ => 1) (fun _ _ => hb) hw (fun _ => rfl)
  have hp (n : ℕ) (hn : 0 < n) (k : ℕ) :
      b (n.ascFactorial k) = ∏ j ∈ range k, b (n+j) := by
    induction k with
    | zero => simp [hb.1]
    | succ k ih =>
      rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨n', rfl⟩
      rw [Nat.ascFactorial_succ, hmul _ _ (by omega) (Nat.ascFactorial_pos _ _),
        ih, prod_range_succ, mul_comm]
  have he (n : ℕ) (hn : 0 < n) : entry a shift (fun _ => b) (fun _ => 1) n =
      b (n.ascFactorial h) := by
    simp only [entry, one_mul]
    rw [hp n hn h, ← Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl
    intro j hj
    have hl : lin (a j) (shift j) n = n + j.val := by
      change ((1 : ℤ) * (n : ℤ) + (j.val : ℤ)).toNat = n + j.val
      rw [one_mul, ← Nat.cast_add, Int.toNat_natCast]
    rw [positivePart, hl, if_neg (by omega)]
  have ht' := ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Function.comp_def, Nat.floor_natCast, Complex.ofReal_natCast] at ht'
  apply ht'.congr'
  filter_upwards with N
  unfold partialSum
  congr 1
  calc
    _ = ∑ n ∈ Icc 1 N, b (n.ascFactorial h) := by
      exact sum_congr rfl fun n hn => he n (by have := (mem_Icc.mp hn).1; omega)
    _ = _ := by
      have hsum := sum_Ico_add' (fun n => b (n.ascFactorial h)) 0 N 1
      rw [Nat.zero_add, Finset.Ico_add_one_right_eq_Icc] at hsum
      rw [range_eq_Ico, hsum]

/-- Characters of positive completely additive functions are completely
multiplicative and take values on the unit circle. -/
def char {q : ℕ} [NeZero q] (g : ℕ → ZMod q) (s : ZMod q) (n : ℕ) : ℂ :=
  ZMod.stdAddChar (s * g n)

theorem char_mul {q : ℕ} [NeZero q] (g : ℕ → ZMod q) (s : ZMod q)
    (hg : ∀ a b : ℕ, 0 < a → 0 < b → g (a*b) = g a + g b)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : char g s (a*b) = char g s a * char g s b := by
  simp [char, hg a b ha hb, mul_add, AddChar.map_add_eq_mul]

theorem char_disk {q : ℕ} [NeZero q] (g : ℕ → ZMod q) (s : ZMod q)
    (hg : ∀ a b : ℕ, 0 < a → 0 < b → g (a*b) = g a + g b) :
    MultiplicativeDisk (char g s) := by
  have h1 := hg 1 1 (by decide) (by decide)
  have hzero : g 1 = 0 := by simpa using h1.symm
  refine ⟨by simp [char, hzero], fun n _ => ?_, fun a b ha hb _ => char_mul g s hg a b ha hb⟩
  rw [char, AddChar.norm_apply]

theorem char_nontrivial {q : ℕ} [NeZero q] (g : ℕ → ZMod q) {s : ZMod q}
    (hs : s ≠ 0) (hgen : ∃ m : ℕ, 0 < m ∧ g m = 1) :
    ∃ m : ℕ, 0 < m ∧ char g s m ≠ 1 := by
  obtain ⟨m, hm, hgm⟩ := hgen
  refine ⟨m, hm, ?_⟩
  intro hc
  apply hs
  apply ZMod.injective_stdAddChar
  simpa [char, hgm] using hc

theorem char_finite_order {q : ℕ} [NeZero q] (g : ℕ → ZMod q) (s : ZMod q) (n : ℕ) :
    char g s n ^ q = 1 := by
  rw [char, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  simp

/-- The exact consecutive-product application of the registered theorem,
for the characters occurring in the original problem. -/
theorem strong_char_correlations (ordinary : RegisteredOrdinary) {q : ℕ} [NeZero q]
    (g : ℕ → ZMod q) (s : ZMod q)
    (hg : ∀ a b : ℕ, 0 < a → 0 < b → g (a*b) = g a + g b)
    (hs : Strong (char g s)) (h : ℕ) (hh : 0 < h) :
    Tendsto (fun N : ℕ => (∑ t ∈ range N, (char g s ((t+1).ascFactorial h)).re) / (N:ℝ))
      atTop (𝓝 0) := by
  have ht := ordinary_ascFactorial ordinary (char g s) (char_disk g s hg)
    (char_mul g s hg) hs h hh
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
  have hr' : Tendsto (fun N : ℕ =>
      (∑ t ∈ range N, (char g s ((t+1).ascFactorial h)).re) * (N : ℝ) /
      ((N : ℝ) * N)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Complex.div_re, Complex.normSq_natCast, Complex.re_sum] using hr
  apply hr'.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp

#print axioms ordinary_ascFactorial
#print axioms char_mul
#print axioms char_disk
#print axioms char_nontrivial
#print axioms char_finite_order
#print axioms strong_char_correlations
end MO491174Elliott437


end
end

/-! ## FiniteOrder -/
section

open Filter Finset AffineElliott
open scoped Topology ComplexConjugate
noncomputable section
namespace MO491174

/-- This is the u=0, D=2 specialization of AffineElliott.fixed_gap.
The constant function one is definitionally replaced using arch 0 n = 1. -/
def FixedGap : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ : ℝ), 0 < δ →
    ∀ C : ℝ, ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X^2 → δ ≤ |t| →
      C < distSq (fun _ => 1) (twist χ t) X

def BoundedStatic (b : ℕ → ℂ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∃ χ : DirichletCharacter ℂ q, ∃ C : ℝ,
    ∀ Y : ℝ, distSq b (twist χ 0) Y ≤ C

private theorem loss {z : ℂ} (hz : ‖z‖ = 1) : ‖z-1‖^2 = 2*(1-z.re) := by
  have e := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at e
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  linarith

private theorem power_loss {z : ℂ} (hz : ‖z‖ = 1 ∨ z = 0) {d : ℕ} (hd : 0 < d) :
    1 - (z^d).re ≤ (d:ℝ)^2 * (1-z.re) := by
  rcases hz with hu | rfl
  · have step (n : ℕ) : ‖z^n-1‖ ≤ (n:ℝ) * ‖z-1‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show z^(n+1)-1 = z*(z^n-1)+(z-1) by ring]
        apply (norm_add_le _ _).trans
        rw [norm_mul,hu,one_mul,Nat.cast_succ]
        linarith
    have e := pow_le_pow_left₀ (norm_nonneg _) (step d) 2
    rw [mul_pow, loss hu, loss (show ‖z^d‖ = 1 by rw [norm_pow,hu,one_pow])] at e
    linarith
  simp only [zero_pow hd.ne',Complex.zero_re,sub_zero,mul_one]
  exact one_le_pow₀ (by exact_mod_cast hd)

private theorem phase_norm {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n:ℂ)^((t:ℂ)*Complex.I)‖ = 1 := by
  simpa using Complex.norm_cpow_eq_rpow_re_of_pos
    (show (0:ℝ)<n by exact_mod_cast hn) ((t:ℂ)*Complex.I)

private theorem twist_power {q d p : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ)
    (hp : 0 < p) (hd : 0 < d) : twist (χ^d) (d*s) p = twist χ s p ^ d := by
  have e : (χ^d) p = χ p ^ d := by
    induction d,hd using Nat.le_induction with
    | base => simp
    | succ d _ ih => rw [pow_succ,MulChar.mul_apply,ih,pow_succ]
  rw [twist,twist,e,mul_pow]
  congr 1
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.cpow_def_of_ne_zero hn, Complex.cpow_def_of_ne_zero hn,
    ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem finite_order_bound {b : ℕ → ℂ} {d q : ℕ} [NeZero q] (hd : 0 < d)
    (hb : ∀ p : ℕ, p.Prime → b p ^ d = 1) (hu : ∀ p : ℕ, p.Prime → ‖b p‖ = 1)
    (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    distSq (fun _ => 1) (twist (χ^d) (d*t)) X ≤ (d:ℝ)^2 * distSq b (twist χ t) X := by
  rw [distSq,distSq,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h := (mem_filter.mp hp).2
  have hz : ‖b p * conj (twist χ t p)‖ = 1 ∨ b p * conj (twist χ t p) = 0 := by
    by_cases hunit : IsUnit (p : ZMod q)
    · left
      rw [norm_mul, hu p h, one_mul, RCLike.norm_conj, twist, norm_mul,
        phase_norm h.pos, mul_one]
      exact χ.unit_norm_eq_one hunit.unit
    · right
      simp [twist, χ.map_nonunit hunit]
  have hc := power_loss hz hd
  rw [mul_pow, hb p h, one_mul, ← map_pow, ← twist_power χ t h.pos hd] at hc
  rw [one_mul, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)

private theorem prefix_mono {b : ℕ → ℂ} (hu : ∀ p : ℕ, p.Prime → ‖b p‖ = 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {Y X : ℝ} (h : Y ≤ X) :
    distSq b (twist χ t) Y ≤ distSq b (twist χ t) X := by
  apply sum_le_sum_of_subset_of_nonneg
  · exact filter_subset_filter _ (range_mono (Nat.succ_le_succ (Nat.floor_mono h)))
  intro p hp _
  have hprime := (mem_filter.mp hp).2
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sub_nonneg.mpr
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,hu p hprime,one_mul,RCLike.norm_conj,twist,norm_mul,phase_norm hprime.pos,mul_one]
  exact χ.norm_le_one _

theorem strong_or_static (gap : FixedGap) {b : ℕ → ℂ} {d : ℕ} (hd : 0 < d)
    (hb : ∀ p : ℕ, p.Prime → b p ^ d = 1) (hu : ∀ p : ℕ, p.Prime → ‖b p‖ = 1) :
    Strong b ∨ BoundedStatic b := by
  by_cases hstatic : BoundedStatic b
  · exact Or.inr hstatic
  left
  intro q hq χ C
  letI : NeZero q := ⟨hq.ne'⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, C < distSq b (twist χ 0) Y := by
    by_contra! h
    exact hstatic ⟨q,hq,χ,C,h⟩
  have hcont : Continuous (fun t : ℝ => distSq b (twist χ t) Y) := by
    unfold distSq
    refine continuous_finsetSum _ fun p hp => ?_
    have hn : (p:ℂ) ≠ 0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
    simp only [twist, Complex.cpow_def_of_ne_zero hn]
    fun_prop
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (lt_mem_nhds hY))
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  filter_upwards [gap (χ^d) δ hδ ((d:ℝ)^2*C), eventually_ge_atTop Y,
    eventually_ge_atTop (d:ℝ)] with X hg hXY hXd t ht
  rcases lt_or_ge |t| δ with hsmall | hbig
  · exact lt_of_lt_of_le (hs (by simpa [Real.dist_eq] using hsmall)) (prefix_mono hu χ t hXY)
  have hlarge : C * (d:ℝ)^2 < (d:ℝ)^2 * distSq b (twist χ t) X := by
    rw [mul_comm C]
    apply lt_of_lt_of_le _ (finite_order_bound hd hb hu χ t X)
    apply hg
    · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),sq]
      exact mul_le_mul hXd ht (abs_nonneg _) (by linarith)
    · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact hbig.trans (le_mul_of_one_le_left (abs_nonneg _) hd')
  rw [mul_comm C] at hlarge
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (d:ℝ)^2)).mp hlarge

#print axioms finite_order_bound
#print axioms strong_or_static
end MO491174

end
end

/-! ## Sparse -/
section

open Filter Finset AffineElliott MO491174Elliott437
open scoped Topology ComplexConjugate Classical
noncomputable section
namespace MO491174

def exceptions {m : ℕ} (b : ℕ → ℂ) (χ : DirichletCharacter ℂ m) (p : ℕ) : ℝ :=
  if p.Prime ∧ b p ≠ χ p then 1 / (p : ℝ) else 0

def SparseCharacter (b : ℕ → ℂ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ χ : DirichletCharacter ℂ m, Summable (exceptions b χ)

private theorem loss_positive {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1)
    (hne : z ≠ w) : 0 < 1 - (z * conj w).re := by
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have h := Complex.sq_norm z
  have k := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [hz,Complex.normSq_apply] at h
  rw [Complex.sq_norm,Complex.normSq_apply] at k
  rw [Complex.sq_norm,Complex.normSq_apply] at hpos
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im] at *
  nlinarith

private theorem uniform_loss {q m : ℕ} [NeZero q] [NeZero m] (s : ZMod q)
    (χ : DirichletCharacter ℂ m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ZMod q, ∀ y : ZMod m,
      ZMod.stdAddChar (s*x) ≠ χ y → δ ≤ 1 - (ZMod.stdAddChar (s*x) * conj (χ y)).re := by
  let f (i : ZMod q × ZMod m) : ℝ :=
    if ZMod.stdAddChar (s*i.1) = χ i.2 then 1 else
      1 - (ZMod.stdAddChar (s*i.1) * conj (χ i.2)).re
  obtain ⟨i,_,hi⟩ := exists_min_image univ f univ_nonempty
  refine ⟨f i, ?_, fun x y h => ?_⟩
  · unfold f
    split
    · exact one_pos
    · exact loss_positive (AddChar.norm_apply _ _) (χ.norm_le_one _) (by assumption)
  · simpa only [f,ite_eq_right h] using hi (x,y) (mem_univ _)

theorem static_to_sparse {q : ℕ} [NeZero q] (g : ℕ → ZMod q) (s : ZMod q)
    (hs : BoundedStatic (char g s)) : SparseCharacter (char g s) := by
  obtain ⟨m,hm,χ,C,hC⟩ := hs
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨δ,hδ,hgap⟩ := uniform_loss s χ
  refine ⟨m,hm,χ,summable_of_sum_range_le (c := C / δ) ?_ ?_⟩
  · intro p
    unfold exceptions
    split <;> positivity
  intro N
  rw [le_div_iff₀ hδ, sum_mul]
  have hN : (range N).filter Nat.Prime ⊆ primes (N:ℝ) := by
    simp only [primes,Nat.floor_natCast]
    exact filter_subset_filter _ (range_mono (by omega))
  have hi : (∑ p ∈ range N, exceptions (char g s) χ p * δ) =
      ∑ p ∈ (range N).filter Nat.Prime, exceptions (char g s) χ p * δ := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [hp,exceptions]
  rw [hi]
  apply le_trans _ (hC N)
  unfold distSq
  have nonneg (p : ℕ) : 0 ≤ 1 - (char g s p * conj (twist χ 0 p)).re := by
    apply sub_nonneg.mpr
    apply (Complex.re_le_norm _).trans
    simp [char, twist, AddChar.norm_apply, χ.norm_le_one]
  refine le_trans (b := ∑ p ∈ (range N).filter Nat.Prime,
    (1 - (char g s p * conj (twist χ 0 p)).re) / (p:ℝ)) ?_ ?_
  · apply sum_le_sum
    intro p hp
    have h := (mem_filter.mp hp).2
    by_cases he : char g s p = χ p
    · rw [exceptions,ite_eq_right (by simp [he]),zero_mul]
      exact div_nonneg (nonneg p) (Nat.cast_nonneg _)
    rw [exceptions,ite_eq_left ⟨h,he⟩,div_mul_eq_mul_div,one_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa [char,twist] using hgap (g p) (p : ZMod m) he
  · exact sum_le_sum_of_subset_of_nonneg hN fun p _ _ => div_nonneg (nonneg p) (Nat.cast_nonneg _)

theorem strong_or_sparse (gap : FixedGap) {q : ℕ} [NeZero q] (g : ℕ → ZMod q)
    (s : ZMod q) : Strong (char g s) ∨ SparseCharacter (char g s) := by
  exact (strong_or_static gap (NeZero.pos q) (fun p _ => char_finite_order g s p)
    (fun p _ => AddChar.norm_apply _ _)).imp_right (static_to_sparse g s)

#print axioms static_to_sparse
#print axioms strong_or_sparse
end MO491174

end
end

/-! ## Window -/
section

open Finset Filter MO491174Review
open scoped Topology ComplexConjugate
noncomputable section
namespace MO491174

def av (f : ℕ → ℝ) (N : ℕ) := (∑ n ∈ range N, f n) / (N:ℝ)
def win (A : ℕ → ℂ) (H n : ℕ) := (∑ a ∈ range H, A (n+a)) / (H:ℂ)
def cost (A : ℕ → ℂ) (N : ℕ) := av (fun n => ‖A n‖^2) N
def dot (z w : ℂ) := (z * conj w).re

theorem shift_av {v : ℕ → ℝ} (hv : ∀ n, |v n| ≤ 1) (a : ℕ) :
    Tendsto (fun N => av (fun n => v (n+a)) N - av v N) atTop (𝓝 0) := by
  have bound (k : ℕ) : |∑ i ∈ range a, v (k+i)| ≤ (a:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s := range a) (fun i _ => hv (k+i)))
  have hx : Tendsto (fun N : ℕ => (2*(a:ℝ)) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero_norm (fun N => ?_) hx
  unfold av
  rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have e : (∑ n ∈ range N, v (n+a)) - ∑ n ∈ range N, v n =
      (∑ i ∈ range a, v (N+i)) - ∑ i ∈ range a, v (0+i) := by
    have he := sum_range_add v a N
    rw [Nat.add_comm a N, sum_range_add] at he
    simp only [Nat.zero_add, Nat.add_comm _ a]
    linarith
  rw [e]
  exact (abs_sub _ _).trans (by linarith [bound N,bound 0])

theorem shifted_limit {v : ℕ → ℝ} (hv : ∀ n, |v n| ≤ 1) {l : ℝ}
    (h : Tendsto (av v) atTop (𝓝 l)) (a : ℕ) :
    Tendsto (av (fun n => v (n+a))) atTop (𝓝 l) := by
  simpa using (shift_av hv a).add h

theorem win_le {A : ℕ → ℂ} (hA : ∀ n, ‖A n‖ ≤ 1) (H n : ℕ) :
    ‖win A H n‖ ≤ 1 := by
  by_cases h : H = 0
  · simp [win,h]
  rw [win,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ) < H),one_mul]
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := range H) (fun i _ => hA (n+i))

theorem dot_bound {A : ℕ → ℂ} (hA : ∀ n, ‖A n‖ = 1) (i j : ℕ) :
    |dot (A i) (A j)| ≤ 1 := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, RCLike.norm_conj,hA,hA,one_mul]

theorem dot_self (z : ℂ) : dot z z = ‖z‖^2 := by
  rw [dot,Complex.mul_conj',← Complex.ofReal_pow, Complex.ofReal_re]

theorem dot_symm (z w : ℂ) : dot z w = dot w z := by
  simp [dot, Complex.mul_re]
  ring

theorem cost_expansion (A : ℕ → ℂ) (H N : ℕ) :
    cost (win A H) N =
      (∑ a ∈ range H, ∑ b ∈ range H, av (fun n => dot (A (n+a)) (A (n+b))) N) / (H:ℝ)^2 := by
  have e (n : ℕ) : ‖win A H n‖^2 =
      (∑ a ∈ range H, ∑ b ∈ range H, dot (A (n+a)) (A (n+b))) / (H:ℝ)^2 := by
    rw [win,norm_div,Complex.norm_natCast,div_pow,←dot_self]
    simp only [dot,map_sum,sum_mul_sum,Complex.re_sum]
  unfold cost av
  simp_rw [e, ← sum_div]
  rw [div_right_comm]
  congr 2
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

/-- Stationary Gram matrix, including its diagonal. -/
theorem pair_limit {A : ℕ → ℂ} (hA : ∀ n, ‖A n‖ = 1) {L : ℕ → ℝ}
    (h0 : L 0 = 1)
    (hl : ∀ h : ℕ, 0 < h → Tendsto (av (fun n => dot (A (n+h)) (A n))) atTop (𝓝 (L h)))
    (a b : ℕ) :
    Tendsto (av (fun n => dot (A (n+a)) (A (n+b)))) atTop (𝓝 (L (max a b - min a b))) := by
  have hall (h : ℕ) : Tendsto (av (fun n => dot (A (n+h)) (A n))) atTop (𝓝 (L h)) := by
    rcases h.eq_zero_or_pos with rfl|hp
    · rw [h0]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      simp [av,dot_self,hA,div_self (by positivity : (N:ℝ) ≠ 0)]
    exact hl h hp
  have hu := shifted_limit (v := fun n => dot (A (n+(max a b-min a b))) (A n))
    (fun n => dot_bound hA _ _) (hall _) (min a b)
  convert hu using 2
  funext n
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h,show n+a+(b-a) = n+b by omega,dot_symm]
  · rw [min_eq_right h,max_eq_left h,show n+b+(a-b) = n+a by omega]

theorem energy_is_cost {A : ℕ → ℂ} (hA : ∀ n, ‖A n‖ = 1) {L : ℕ → ℝ}
    (h0 : L 0 = 1)
    (hl : ∀ h : ℕ, 0 < h → Tendsto (av (fun n => dot (A (n+h)) (A n))) atTop (𝓝 (L h)))
    (H : ℕ) : Tendsto (cost (win A H)) atTop (𝓝 (energy L H)) := by
  have h := (tendsto_finsetSum (range H) fun a _ =>
    tendsto_finsetSum (range H) fun b _ => pair_limit hA h0 hl a b).div_const ((H:ℝ)^2)
  rw [window_lengths, h0, mul_one] at h
  apply h.congr'
  exact Eventually.of_forall fun N => (cost_expansion A H N).symm

#print axioms energy_is_cost
end MO491174

end
end

/-! ## Smoothing -/
section

open Finset Filter MO491174Review
open scoped Topology ComplexConjugate
noncomputable section
namespace MO491174

def mid (A : ℕ → ℂ) (K n : ℕ) := (A n + A (n+K)) / 2

theorem mid_le {A : ℕ → ℂ} (hA : ∀ n, ‖A n‖ ≤ 1) (K n : ℕ) :
    ‖mid A K n‖ ≤ 1 := by
  rw [mid,norm_div,Complex.norm_ofNat]
  linarith [norm_add_le (A n) (A (n+K)),hA n,hA (n+K)]

private theorem smooth_shift {A : ℕ → ℂ} (hA : ∀ n, ‖A n‖ ≤ 1) (L n a : ℕ) :
    ‖win A L (n+a) - win A L n‖ ≤ 2*(a:ℝ)/L := by
  let v (i : ℕ) := A (n+i)
  have h (b : ℕ) : ‖∑ i ∈ range a, v (b+i)‖ ≤ (a:ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa [v] using sum_le_sum (s := range a) (fun i _ => hA (n+(b+i)))
  have he := sum_range_add v a L
  rw [Nat.add_comm a L, sum_range_add] at he
  have e : (∑ i ∈ range L, A (n+a+i)) - ∑ i ∈ range L, A (n+i) =
      (∑ i ∈ range a, v (L+i)) - ∑ i ∈ range a, v (0+i) := by
    simp only [Nat.add_assoc, Nat.zero_add]
    change (∑ i ∈ range L, v (a+i)) - ∑ i ∈ range L, v i = _
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [add_comm, ← he, add_comm]
  rw [win,win,← sub_div,norm_div,Complex.norm_natCast,e]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (norm_sub_le _ _).trans (by linarith [h L,h 0])

private theorem commute (A : ℕ → ℂ) (L H n : ℕ) :
    win (win A H) L n = win (win A L) H n := by
  simp only [win,← sum_div]
  rw [div_right_comm,sum_comm]
  simp only [Nat.add_right_comm n]

theorem smooth_bound {A : ℕ → ℂ} (hA : ∀ n, ‖A n‖ ≤ 1) {H : ℕ} (hH : 0 < H)
    (L n K : ℕ) :
    ‖win (mid (win A H) K) L n - win A L n‖ ≤ 2*((K:ℝ)+H)/L := by
  have hn : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have aux (k : ℕ) (hk : k ≤ K) :
      ‖win (win A H) L (n+k) - win A L n‖ ≤ 2*((K:ℝ)+H)/L := by
    rw [commute,win]
    have e : win A L n = (∑ _ ∈ range H, win A L n) / (H:ℂ) := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      field_simp
    conv_lhs => rhs; rw [e]
    rw [← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<H)).mpr
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ range H, 2*((K:ℝ)+H)/L := by
        refine sum_le_sum fun i hi => ?_
        rw [Nat.add_assoc]
        apply (smooth_shift hA L n (k+i)).trans
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have hki : ((k+i:ℕ):ℝ) ≤ (K:ℝ)+H := by
          exact_mod_cast (show k+i ≤ K+H by have := mem_range.mp hi; omega)
        linarith
      _ = _ := by simp [mul_comm]
  have e : win (mid (win A H) K) L n =
      (win (win A H) L (n+0) + win (win A H) L (n+K))/2 := by
    simp only [win,mid,Nat.add_zero,← sum_div,sum_add_distrib]
    simp_rw [show ∀ i, n+i+K = n+K+i from fun i => Nat.add_right_comm n i K]
    ring
  rw [e,show ∀ x y z : ℂ, (x+y)/2-z = ((x-z)+(y-z))/2 by intros; ring,
    norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (norm_add_le _ _).trans
  linarith [aux 0 (Nat.zero_le _), aux K le_rfl]

/-- Jensen for a fixed finite moving average. -/
theorem jensen (Y : ℕ → ℂ) {L : ℕ} (hL : 0 < L) (n : ℕ) :
    ‖win Y L n‖^2 ≤ (∑ i ∈ range L, ‖Y (n+i)‖^2) / (L:ℝ) := by
  have h : (0:ℝ)<L := by exact_mod_cast hL
  rw [win,norm_div,Complex.norm_natCast,div_pow,div_le_div_iff₀ (sq_pos_of_pos h) h]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (range L) (fun i => Y (n+i))) 2
  have h2 := sq_sum_le_card_mul_sum_sq (s := range L) (f := fun i => ‖Y (n+i)‖)
  rw [card_range] at h2
  exact (mul_le_mul_of_nonneg_right (h1.trans h2) h.le).trans_eq (by ring)

def smoothedCost (Y : ℕ → ℂ) (L N : ℕ) :=
  (∑ i ∈ range L, cost (fun n => Y (n+i)) N) / (L:ℝ)

theorem comparison {A : ℕ → ℂ} (hA : ∀ n, ‖A n‖ ≤ 1) {H L : ℕ} (hH : 0 < H)
    (hL : 0 < L) (K : ℕ) {N : ℕ} (hN : 0 < N) :
    cost (win A L) N ≤ smoothedCost (mid (win A H) K) L N + 4*((K:ℝ)+H)/L := by
  let Y := mid (win A H) K
  have hY : ∀ n, ‖Y n‖ ≤ 1 := mid_le (win_le hA H) K
  have hn (n : ℕ) : ‖win A L n‖^2 ≤ (∑ i ∈ range L, ‖Y (n+i)‖^2)/(L:ℝ) +
      4*((K:ℝ)+H)/L := by
    have e : ‖win A L n‖ - ‖win Y L n‖ ≤ 2*((K:ℝ)+H)/L := by
      apply (norm_sub_norm_le _ _).trans
      rw [norm_sub_rev]
      exact smooth_bound hA hH L n K
    have f := mul_nonneg (sub_nonneg.mpr e)
      (add_nonneg (norm_nonneg (win A L n)) (norm_nonneg (win Y L n)))
    have g := mul_le_mul_of_nonneg_left
      (add_le_add (win_le hA L n) (win_le hY L n)) (by positivity : 0 ≤ 2*((K:ℝ)+H)/L)
    have z : 2*((K:ℝ)+H)/L * (1+1) = 4*((K:ℝ)+H)/L := by ring
    nlinarith only [f,g,z,jensen Y hL n]
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (s := range N) (fun n _ => hn n))
    (Nat.cast_nonneg N))
  simp only [sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]
  rw [sum_comm,add_div,div_right_comm]
  unfold smoothedCost cost av
  simp only [← sum_div]
  dsimp [Y]
  have hne : (N:ℝ) ≠ 0 := by positivity
  apply le_of_eq
  field_simp

#print axioms comparison
end MO491174

end
end

/-! ## Contraction -/
section

open Finset Filter MO491174Review
open scoped Topology ComplexConjugate
noncomputable section
namespace MO491174

def mixed (W : ℕ → ℂ) (K : ℕ) := av (fun n => dot (W (n+K)) (W n))

private theorem cost_shift {W : ℕ → ℂ} (hw : ∀ n, ‖W n‖ ≤ 1) {b : ℝ}
    (hb : Tendsto (cost W) atTop (𝓝 b)) (i : ℕ) :
    Tendsto (cost (fun n => W (n+i))) atTop (𝓝 b) := by
  apply shifted_limit (v := fun n => ‖W n‖^2) _ hb
  intro n
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) (hw n)

private theorem smoothed_limit {Y : ℕ → ℂ} (hy : ∀ n, ‖Y n‖ ≤ 1) {b : ℝ}
    (hb : Tendsto (cost Y) atTop (𝓝 b)) {L : ℕ} (hL : 0 < L) :
    Tendsto (smoothedCost Y L) atTop (𝓝 b) := by
  have h := (tendsto_finsetSum (range L) fun i _ => cost_shift hy hb i).div_const (L:ℝ)
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity : (L:ℝ) ≠ 0)] at h
  exact h

private theorem mid_limit {W : ℕ → ℂ} (hw : ∀ n, ‖W n‖ ≤ 1) {b r : ℝ} {K : ℕ}
    (hb : Tendsto (cost W) atTop (𝓝 b)) (hr : Tendsto (mixed W K) atTop (𝓝 r)) :
    Tendsto (cost (mid W K)) atTop (𝓝 ((b+r)/2)) := by
  have e (z w : ℂ) : ‖(z+w)/2‖^2 = (‖z‖^2+‖w‖^2+2*dot w z)/4 := by
    rw [norm_div,Complex.norm_ofNat,div_pow]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      dot,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have h := ((hb.add (cost_shift hw hb K)).add (hr.const_mul 2)).div_const 4
  rw [show (b+b+2*r)/4 = (b+r)/2 by ring] at h
  apply h.congr'
  filter_upwards with N
  simp only [cost,mid,mixed,av,e,← sum_div,sum_add_distrib,← mul_sum]
  ring

/-- The local estimate needed from the arithmetic of the sparse branch.
K is fixed before taking the N-limit. -/
def CrossBound (A : ℕ → ℂ) (B : ℕ → ℝ) : Prop :=
  ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ H : ℕ, 0 < H → ∀ ε : ℝ, 0 < ε →
    ∃ K : ℕ, ∃ r : ℝ, Tendsto (mixed (win A H) K) atTop (𝓝 r) ∧ r ≤ ρ * B H + ε

theorem window_contraction {A : ℕ → ℂ} (ha : ∀ n, ‖A n‖ ≤ 1) {B : ℕ → ℝ}
    (hb : ∀ H, Tendsto (cost (win A H)) atTop (𝓝 (B H)))
    (hc : CrossBound A B) : Tendsto B atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,hρ',hc⟩ := hc
  let c := (1+ρ)/2
  have cp : 0 < c := by dsimp [c]; positivity
  have cl : c < 1 := by dsimp [c]; linarith
  have hnn (H : ℕ) : 0 ≤ B H := by
    apply ge_of_tendsto' (hb H)
    intro N
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have step (H : ℕ) (hH : 0 < H) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ L : ℕ in atTop, B L ≤ c * B H + ε := by
    obtain ⟨K,r,hr,hr'⟩ := hc H hH ε he
    have ht : Tendsto (fun L : ℕ => 4*((K:ℝ)+H)/L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_le_const (half_pos he),eventually_gt_atTop 0] with L hsmall hL
    have hm := mid_limit (win_le ha H) (hb H) hr
    have hs := smoothed_limit (mid_le (win_le ha H) K) hm hL
    have hcomp : B L ≤ (B H+r)/2 + 4*((K:ℝ)+H)/L := by
      apply le_of_tendsto_of_tendsto (hb L) (hs.add_const _)
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact comparison ha hH hL K hN
    dsimp [c]
    linarith
  let T := Set.range (fun H : ℕ => B (H+1))
  have lower : BddBelow T := ⟨0,by rintro _ ⟨i,rfl⟩; exact hnn _⟩
  have hmin (H : ℕ) (hH : 0 < H) : sInf T ≤ B H := by
    apply csInf_le lower
    exact ⟨H-1,by simp [Nat.sub_add_cancel hH]⟩
  have hsmall : sInf T ≤ 0 := by
    by_contra! hpos
    let δ := (1-c)*sInf T/3
    have hδ : 0 < δ := by unfold δ; exact div_pos (mul_pos (sub_pos.mpr cl) hpos) (by norm_num)
    obtain ⟨x,⟨i,rfl⟩,hi⟩ := exists_lt_of_csInf_lt
      (show T.Nonempty from ⟨B 1,0,rfl⟩) (lt_add_of_pos_right (sInf T) hδ)
    obtain ⟨L,hL,hle⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (step (i+1) (by omega) δ hδ)).exists
    have hmul := mul_lt_mul_of_pos_left hi cp
    have hδ' := mul_lt_of_lt_one_left hδ cl
    have he : 3*δ = (1-c)*sInf T := by unfold δ; ring
    nlinarith only [hmul,hmin L hL,hle,hδ',he,hδ]
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨x,⟨i,rfl⟩,hi⟩ := exists_lt_of_csInf_lt
    (show T.Nonempty from ⟨B 1,0,rfl⟩) (hsmall.trans_lt (half_pos he))
  obtain ⟨M,hM⟩ := (step (i+1) (by omega) (ε/2) (half_pos he)).exists_forall_of_atTop
  refine ⟨M,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hnn n)]
  linarith [hM n hn,mul_le_of_le_one_left (hnn (i+1)) cl.le]

#print axioms window_contraction
end MO491174

end
end

/-! ## OfficialTargets -/
section

/-!
# Sums of surjective completely additive functions are balanced mod every n

Source: https://mathoverflow.net/questions/491174
Credit: @max-otc

Claim: if f : ℕ+ → ℤ is completely additive and surjective, then F(j) = ∑_{i=1}^j f(i) is balanced,
i.e. for every n > 1 and every residue r mod n, the set of j ≥ 1 with F(j) ≡ r (mod n) has natural density 1/n.
Conventions: f is a function ℕ → ℤ whose values at 0 are ignored (additivity and surjectivity only
refer to positive arguments). Natural density of S is the limit of |S ∩ [1,N]| / N as N → ∞.
The question is stated in the direction 'yes, every such F is balanced'.
-/

namespace OMA.S_mo_491174

/-- `F` is balanced: for each `n > 1` and each residue `r` mod `n`, the set of `j ≥ 1` with
`F j ≡ r (mod n)` has natural density `1/n`. -/
def Balanced (F : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 1 < n → ∀ r : ZMod n,
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun j => ((F j : ℤ) : ZMod n) = r)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / (n : ℝ)))

def MainTarget : Prop := ∀ f : ℕ → ℤ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ z : ℤ, ∃ m : ℕ, 0 < m ∧ f m = z) →
    Balanced (fun j => ∑ i ∈ Finset.Icc 1 j, f i)
end OMA.S_mo_491174

namespace OMA.R_mo_491174_R1
open Filter Finset
open scoped Topology
def H2 : Prop :=
  ∀ q : ℕ, 1 < q → ∀ g : ℕ → ZMod q,
    (∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a + g b) →
    (∃ m : ℕ, 0 < m ∧ g m = 1) →
    {p : ℕ | p.Prime ∧ g p ≠ 0}.Infinite →
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * H + 2 * (∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
        (((range N).filter (fun t => g ((t + 1).ascFactorial (j + 1)) = 0)).card : ℝ))
        ≤ (N : ℝ) * H ^ 2 * (1 / (q : ℝ) + ε)


end OMA.R_mo_491174_R1

namespace MO491174
open MO491174Review
theorem checkMain (h : WindowHypothesis) : OMA.S_mo_491174.MainTarget :=
  main_of_window_hypothesis h
theorem checkH2 (h : WindowHypothesis) : OMA.R_mo_491174_R1.H2 :=
  R1_H2_of_window_hypothesis h
#print OMA.S_mo_491174.MainTarget
#print OMA.R_mo_491174_R1.H2
#print axioms checkMain
#print axioms checkH2
end MO491174
end

/-! ## Assembly -/
section

open Finset Filter AffineElliott MO491174Review MO491174Elliott437
open scoped Topology ComplexConjugate
noncomputable section
namespace MO491174

def factorialPhase (b : ℕ → ℂ) (n : ℕ) := b n.factorial

def CM (b : ℕ → ℂ) : Prop :=
  ∀ a c : ℕ, 0 < a → 0 < c → b (a*c) = b a * b c

theorem factorial_dot {b : ℕ → ℂ} (hm : CM b) (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    (h n : ℕ) : dot (factorialPhase b (n+h)) (factorialPhase b n) =
      (b ((n+1).ascFactorial h)).re := by
  have e : b n.factorial * conj (b n.factorial) = 1 := by
    simp [Complex.mul_conj',hu _ (Nat.factorial_pos _)]
  rw [dot,factorialPhase,factorialPhase,← Nat.factorial_mul_ascFactorial,
    hm _ _ (Nat.factorial_pos _) (Nat.ascFactorial_pos _ _),mul_comm (b n.factorial),
    mul_assoc,e,mul_one]

/-- The two remaining arithmetic estimates are required only for a
nonconstant phase agreeing with a character off a summable prime set. -/
def SparseInput : Prop :=
  ∀ b : ℕ → ℂ, CM b → (∀ n, 0 < n → ‖b n‖ = 1) →
    (∃ d : ℕ, 0 < d ∧ ∀ n, 0 < n → b n ^ d = 1) →
    (∃ m : ℕ, 0 < m ∧ b m ≠ 1) → SparseCharacter b →
    ∃ L : ℕ → ℝ, L 0 = 1 ∧
      (∀ h : ℕ, 0 < h → Tendsto (av (fun n => (b ((n+1).ascFactorial h)).re))
        atTop (𝓝 (L h))) ∧ CrossBound (factorialPhase b) (energy L)

theorem sparse_energy {b : ℕ → ℂ} (hm : CM b) (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    {L : ℕ → ℝ} (h0 : L 0 = 1)
    (hl : ∀ h : ℕ, 0 < h → Tendsto (av (fun n => (b ((n+1).ascFactorial h)).re))
        atTop (𝓝 (L h))) (hc : CrossBound (factorialPhase b) (energy L)) :
    Tendsto (energy L) atTop (𝓝 0) := by
  have hA (n : ℕ) : ‖factorialPhase b n‖ = 1 := hu _ (Nat.factorial_pos n)
  apply window_contraction (fun i => (hA i).le) _ hc
  apply energy_is_cost hA h0
  intro h hh
  simp_rw [factorial_dot hm hu]
  exact hl h hh

/-- This case split is local to s. Characters at the same modulus may
therefore require different branches. -/
theorem per_character (ordinary : RegisteredOrdinary) (gap : FixedGap)
    (sparse : SparseInput) {q : ℕ} [NeZero q] (g : ℕ → ZMod q)
    (hg : ∀ a b : ℕ, 0 < a → 0 < b → g (a*b) = g a + g b)
    (hgen : ∃ m : ℕ, 0 < m ∧ g m = 1) (s : ZMod q) :
    ∃ l : ℕ → ℝ, (∀ h : ℕ, 0 < h →
      Tendsto (fun N => correlation g s h N) atTop (𝓝 (l h))) ∧
      (s ≠ 0 → Tendsto (energy l) atTop (𝓝 0)) := by
  by_cases hs : s = 0
  · subst s
    exact ⟨fun _ => 1, fun h _ => correlation_zero g h, fun hn => (hn rfl).elim⟩
  rcases strong_or_sparse gap g s with ha|hb
  · refine ⟨fun _ => 0, fun h hh => strong_char_correlations ordinary g s hg ha h hh, ?_⟩
    intro _
    have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with H hH
    simp [energy]
    field_simp
  · have hu : ∀ n, 0 < n → ‖char g s n‖ = 1 := fun _ _ => AddChar.norm_apply _ _
    have hm : CM (char g s) := char_mul g s hg
    obtain ⟨l,h0,hl,hc⟩ := sparse _ hm hu
      ⟨q,NeZero.pos q,fun n _ => char_finite_order g s n⟩ (char_nontrivial g hs hgen) hb
    exact ⟨l,hl,fun _ => sparse_energy hm hu h0 hl hc⟩

theorem assemble (ordinary : RegisteredOrdinary) (gap : FixedGap) (sparse : SparseInput) :
    WindowHypothesis := by
  intro q _ _ g hg hgen
  choose L hL he using per_character ordinary gap sparse g hg hgen
  exact ⟨L,hL,he⟩

theorem mother_reduction (ordinary : RegisteredOrdinary) (gap : FixedGap) (sparse : SparseInput) :
    OMA.S_mo_491174.MainTarget := checkMain (assemble ordinary gap sparse)

theorem h2_reduction (ordinary : RegisteredOrdinary) (gap : FixedGap) (sparse : SparseInput) :
    OMA.R_mo_491174_R1.H2 := checkH2 (assemble ordinary gap sparse)

#check mother_reduction
#check h2_reduction
#print axioms factorial_dot
#print axioms sparse_energy
#print axioms per_character
#print axioms assemble
#print axioms mother_reduction
#print axioms h2_reduction
end MO491174

end
end

/-! ## Mixed -/
section

open Finset Filter AffineElliott MO491174Review MO491174Elliott437
open scoped Topology ComplexConjugate
noncomputable section
namespace MO491174

def mixedValue (L : ℕ → ℝ) (H K : ℕ) : ℝ :=
  (∑ a ∈ range H, ∑ b ∈ range H, L (max (K+a) b - min (K+a) b)) / (H:ℝ)^2

theorem mixed_expansion (A : ℕ → ℂ) (H K N : ℕ) :
    mixed (win A H) K N =
      (∑ a ∈ range H, ∑ b ∈ range H, av (fun n => dot (A (n+(K+a))) (A (n+b))) N) / (H:ℝ)^2 := by
  have d (z : ℂ) : (z / ((H:ℂ)*H)).re = z.re / (H:ℝ)^2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,sq,div_eq_mul_inv]
  have e (n : ℕ) : dot (win A H (n+K)) (win A H n) =
      (∑ a ∈ range H, ∑ b ∈ range H, dot (A (n+(K+a))) (A (n+b))) / (H:ℝ)^2 := by
    rw [dot, win, win, map_div₀, map_natCast, div_mul_div_comm, d]
    simp only [dot,map_sum,sum_mul_sum,Complex.re_sum,Nat.add_assoc]
  unfold mixed av
  simp_rw [e, ← sum_div]
  rw [div_right_comm]
  congr 2
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

theorem mixed_limit {A : ℕ → ℂ} (hA : ∀ n, ‖A n‖ = 1) {L : ℕ → ℝ}
    (h0 : L 0 = 1)
    (hl : ∀ h : ℕ, 0 < h → Tendsto (av (fun n => dot (A (n+h)) (A n))) atTop (𝓝 (L h)))
    (H K : ℕ) : Tendsto (mixed (win A H) K) atTop (𝓝 (mixedValue L H K)) := by
  have h := (tendsto_finsetSum (range H) fun a _ =>
    tendsto_finsetSum (range H) fun b _ => pair_limit hA h0 hl (K+a) b).div_const ((H:ℝ)^2)
  apply h.congr'
  exact Eventually.of_forall fun N => (mixed_expansion A H K N).symm

def LocalEstimate (L : ℕ → ℝ) : Prop :=
  ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ H : ℕ, 0 < H → ∀ᶠ k : ℕ in atTop,
      mixedValue L H (p^k) ≤ ρ * energy L H + (H:ℝ)*p^(a-1) / ↑(p^k : ℕ)

theorem cross_of_local {A : ℕ → ℂ} (hA : ∀ n, ‖A n‖ = 1) {L : ℕ → ℝ}
    (h0 : L 0 = 1)
    (hl : ∀ h : ℕ, 0 < h → Tendsto (av (fun n => dot (A (n+h)) (A n))) atTop (𝓝 (L h)))
    (hc : LocalEstimate L) : CrossBound A (energy L) := by
  obtain ⟨p,a,hp,_,ρ,hρ,hρ',hc⟩ := hc
  refine ⟨ρ,hρ,hρ',?_⟩
  intro H hH ε he
  have ht : Tendsto (fun k : ℕ => (H:ℝ)*p^(a-1) / ↑(p^k : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt))
  obtain ⟨k,hk,hc'⟩ := ((ht.eventually_le_const he).and (hc H hH)).exists
  exact ⟨p^k,_,mixed_limit hA h0 hl H (p^k),hc'.trans (add_le_add le_rfl hk)⟩

/-- Explicit source signature after supplying the GRH proof. -/
def GapAfterGRH : Prop :=
  ∀ {ρ : ℝ}, 0 < ρ → ∀ (D : ℕ) (B : ℝ),
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^D →
      ∀ (χ : DirichletCharacter ℂ q) (u s : ℝ), |u| ≤ X^D → |s| ≤ X^D →
        ρ ≤ |u-s| → B < distSq (fun n => Complex.exp (↑(u * Real.log (n:ℝ)) * Complex.I))
          (twist χ s) X

theorem gap_specialization (ext : GapAfterGRH) : FixedGap := by
  intro q _ χ δ hδ C
  filter_upwards [ext hδ 2 C, eventually_ge_atTop (q:ℝ), eventually_ge_atTop (1:ℝ)]
    with X hg hq hX t ht hδt
  have hq' := hq.trans (show X ≤ X^2 by nlinarith)
  simpa using hg q hq' χ 0 t (by simp [sq_nonneg]) ht (by simpa using hδt)

#print axioms mixed_expansion
#print axioms mixed_limit
#print axioms cross_of_local
#print axioms gap_specialization
end MO491174

end
end

/-! ## Periodic -/
section
open Filter Finset
open scoped Topology Classical
noncomputable section
namespace MO491174

def approx {m : ℕ} (b : ℕ → ℂ) (χ : DirichletCharacter ℂ m) (D n : ℕ) : ℂ :=
  b (n.gcd D) * χ (n / n.gcd D : ℕ)

theorem approx_period {m D : ℕ} (b : ℕ → ℂ) (χ : DirichletCharacter ℂ m) (hd : 0 < D) :
    Function.Periodic (approx b χ D) (D*m) := by
  intro n
  have hg := Nat.gcd_pos_of_pos_right n hd
  have he : D*m = n.gcd D * (D / n.gcd D * m) := by
    rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right n D)]
  unfold approx
  rw [Nat.gcd_add_mul_left_left,he,Nat.add_mul_div_left _ _ hg]
  simp

theorem approx_bound {m D : ℕ} {b : ℕ → ℂ} (χ : DirichletCharacter ℂ m) (hd : 0 < D)
    (hu : ∀ n, 0 < n → ‖b n‖ = 1) (n : ℕ) : ‖approx b χ D n‖ ≤ 1 := by
  rw [approx,norm_mul,hu _ (Nat.gcd_pos_of_pos_right _ hd),one_mul]
  exact χ.norm_le_one _

private theorem agree {m : ℕ} {b : ℕ → ℂ} (χ : DirichletCharacter ℂ m) (hm : CM b)
    (hu : ∀ n, 0 < n → ‖b n‖ = 1) (n : ℕ) (hn : 0 < n)
    (ha : ∀ p : ℕ, p.Prime → p ∣ n → b p = χ p) : b n = χ n := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one =>
    have e := hm 1 1 one_pos one_pos
    rw [one_mul] at e
    have hn : b 1 ≠ 0 := norm_pos_iff.mp (by rw [hu 1 one_pos]; norm_num)
    rw [Nat.cast_one,map_one]
    exact mul_left_cancel₀ hn (by rw [mul_one,← e])
  | prime p hp => exact ha p hp dvd_rfl
  | mul a c ia ic =>
    have h1 : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    have h2 : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    rw [hm a c h1 h2,ia h1 (fun p hp h => ha p hp (dvd_mul_of_dvd_left h _)),
      ic h2 (fun p hp h => ha p hp (dvd_mul_of_dvd_right h _)),Nat.cast_mul,map_mul]

def bad {m : ℕ} (b : ℕ → ℂ) (χ : DirichletCharacter ℂ m) (p : ℕ) : Prop :=
  p.Prime ∧ b p ≠ χ p

theorem approx_failure {m D : ℕ} {b : ℕ → ℂ} (χ : DirichletCharacter ℂ m) (hm : CM b)
    (hu : ∀ n, 0 < n → ‖b n‖ = 1) (n : ℕ) (hn : 0 < n)
    (he : b n ≠ approx b χ D n) :
    ∃ p : ℕ, bad b χ p ∧ p ∣ n ∧ ∀ R : ℕ, p^R ∣ D → p^R ∣ n := by
  have hg := Nat.gcd_pos_of_pos_left D hn
  have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_left n D)
  have hpos : 0 < n / n.gcd D := Nat.div_pos (Nat.gcd_le_left D hn) hg
  by_contra! h
  have hl : b (n / n.gcd D) = χ (n / n.gcd D : ℕ) := by
    apply agree χ hm hu _ hpos
    intro p hp hpn
    by_contra hne
    have hpd : p ∣ n := hmul ▸ dvd_mul_of_dvd_right hpn (n.gcd D)
    obtain ⟨R,hR,hbad⟩ := h p ⟨hp,hne⟩ hpd
    have hc := (Nat.Coprime.of_dvd_left hpn (Nat.coprime_div_gcd_div_gcd hg)).pow_left R
    apply hbad
    apply dvd_trans _ (Nat.gcd_dvd_left n D)
    apply hc.dvd_of_dvd_mul_right
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right n D)]
  apply he
  exact (congrArg b hmul.symm).trans (by rw [hm _ _ hg hpos,hl,approx])

#print axioms approx_period
#print axioms approx_bound
#print axioms approx_failure
end MO491174

end
end

/-! ## Mean -/
section
open Filter Finset
open scoped Topology
noncomputable section
namespace MO491174

theorem periodic_av {f : ℕ → ℝ} {T : ℕ} (ht : 0 < T)
    (hp : Function.Periodic f T) (hb : ∀ n, |f n| ≤ 1) :
    Tendsto (av f) atTop (𝓝 (av f T)) := by
  have he (n : ℕ) : (∑ i ∈ range T, f (n+i)) = ∑ i ∈ range T, f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := sum_range_succ' (fun i => f (n+i)) T
      rw [sum_range_succ,ih,hp] at e
      simp only [Nat.add_zero,← Nat.add_assoc] at e
      simp only [Nat.add_right_comm n 1]
      linarith
  have h := (tendsto_finsetSum (range T) fun i _ => shift_av hb i).div_const (T:ℝ)
  simp only [sum_const_zero,zero_div] at h
  have h' := (tendsto_const_nhds (x := av f T)).sub h
  rw [sub_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  unfold av
  rw [← sum_div,sum_comm]
  simp_rw [he,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

def MeanApprox (b : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (T : ℕ) (c : ℕ → ℂ), 0 < T ∧ Function.Periodic c T ∧
    (∀ n, ‖c n‖ ≤ 1) ∧ ∀ N : ℕ, (∑ n ∈ range N, ‖b (n+1)-c (n+1)‖) ≤ N * ε

def block (c : ℕ → ℂ) (h n : ℕ) := ∏ i ∈ range h, c (n+i+1)

theorem block_bound {b : ℕ → ℂ} (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1) (h n : ℕ) :
    ‖block b h n‖ ≤ 1 := by
  rw [block,norm_prod]
  simpa using prod_le_prod₀ (s := range h) (f := fun i => ‖b (n+i+1)‖) (g := fun _ => (1:ℝ))
    (fun _ _ => norm_nonneg _) (fun i _ => hb _ (by omega))

theorem block_error {b c : ℕ → ℂ} (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1)
    (hc : ∀ n, ‖c n‖ ≤ 1) (h n : ℕ) :
    ‖block b h n - block c h n‖ ≤ ∑ i ∈ range h, ‖b (n+i+1)-c (n+i+1)‖ := by
  induction h with
  | zero => simp [block]
  | succ h ih =>
    simp only [block,prod_range_succ,sum_range_succ]
    change ‖block b h n * b (n+h+1) - block c h n * c (n+h+1)‖ ≤ _
    rw [show block b h n * b (n+h+1) - block c h n * c (n+h+1) =
      (block b h n - block c h n) * b (n+h+1) + block c h n * (b (n+h+1)-c (n+h+1)) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (hb _ (by omega))).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (block_bound (fun i _ => hc i) h n))

theorem block_av_error {b c : ℕ → ℂ} (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1)
    (hc : ∀ n, ‖c n‖ ≤ 1) {δ : ℝ}
    (he : ∀ N : ℕ, (∑ n ∈ range N, ‖b (n+1)-c (n+1)‖) ≤ N * δ)
    {h N : ℕ} (hh : 0 < h) (hn : h ≤ N) :
    |av (fun n => (block b h n).re) N - av (fun n => (block c h n).re) N| ≤ 2*h*δ := by
  rw [av,av,←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    div_le_iff₀ (by exact_mod_cast hh.trans_le hn : (0:ℝ) < N),←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (s := range N) fun n _ =>
    (Complex.abs_re_le_norm (block b h n - block c h n)).trans (block_error hb hc h n))
  rw [sum_comm]
  have step (i : ℕ) (hi : i ∈ range h) :
      (∑ n ∈ range N, ‖b (n+i+1) - c (n+i+1)‖) ≤ (↑(2*N : ℕ):ℝ) * δ := by
    have hs := (sum_le_sum_of_subset_of_nonneg
      (f := fun n => ‖b (n+1)-c (n+1)‖)
      (range_mono (show i+N ≤ 2*N by have := mem_range.mp hi; omega))
      (fun _ _ _ => norm_nonneg _)).trans (he _)
    rw [sum_range_add] at hs
    simp only [Nat.add_comm i] at hs
    exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => norm_nonneg _)).trans hs
  apply (sum_le_sum step).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

#print axioms periodic_av
#print axioms block_av_error
end MO491174

end
end

/-! ## MeanLimit -/
section
open Filter Finset
open scoped Topology
noncomputable section
namespace MO491174

theorem block_limit {b : ℕ → ℂ} (hb : ∀ n, 0 < n → ‖b n‖ ≤ 1)
    (ha : MeanApprox b) {h : ℕ} (hh : 0 < h) :
    ∃ l : ℝ, Tendsto (av (fun n => (block b h n).re)) atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  let δ := ε / (8*h)
  have hd : 0 < δ := by unfold δ; positivity
  have ed : 2*(h:ℝ)*δ = ε/4 := by unfold δ; field_simp; ring
  obtain ⟨T,c,ht,hp,hc,hec⟩ := ha δ hd
  let f := fun n => (block c h n).re
  have pf : Function.Periodic f T := by
    intro n
    apply congrArg Complex.re
    apply prod_congr rfl
    intro i _
    rw [show n+T+i+1 = n+i+1+T by omega,hp]
  have bf (n : ℕ) : |f n| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (block_bound (fun i _ => hc i) h n)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (periodic_av ht pf bf).cauchySeq (ε/2) (half_pos he)
  refine ⟨max h N,?_⟩
  intro i hi j hj
  have a := block_av_error hb hc hec hh (show h ≤ i by omega)
  have d := block_av_error hb hc hec hh (show h ≤ j by omega)
  rw [ed,← Real.dist_eq] at a d
  have e := hN i (by omega) j (by omega)
  change dist (av (fun n => (block b h n).re) i) (av f i) ≤ ε/4 at a
  change dist (av (fun n => (block b h n).re) j) (av f j) ≤ ε/4 at d
  rw [dist_comm] at d
  apply lt_of_le_of_lt (dist_triangle _ (av f i) _)
  apply lt_of_le_of_lt (add_le_add a (dist_triangle _ (av f j) _))
  linarith

theorem asc_block {b : ℕ → ℂ} (hm : CM b) (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    (n h : ℕ) : b ((n+1).ascFactorial h) = block b h n := by
  induction h with
  | zero =>
    have he := hm 1 1 one_pos one_pos
    rw [one_mul] at he
    have hn : b 1 ≠ 0 := norm_pos_iff.mp (by rw [hu 1 one_pos]; norm_num)
    simp only [Nat.ascFactorial_zero, block,range_zero,prod_empty]
    exact mul_left_cancel₀ hn (by rw [mul_one,← he])
  | succ h ih =>
    rw [Nat.ascFactorial_succ, hm _ _ (by omega) (Nat.ascFactorial_pos _ _),ih]
    rw [block,block,prod_range_succ,mul_comm]
    congr 2 <;> omega

#print axioms block_limit
#print axioms asc_block
end MO491174

end
end

/-! ## Density -/
section
open Filter Finset
open scoped Topology Classical
noncomputable section
namespace MO491174

def den (R p : ℕ) := if p ≤ R then p^(R+1) else p

def mass {m : ℕ} (b : ℕ → ℂ) (χ : DirichletCharacter ℂ m) (R p : ℕ) : ℝ :=
  if bad b χ p then 1 / (den R p : ℝ) else 0

variable {m : ℕ} {b : ℕ → ℂ} (χ : DirichletCharacter ℂ m)

theorem mass_nonneg (R p : ℕ) : 0 ≤ mass b χ R p := by
  unfold mass
  split <;> positivity

theorem mass_le (R p : ℕ) : mass b χ R p ≤ exceptions b χ p := by
  by_cases h : bad b χ p
  · rw [mass,ite_eq_left h,exceptions]
    unfold bad at h
    rw [ite_eq_left h]
    have hd : p ≤ den R p := by
      unfold den
      split
      · rw [pow_succ]
        exact Nat.le_mul_of_pos_left _ (pow_pos h.1.pos _)
      · exact le_rfl
    exact one_div_le_one_div_of_le (by exact_mod_cast h.1.pos) (by exact_mod_cast hd)
  rw [mass,ite_eq_right h,exceptions]
  unfold bad at h
  rw [ite_eq_right h]

theorem total_mass_zero (hs : Summable (exceptions b χ)) :
    Tendsto (fun R => ∑' p, mass b χ R p) atTop (𝓝 0) := by
  have hp (p : ℕ) : Tendsto (fun R => mass b χ R p) atTop (𝓝 0) := by
    by_cases h : bad b χ p
    · have ht : Tendsto (fun R : ℕ => 1 / (↑(p^(R+1) : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
          ((tendsto_pow_atTop_atTop_of_one_lt h.1.one_lt).comp (tendsto_add_atTop_nat 1)))
      apply ht.congr'
      filter_upwards [eventually_ge_atTop p] with R hR
      simp [mass,h,den,hR]
    simp [mass,h]
  have t := tendsto_tsum_of_dominated_convergence (f := mass b χ) (g := fun _ => 0) hs hp
    (Eventually.of_forall fun R p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mass_nonneg χ R p)]
      exact mass_le χ R p)
  simpa using t

def cutoff (b : ℕ → ℂ) (χ : DirichletCharacter ℂ m) (R : ℕ) :=
  ∏ p ∈ (range (R+1)).filter (bad b χ), p^(R+1)

theorem cutoff_pos (R : ℕ) : 0 < cutoff b χ R :=
  prod_pos fun _ hp => pow_pos (mem_filter.mp hp).2.1.pos _

theorem uniform_error (hm : CM b) (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    (hs : Summable (exceptions b χ)) (R N : ℕ) :
    (∑ n ∈ range N, ‖b (n+1)-approx b χ (cutoff b χ R) (n+1)‖) ≤
      N * (2 * ∑' p, mass b χ R p) := by
  let S := (range (N+1)).filter (bad b χ)
  let I (p n : ℕ) : ℝ := if den R p ∣ n+1 then 1 else 0
  have hn (n : ℕ) (h : n ∈ range N) :
      ‖b (n+1)-approx b χ (cutoff b χ R) (n+1)‖ ≤ 2 * ∑ p ∈ S, I p n := by
    have hi (p : ℕ) (_ : p ∈ S) : 0 ≤ I p n := by unfold I; split <;> norm_num
    by_cases he : b (n+1) = approx b χ (cutoff b χ R) (n+1)
    · rw [he,sub_self,norm_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg hi)
    obtain ⟨p,hp,hpn,hpow⟩ := approx_failure χ hm hu _ (Nat.succ_pos n) he
    have hmem : p ∈ S := mem_filter.mpr ⟨mem_range.mpr (by
      have := Nat.le_of_dvd (Nat.succ_pos n) hpn
      have := mem_range.mp h
      omega),hp⟩
    have hd : den R p ∣ n+1 := by
      unfold den
      split
      · next hR => exact hpow _ (dvd_prod_of_mem (fun p : ℕ => p^(R+1))
          (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩))
      · exact hpn
    have hh := single_le_sum hi hmem
    rw [show I p n = 1 by simp [I,hd]] at hh
    apply (norm_sub_le _ _).trans
    rw [hu _ (Nat.succ_pos n)]
    linarith [approx_bound χ (cutoff_pos (b := b) χ R) hu (n+1)]
  apply (sum_le_sum hn).trans
  rw [←mul_sum,sum_comm,mul_left_comm (N:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs' := Summable.of_nonneg_of_le (mass_nonneg χ R) (mass_le χ R) hs
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs'.sum_le_tsum S
    (fun p _ => mass_nonneg χ R p)) (Nat.cast_nonneg N))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hbad : bad b χ p := (mem_filter.mp hp).2
  have hd : 0 < den R p := by
    have := hbad.1.pos
    unfold den
    split <;> positivity
  unfold I
  rw [sum_boole,Nat.card_multiples,mass,ite_eq_left hbad,←mul_div_assoc,mul_one,
    le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < den R p)]
  exact_mod_cast Nat.div_mul_le_self N (den R p)

theorem sparse_approx (hm : CM b) (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    (h : SparseCharacter b) : MeanApprox b := by
  obtain ⟨q,hq,ψ,hs⟩ := h
  intro ε he
  obtain ⟨R,hR⟩ := ((total_mass_zero ψ hs).eventually_le_const (half_pos he)).exists
  refine ⟨cutoff b ψ R * q, approx b ψ (cutoff b ψ R), Nat.mul_pos (cutoff_pos ψ R) hq,
    approx_period b ψ (cutoff_pos ψ R),approx_bound ψ (cutoff_pos ψ R) hu,?_⟩
  intro N
  exact (uniform_error ψ hm hu hs R N).trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))

#print axioms total_mass_zero
#print axioms uniform_error
#print axioms sparse_approx
end MO491174

end
end

/-! ## Targets -/
section

open Finset Filter AffineElliott MO491174Review MO491174Elliott437
open scoped Topology
noncomputable section
namespace MO491174

def Correlations (b : ℕ → ℂ) (L : ℕ → ℝ) : Prop :=
  L 0 = 1 ∧ ∀ h : ℕ, 0 < h →
    Tendsto (av (fun n => (b ((n+1).ascFactorial h)).re)) atTop (𝓝 (L h))

theorem sparse_correlations {b : ℕ → ℂ} (hm : CM b) (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    (hs : SparseCharacter b) : ∃ L, Correlations b L := by
  have hlim (h : ℕ) : ∃ r : ℝ, (h = 0 → r = 1) ∧ (0 < h →
      Tendsto (av (fun n => (b ((n+1).ascFactorial h)).re)) atTop (𝓝 r)) := by
    rcases h.eq_zero_or_pos with h0 | hp
    · exact ⟨1,fun _ => rfl,fun _ => by omega⟩
    obtain ⟨r,hr⟩ := block_limit (fun n hn => (hu n hn).le) (sparse_approx hm hu hs) hp
    refine ⟨r,fun h' => by omega,fun _ => ?_⟩
    simp_rw [asc_block hm hu]
    exact hr
  choose L hL ht using hlim
  exact ⟨L,hL 0 rfl,ht⟩

/-- The only remaining sparse arithmetic estimate. No existence of means
or vanishing of energies is included among the conclusions. -/
def LocalInput : Prop :=
  ∀ b : ℕ → ℂ, CM b → (∀ n, 0 < n → ‖b n‖ = 1) →
    (∃ d : ℕ, 0 < d ∧ ∀ n, 0 < n → b n ^ d = 1) →
    (∃ m : ℕ, 0 < m ∧ b m ≠ 1) → SparseCharacter b →
    ∀ L, Correlations b L → LocalEstimate L

theorem sparse_from_local (hloc : LocalInput) : SparseInput := by
  intro b hm hu hd hn hs
  obtain ⟨L,hL⟩ := sparse_correlations hm hu hs
  refine ⟨L,hL.1,hL.2,?_⟩
  apply cross_of_local (A := factorialPhase b) (fun i => hu _ (Nat.factorial_pos i)) hL.1 _
    (hloc b hm hu hd hn hs L hL)
  intro h hh
  simp_rw [factorial_dot hm hu]
  exact hL.2 h hh

theorem mother_of_local (ordinary : RegisteredOrdinary) (ext : GapAfterGRH) (hloc : LocalInput) :
    OMA.S_mo_491174.MainTarget :=
  mother_reduction ordinary (gap_specialization ext) (sparse_from_local hloc)

theorem H2_of_local (ordinary : RegisteredOrdinary) (ext : GapAfterGRH) (hloc : LocalInput) :
    OMA.R_mo_491174_R1.H2 :=
  h2_reduction ordinary (gap_specialization ext) (sparse_from_local hloc)

#check sparse_correlations
#check mother_of_local
#check H2_of_local
#print axioms sparse_correlations
#print axioms sparse_from_local
#print axioms mother_of_local
#print axioms H2_of_local
end MO491174

end
end

/-! ## FiniteTransfer -/
section
open Finset Filter MO491174Review MO491174Elliott437
open scoped Topology
noncomputable section
namespace MO491174

variable {m : ℕ} {b : ℕ → ℂ} (χ : DirichletCharacter ℂ m)

/-- A finite sum over one period. The cutoff is applied to the individual
factors before multiplying. No limit or infinite series is used here. -/
def table (b : ℕ → ℂ) (χ : DirichletCharacter ℂ m) (R h : ℕ) :=
  av (fun n => (block (approx b χ (cutoff b χ R)) h n).re) (cutoff b χ R * m)

theorem table_limit (hq : 0 < m) (hm : CM b) (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    (hs : Summable (exceptions b χ)) {L : ℕ → ℝ} (hl : Correlations b L) (h : ℕ) :
    Tendsto (fun R => table b χ R h) atTop (𝓝 (L h)) := by
  rcases h.eq_zero_or_pos with rfl|hh
  · rw [hl.1]
    apply tendsto_const_nhds.congr'
    filter_upwards with R
    have hd : (↑(cutoff b χ R * m) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (cutoff_pos (b := b) χ R) hq).ne'
    simp only [table,av,block,range_zero,prod_empty,Complex.one_re,
      sum_const,card_range,nsmul_eq_mul,mul_one,div_self hd]
  have ht := hl.2 h hh
  simp_rw [asc_block hm hu] at ht
  have hbound (R : ℕ) : |L h - table b χ R h| ≤ 2*h*(2*∑' p, mass b χ R p) := by
    let c := approx b χ (cutoff b χ R)
    have hc : ∀ i, ‖c i‖ ≤ 1 := approx_bound χ (cutoff_pos χ R) hu
    have hp := approx_period b χ (cutoff_pos (b := b) χ R)
    have pf : Function.Periodic (fun n => (block c h n).re) (cutoff b χ R * m) := by
      intro n
      apply congrArg Complex.re
      apply prod_congr rfl
      intro i _
      rw [show n+cutoff b χ R * m+i+1 = n+i+1+cutoff b χ R * m by omega]
      exact hp _
    have ht' := periodic_av (Nat.mul_pos (cutoff_pos χ R) hq) pf (fun i =>
      (Complex.abs_re_le_norm _).trans (block_bound (fun j _ => hc j) h i))
    apply le_of_tendsto (ht.sub ht').abs
    filter_upwards [eventually_ge_atTop h] with N hN
    exact block_av_error (fun i hi => (hu i hi).le) hc (uniform_error χ hm hu hs R) hh hN
  have ht0 := ((total_mass_zero χ hs).const_mul 2).const_mul (2*(h:ℝ))
  rw [mul_zero,mul_zero] at ht0
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [ht0.eventually_lt_const he] with R hR
  rw [dist_comm,Real.dist_eq]
  exact (hbound R).trans_lt hR

theorem energy_cont {F : ℕ → ℕ → ℝ} {L : ℕ → ℝ}
    (hf : ∀ h, Tendsto (fun R => F R h) atTop (𝓝 (L h))) (H : ℕ) :
    Tendsto (fun R => energy (F R) H) atTop (𝓝 (energy L H)) := by
  exact (((tendsto_finsetSum (range H) fun i _ =>
    (hf (i+1)).const_mul ((H:ℝ) - (i+1))).const_mul 2).const_add (H:ℝ)).div_const _

theorem mixed_cont {F : ℕ → ℕ → ℝ} {L : ℕ → ℝ}
    (hf : ∀ h, Tendsto (fun R => F R h) atTop (𝓝 (L h))) (H K : ℕ) :
    Tendsto (fun R => mixedValue (F R) H K) atTop (𝓝 (mixedValue L H K)) := by
  exact (tendsto_finsetSum (range H) fun i _ =>
    tendsto_finsetSum (range H) fun j _ => hf (max (K+i) j - min (K+i) j)).div_const _

/-- A purely periodic comparison suffices. At each fixed H and k the
slack may be made arbitrarily small by increasing the cutoff R. -/
def FiniteComparison (b : ℕ → ℂ) (χ : DirichletCharacter ℂ m) : Prop :=
  ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ H : ℕ, 0 < H → ∀ᶠ k : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
      mixedValue (table b χ R) H (p^k) ≤ ρ * energy (table b χ R) H +
        (H:ℝ)*p^(a-1) / ↑(p^k : ℕ) + ε

theorem transfer (hq : 0 < m) (hm : CM b) (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    (hs : Summable (exceptions b χ)) {L : ℕ → ℝ} (hl : Correlations b L)
    (hc : FiniteComparison b χ) : LocalEstimate L := by
  obtain ⟨p,a,hp,ha,ρ,hρ,hρ',hc⟩ := hc
  refine ⟨p,a,hp,ha,ρ,hρ,hρ',?_⟩
  intro H hH
  filter_upwards [hc H hH] with k hk
  have ht := table_limit χ hq hm hu hs hl
  apply le_of_forall_pos_le_add
  intro ε he
  exact le_of_tendsto_of_tendsto (mixed_cont (F := table b χ) ht H (p^k))
    ((((energy_cont (F := table b χ) ht H).const_mul ρ).add_const _).add_const ε) (hk ε he)

def FiniteInput : Prop :=
  ∀ b : ℕ → ℂ, CM b → (∀ n, 0 < n → ‖b n‖ = 1) →
    (∃ d : ℕ, 0 < d ∧ ∀ n, 0 < n → b n ^ d = 1) →
    (∃ n : ℕ, 0 < n ∧ b n ≠ 1) → ∀ m : ℕ, 0 < m → ∀ χ : DirichletCharacter ℂ m,
      Summable (exceptions b χ) → FiniteComparison b χ

theorem local_of_finite (hf : FiniteInput) : LocalInput := by
  intro b hm hu hd hn hs L hl
  obtain ⟨q,hq,ψ,hψ⟩ := hs
  exact transfer ψ hq hm hu hψ hl (hf b hm hu hd hn q hq ψ hψ)

theorem mother_of_finite (ordinary : RegisteredOrdinary) (ext : GapAfterGRH) (hf : FiniteInput) :
    OMA.S_mo_491174.MainTarget :=
  mother_of_local ordinary ext (local_of_finite hf)

theorem H2_of_finite (ordinary : RegisteredOrdinary) (ext : GapAfterGRH) (hf : FiniteInput) :
    OMA.R_mo_491174_R1.H2 :=
  H2_of_local ordinary ext (local_of_finite hf)

#check mother_of_finite
#check H2_of_finite
#print axioms table_limit
#print axioms transfer
#print axioms local_of_finite
#print axioms mother_of_finite
#print axioms H2_of_finite
end MO491174

end
end

/-! ## LocalCancellation -/
section
open Finset Filter
open scoped Topology
noncomputable section
namespace MO491174

/-- Strict cancellation from just two different unit phases. -/
theorem strict_pair {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) : ‖1+z‖ < 2 := by
  have he : ‖1+z‖^2 + ‖z-1‖^2 = 4 := by
    have e := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at e
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    linarith
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]

theorem pair_cancel {d a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b)
    {f : ℕ → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) {z : ℂ} (he : f b = f a * z) :
    ‖∑ i ∈ range d, f i‖ ≤ d - (2-‖1+z‖) := by
  let S := (range d).erase a
  have ha' := mem_range.mpr ha
  have hb' : b ∈ S := mem_erase.mpr ⟨hab.symm,mem_range.mpr hb⟩
  have htail : ‖∑ i ∈ S.erase b, f i‖ ≤ ((S.erase b).card : ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum (s := S.erase b) fun i _ => hf i
  have hsize : ((S.erase b).card : ℝ) + 2 = d := by
    exact_mod_cast (show (S.erase b).card + 2 = d from by
      have h1 := card_erase_add_one hb'
      have h2 : S.card+1 = d := by simpa [S] using card_erase_add_one ha'
      omega)
  have hpair : ‖f a + f b‖ ≤ ‖1+z‖ := by
    rw [he,← show f a * (1+z) = f a + f a*z by ring,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf a)
  rw [← add_sum_erase _ f ha',← add_sum_erase _ f hb',← add_assoc]
  apply (norm_add_le _ _).trans
  linarith

/-- Any number of complete blocks inherits a common contraction factor.
Only the ratio of two selected values in each block matters. -/
theorem repeated_cancel {d : ℕ} (hd : 1 < d) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (f : ℕ → ℂ), (∀ i, ‖f i‖ ≤ 1) →
    (∀ t : ℕ, ∃ a b : ℕ, a < d ∧ b < d ∧ a ≠ b ∧ f (t*d+b) = f (t*d+a)*z) →
    ∀ N : ℕ, ‖∑ i ∈ range (N*d), f i‖ ≤ ρ * ↑(N*d : ℕ) := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  let ρ := ((d:ℝ)-(2-‖1+z‖))/d
  refine ⟨ρ,div_nonneg (by linarith [norm_nonneg (1+z)]) hd0.le,
    (div_lt_iff₀ hd0).mpr (by linarith [strict_pair hz hne]),?_⟩
  intro f hf hp N
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨a,b,ha,hb,hab,he⟩ := hp N
    have step := pair_cancel ha hb hab (f := fun i => f (N*d+i)) (fun i => hf _) he
    rw [Nat.succ_mul,sum_range_add,Nat.cast_add,mul_add]
    apply (norm_add_le _ _).trans
    apply add_le_add ih
    unfold ρ
    rw [div_mul_cancel₀ _ hd0.ne']
    exact step

/-- Exact independence on a complete period, with both coordinates
defined by the actual Chinese-remainder map. -/
theorem crt_sum {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (f : ZMod m → ℂ) (g : ZMod n → ℂ) :
    (∑ i : ZMod (m*n), f (ZMod.chineseRemainder h i).1 * g (ZMod.chineseRemainder h i).2) =
      (∑ i, f i) * ∑ j, g j := by
  rw [sum_mul_sum]
  exact ((ZMod.chineseRemainder h).toEquiv.sum_comp
    (fun x : ZMod m × ZMod n => f x.1 * g x.2)).trans (Fintype.sum_prod_type _)

#print axioms strict_pair
#print axioms pair_cancel
#print axioms repeated_cancel
#print axioms crt_sum
end MO491174

end
end

/-! ## Residues -/
section
open Finset Filter MO491174Review
open scoped Topology Classical
noncomputable section
namespace MO491174

def Good (d H r : ℕ) : Prop := ∀ i ∈ range H, ¬ d ∣ r+i+1

theorem periodic_sum {f : ℕ → ℝ} {K : ℕ} (hp : Function.Periodic f K) (n : ℕ) :
    (∑ i ∈ range K, f (n+i)) = ∑ i ∈ range K, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := sum_range_succ' (fun i => f (n+i)) K
    rw [sum_range_succ,ih,hp] at e
    simp only [Nat.add_zero,← Nat.add_assoc] at e
    simp only [Nat.add_right_comm n 1]
    linarith

def hits (d H r : ℕ) : ℝ :=
  ∑ i ∈ range H, if d ∣ r+i+1 then (1:ℝ) else 0

theorem sum_hits {d K : ℕ} (hd : d ∣ K) (H : ℕ) :
    (∑ r ∈ range K, hits d H r) = H * (↑(K/d : ℕ):ℝ) := by
  let f (n : ℕ) := if d ∣ n+1 then (1:ℝ) else 0
  have hp : Function.Periodic f K := by
    intro n
    have e : d ∣ n+1+K ↔ d ∣ n+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,
        Nat.add_zero,Nat.mod_mod,Nat.dvd_iff_mod_eq_zero]
    simp only [f,Nat.add_right_comm n K,e]
  unfold hits
  rw [sum_comm]
  have he (i : ℕ) : (∑ r ∈ range K, if d ∣ r+i+1 then (1:ℝ) else 0) = ↑(K/d : ℕ) := by
    simp_rw [Nat.add_comm _ i]
    change (∑ r ∈ range K, f (i+r)) = _
    rw [periodic_sum hp]
    unfold f
    rw [sum_boole,Nat.card_multiples]
  simp_rw [he]
  rw [sum_const,card_range,nsmul_eq_mul]

theorem aggregate {d K H : ℕ} (hd : d ∣ K) (C E : ℕ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (he : ∀ r ∈ range K, 0 ≤ E r) (hb : ∀ r ∈ range K, C r ≤ 1)
    (hg : ∀ r ∈ range K, Good d H r → C r ≤ ρ * E r) :
    av C K ≤ ρ * av E K + H * (↑(K/d : ℕ):ℝ) / K := by
  have step (r : ℕ) (hr : r ∈ range K) : C r ≤ ρ * E r + hits d H r := by
    have hn (i : ℕ) (_ : i ∈ range H) : (0:ℝ) ≤ if d ∣ r+i+1 then 1 else 0 := by
      split <;> norm_num
    by_cases h : Good d H r
    · exact (hg r hr h).trans (le_add_of_nonneg_right (sum_nonneg hn))
    unfold Good at h
    push Not at h
    obtain ⟨i,hi,hi'⟩ := h
    have hx : (1:ℝ) ≤ hits d H r := by
      have ha := single_le_sum hn hi
      rwa [ite_eq_left hi'] at ha
    exact (hb r hr).trans (hx.trans (le_add_of_nonneg_left (mul_nonneg hρ (he r hr))))
  have hs := sum_le_sum step
  rw [sum_add_distrib,←mul_sum,sum_hits hd] at hs
  unfold av
  rw [←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)

theorem aggregate_prime {p a k H : ℕ} (hp : p.Prime) (ha : 0 < a) (hk : a ≤ k)
    (C E : ℕ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (he : ∀ r ∈ range (p^k), 0 ≤ E r) (hb : ∀ r ∈ range (p^k), C r ≤ 1)
    (hg : ∀ r ∈ range (p^k), Good (p^(k-a+1)) H r → C r ≤ ρ * E r) :
    av C (p^k) ≤ ρ * av E (p^k) + (H:ℝ)*p^(a-1) / ↑(p^k : ℕ) := by
  have eq : p^k = p^(k-a+1) * p^(a-1) := by rw [←pow_add,show k-a+1+(a-1)=k by omega]
  have hd : p^(k-a+1) ∣ p^k := ⟨_,eq⟩
  have div : p^k / p^(k-a+1) = p^(a-1) := by
    rw [eq,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have h := aggregate hd C E hρ he hb hg
  rwa [div,Nat.cast_pow] at h

#print axioms sum_hits
#print axioms aggregate
#print axioms aggregate_prime
end MO491174

end
end

/-! ## Fibers -/
section
open Finset Filter MO491174Review MO491174Elliott437
open scoped Topology
noncomputable section
namespace MO491174

def fiber (f : ℕ → ℝ) (K N r : ℕ) := av (fun y => f (y*K+r)) N

theorem av_fiber (f : ℕ → ℝ) (K N : ℕ) : av (fiber f K N) K = av f (N*K) := by
  have he : (∑ y ∈ range N, ∑ r ∈ range K, f (y*K+r)) = ∑ i ∈ range (N*K), f i := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add]
  unfold fiber av
  rw [←sum_div,sum_comm,he,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem fiber_bound {K : ℕ} (hK : 0 < K) {F E : ℕ → ℝ} (hb : ∀ n, F n ≤ 1)
    (he : ∀ n, 0 ≤ E n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {l v : ℝ} (hf : Tendsto (av F) atTop (𝓝 l)) (hv : Tendsto (av E) atTop (𝓝 v))
    {d H : ℕ} (hd : d ∣ K)
    (hg : ∀ r ∈ range K, Good d H r → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, fiber F K N r ≤ ρ * fiber E K N r + ε) :
    l ≤ ρ * v + H * (↑(K/d : ℕ):ℝ) / K := by
  have ht : Tendsto (fun N : ℕ => N*K) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    exact fun n => Nat.le_mul_of_pos_right n hK
  apply le_of_forall_pos_le_add
  intro ε hε
  have allGood (S : Finset ℕ) : ∀ᶠ N : ℕ in atTop, ∀ r ∈ S, r ∈ range K →
      Good d H r → fiber F K N r ≤ ρ * fiber E K N r + ε := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have h : ∀ᶠ N : ℕ in atTop, a ∈ range K → Good d H a →
          fiber F K N a ≤ ρ * fiber E K N a + ε := by
        by_cases hmem : a ∈ range K
        · by_cases hgood : Good d H a
          · exact (hg a hmem hgood ε hε).mono fun _ hh _ _ => hh
          simp [hgood]
        simp [hmem]
      filter_upwards [h,ih] with N hn hS r hr
      rcases mem_insert.mp hr with rfl|h'
      · exact hn
      · exact hS r h'
  apply le_of_tendsto_of_tendsto (hf.comp ht) ((((hv.comp ht).const_mul ρ).add_const _).add_const ε)
  filter_upwards [allGood (range K),eventually_gt_atTop 0] with N hn hN
  have hge (r : ℕ) (_ : r ∈ range K) : 0 ≤ fiber E K N r :=
    div_nonneg (sum_nonneg fun _ _ => he _) (Nat.cast_nonneg N)
  have hle (r : ℕ) (_ : r ∈ range K) : fiber F K N r - ε ≤ 1 := by
    have h : fiber F K N r ≤ 1 := by
      rw [fiber,av,div_le_iff₀ (by positivity : (0:ℝ) < N),one_mul]
      simpa using sum_le_sum (s := range N) (fun y _ => hb (y*K+r))
    linarith
  have hh := aggregate (H := H) hd (fun r => fiber F K N r - ε) (fiber E K N) hρ hge hle
    (fun r hr hrg => sub_le_iff_le_add.mpr (hn r hr hr hrg))
  have eq : av (fun r => fiber F K N r - ε) K = av (fiber F K N) K - ε := by
    rw [av,av,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ (by positivity : (K:ℝ) ≠ 0)]
  rw [eq,av_fiber,av_fiber] at hh
  exact sub_le_iff_le_add.mp hh

def crossTerm (W : ℕ → ℂ) (K n : ℕ) := dot (W (n+K)) (W n)
def pairCost (W : ℕ → ℂ) (K n : ℕ) := (‖W (n+K)‖^2 + ‖W n‖^2) / 2

theorem pairCost_limit {W : ℕ → ℂ} (hw : ∀ i, ‖W i‖ ≤ 1) {v : ℝ}
    (hv : Tendsto (cost W) atTop (𝓝 v)) (K : ℕ) :
    Tendsto (av (pairCost W K)) atTop (𝓝 v) := by
  have h := shifted_limit (v := fun i => ‖W i‖^2) (fun i => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (hw i)) hv K
  have e := (h.add hv).div_const 2
  rw [show (v+v)/2=v by ring] at e
  apply e.congr'
  filter_upwards with N
  simp only [av,pairCost,cost,← sum_div,sum_add_distrib]
  ring

def FiberEstimate (A : ℕ → ℂ) : Prop :=
  ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ H : ℕ, 0 < H → ∀ᶠ k : ℕ in atTop,
      ∀ r ∈ range (p^k), Good (p^(k-a+1)) H r → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N : ℕ in atTop,
          fiber (crossTerm (win A H) (p^k)) (p^k) N r ≤
            ρ * fiber (pairCost (win A H) (p^k)) (p^k) N r + ε

theorem local_of_fibers {b : ℕ → ℂ} (hm : CM b) (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    {L : ℕ → ℝ} (hl : Correlations b L) (hc : FiberEstimate (factorialPhase b)) :
    LocalEstimate L := by
  obtain ⟨p,a,hp,ha,ρ,hρ,hρ',hc⟩ := hc
  refine ⟨p,a,hp,ha,ρ,hρ,hρ',?_⟩
  intro H hH
  filter_upwards [hc H hH,eventually_ge_atTop a] with k hk hka
  have eq : p^k = p^(k-a+1) * p^(a-1) := by rw [←pow_add,show k-a+1+(a-1)=k by omega]
  have hd : p^(k-a+1) ∣ p^k := ⟨_,eq⟩
  have div : p^k / p^(k-a+1) = p^(a-1) := by
    rw [eq,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  have hu' (n : ℕ) : ‖factorialPhase b n‖ = 1 := hu _ (Nat.factorial_pos _)
  have hL (h : ℕ) (hh : 0 < h) :
      Tendsto (av (fun n => dot (factorialPhase b (n+h)) (factorialPhase b n))) atTop (𝓝 (L h)) := by
    simp_rw [factorial_dot hm hu]
    exact hl.2 h hh
  have hw := win_le (fun i => (hu' i).le) H
  have hb (n : ℕ) : crossTerm (win (factorialPhase b) H) (p^k) n ≤ 1 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (hw _) (norm_nonneg _) (hw _)
  have he (n : ℕ) : 0 ≤ pairCost (win (factorialPhase b) H) (p^k) n := by
    unfold pairCost
    positivity
  have h := fiber_bound (pow_pos hp.pos k) hb he hρ (mixed_limit hu' hl.1 hL H (p^k))
    (pairCost_limit hw (energy_is_cost hu' hl.1 hL H) (p^k)) hd hk
  rwa [div,Nat.cast_pow] at h

#print axioms av_fiber
#print axioms fiber_bound
#print axioms pairCost_limit
#print axioms local_of_fibers
end MO491174

end
end

/-! ## CRTBound -/
section
open Finset Filter MO491174Review MO491174Elliott437
open scoped Topology ComplexConjugate
noncomputable section
namespace MO491174

theorem residue_sum {m : ℕ} [NeZero m] (f : ZMod m → ℝ) :
    (∑ i ∈ range m, f i) = ∑ x, f x := by
  refine sum_bij (fun i _ => (i : ZMod m)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj h
    have e := congrArg ZMod.val h
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using e
  · intro x _
    exact ⟨x.val,mem_range.mpr x.val_lt,ZMod.natCast_zmod_val x⟩

theorem residue_limit {m : ℕ} [NeZero m] (f : ZMod m → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    Tendsto (av (fun i => f i)) atTop (𝓝 ((∑ x, f x) / (m:ℝ))) := by
  have hp : Function.Periodic (fun i : ℕ => f i) m := by
    intro i
    simp
  have ht := periodic_av (NeZero.pos m) hp (fun i => hf i)
  rwa [show (av (fun i => f i) m) = (∑ x, f x) / (m:ℝ) by rw [av,residue_sum]] at ht

theorem independent_bound {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (f : ZMod m → ℂ) (g : ZMod n → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : ‖∑ i, f i‖ ≤ ρ * m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, av (fun i => (f i * g i).re) N ≤
      ρ * av (fun i => ‖g i‖) N + ε := by
  let F (i : ZMod (m*n)) := (f (ZMod.chineseRemainder h i).1 * g (ZMod.chineseRemainder h i).2).re
  have hb (i : ZMod (m*n)) : |F i| ≤ 1 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans (hf _)
  have h1 := residue_limit F hb
  have h2 := (residue_limit (fun i => ‖g i‖) (fun i => by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hg i)).const_mul ρ
  have hlim : (∑ i, F i) / (↑(m*n : ℕ):ℝ) ≤ ρ * ((∑ j, ‖g j‖) / (n:ℝ)) := by
    have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
    have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    unfold F
    rw [←Complex.re_sum,crt_sum,Nat.cast_mul,div_le_iff₀ (by positivity : (0:ℝ) < m*n)]
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    apply (mul_le_mul hc (norm_sum_le _ _) (norm_nonneg _) (mul_nonneg hρ (Nat.cast_nonneg _))).trans
    exact le_of_eq (by field_simp)
  have ht := (h1.sub h2).eventually_le_const (show _ < ε by linarith)
  filter_upwards [ht] with N hN
  apply sub_le_iff_le_add'.mp
  simpa [F] using hN

#print axioms residue_sum
#print axioms residue_limit
#print axioms independent_bound
end MO491174

end
end

/-! ## Factorization -/
section
open Finset Filter MO491174Review MO491174Elliott437
open scoped Topology ComplexConjugate
noncomputable section
namespace MO491174

/-- The approximating functions have independent periods. The first has
unit norm and a strict finite mean bound, the second lies in the disk. -/
def PeriodicFactors (P : ℕ → ℂ) (ρ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (m n : ℕ) (_ : NeZero m) (_ : NeZero n), m.Coprime n ∧
    ∃ (f : ZMod m → ℂ) (g : ZMod n → ℂ),
      (∀ i, ‖f i‖ = 1) ∧ (∀ i, ‖g i‖ ≤ 1) ∧ ‖∑ i, f i‖ ≤ ρ * m ∧
      ∀ᶠ N : ℕ in atTop, av (fun y => ‖P y - f y * g y‖) N ≤ η

private theorem av_add_le {f g e : ℕ → ℝ} (h : ∀ i, f i ≤ g i + e i) (N : ℕ) :
    av f N ≤ av g N + av e N := by
  rw [av,av,av,←add_div,←sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

theorem bound_of_factors {P : ℕ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hf : PeriodicFactors P ρ) {E : ℕ → ℝ} (hb : ∀ y, ‖P y‖ ≤ E y) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, av (fun y => (P y).re) N ≤ ρ * av E N + ε := by
  obtain ⟨m,n,hm,hn,hcop,f,g,hf,hg,hc,ht⟩ := hf (ε/3) (by positivity)
  let : NeZero m := hm
  let : NeZero n := hn
  let e (y : ℕ) := ‖P y - f y * g y‖
  have hu (y : ℕ) : (P y).re ≤ (f y * g y).re + e y := by
    have h := Complex.re_le_norm (P y - f y * g y)
    rw [Complex.sub_re] at h
    exact sub_le_iff_le_add'.mp h
  have hv (y : ℕ) : ‖g y‖ ≤ E y + e y := by
    have h := norm_sub_norm_le (f y * g y) (P y)
    rw [norm_mul,hf,one_mul,norm_sub_rev] at h
    exact (sub_le_iff_le_add'.mp h).trans (add_le_add (hb y) le_rfl)
  filter_upwards [ht,independent_bound hcop f g (fun i => (hf i).le) hg hρ hc
    (show 0 < ε/3 by positivity)] with N hN h
  have eN : av e N ≤ ε/3 := hN
  have h' := mul_le_mul_of_nonneg_left ((av_add_le hv N).trans (add_le_add le_rfl eN)) hρ
  linarith [av_add_le hu N,mul_le_of_le_one_left he.le hρ'.le]

def fiberProduct (W : ℕ → ℂ) (K r y : ℕ) :=
  W (y*K+r+K) * conj (W (y*K+r))

def FactorInput : Prop :=
  ∀ b : ℕ → ℂ, CM b → (∀ n, 0 < n → ‖b n‖ = 1) →
    (∃ d : ℕ, 0 < d ∧ ∀ n, 0 < n → b n ^ d = 1) →
    (∃ n : ℕ, 0 < n ∧ b n ≠ 1) → SparseCharacter b →
    ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ H : ℕ, 0 < H → ∀ᶠ k : ℕ in atTop,
        ∀ r ∈ range (p^k), Good (p^(k-a+1)) H r →
          PeriodicFactors (fiberProduct (win (factorialPhase b) H) (p^k) r) ρ

theorem local_of_factors (h : FactorInput) : LocalInput := by
  intro b hm hu hd hn hs L hl
  obtain ⟨p,a,hp,ha,ρ,hρ,hρ',hc⟩ := h b hm hu hd hn hs
  apply local_of_fibers hm hu hl
  refine ⟨p,a,hp,ha,ρ,hρ,hρ',?_⟩
  intro H hH
  filter_upwards [hc H hH] with k hk
  intro r hr hgood ε he
  let W := win (factorialPhase b) H
  have bound (y : ℕ) : ‖fiberProduct W (p^k) r y‖ ≤ pairCost W (p^k) (y*p^k+r) := by
    rw [fiberProduct,norm_mul,RCLike.norm_conj,pairCost]
    nlinarith [sq_nonneg (‖W (y*p^k+r+p^k)‖ - ‖W (y*p^k+r)‖)]
  exact bound_of_factors hρ hρ' (hk r hr hgood) bound he

theorem targets_of_factors (ordinary : RegisteredOrdinary) (ext : GapAfterGRH) (h : FactorInput) :
    OMA.S_mo_491174.MainTarget ∧ OMA.R_mo_491174_R1.H2 :=
  ⟨mother_of_local ordinary ext (local_of_factors h),H2_of_local ordinary ext (local_of_factors h)⟩

#check targets_of_factors
#print axioms bound_of_factors
#print axioms local_of_factors
#print axioms targets_of_factors
end MO491174

end
end

/-! ## ArchBridge -/
section
open Filter Finset AffineElliott MO491174Elliott437
open scoped Topology ComplexConjugate
noncomputable section
namespace MO491174

/-- The A=3 special case of (14), in squared-distance form. -/
def Arch14 : Prop := ∀ B : ℝ, ∀ᶠ X : ℝ in atTop, ∀ t : ℝ,
  1 ≤ |t| → |t| ≤ X^3 →
  B < distSq (fun _ => 1) (twist (1 : DirichletCharacter ℂ 1) t) X

theorem principal_cost (q : ℕ) (s X : ℝ) :
    distSq (fun _ => 1) (twist (1 : DirichletCharacter ℂ 1) s) X ≤
    2 * distSq (fun _ => 1) (twist (1 : DirichletCharacter ℂ q) s) X := by
  rw [distSq,distSq,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp' := (mem_filter.mp hp).2.pos
  have hu : ‖(p:ℂ)^((s:ℂ)*Complex.I)‖ = 1 := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos
      (show (0:ℝ)<p by exact_mod_cast hp') ((s:ℂ)*Complex.I)
  rw [←mul_div_assoc,twist,twist,
    MulChar.one_apply ((ZMod.isUnit_iff_coprime p 1).mpr (by simp)),one_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := Complex.abs_re_le_norm ((p:ℂ)^((s:ℂ)*Complex.I))
  rw [hu] at h
  by_cases hq : IsUnit (p : ZMod q)
  · rw [MulChar.one_apply hq]
    simp only [one_mul,Complex.conj_re]
    linarith [le_abs_self ((p:ℂ)^((s:ℂ)*Complex.I)).re]
  simp only [MulChar.map_nonunit _ hq,zero_mul,map_zero,one_mul,Complex.conj_re,Complex.zero_re]
  linarith [neg_le_abs ((p:ℂ)^((s:ℂ)*Complex.I)).re]

theorem fixed_of_arch (h : Arch14) : FixedGap := by
  intro q _ χ δ hδ C
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have hnd : 1 < (n:ℝ)*δ := (div_lt_iff₀ hδ).mp hn
  have hn' : 0 < n := by exact_mod_cast (div_pos one_pos hδ).trans hn
  let d := Fintype.card (DirichletCharacter ℂ q) * n
  have hc : 0 < Fintype.card (DirichletCharacter ℂ q) := Fintype.card_pos
  have hd : 0 < d := Nat.mul_pos hc hn'
  have hdn : (n:ℝ) ≤ d := by exact_mod_cast Nat.le_mul_of_pos_left n hc
  have he : χ^d = 1 := by rw [show d = _ * n from rfl,pow_mul,← Nat.card_eq_fintype_card,pow_card_eq_one',one_pow]
  filter_upwards [h (2 * ((d:ℝ)^2*C)),eventually_ge_atTop (d:ℝ)] with X hX hx t ht hg
  have hb := finite_order_bound (b := fun _ => 1) hd (fun _ _ => one_pow _) (fun _ _ => norm_one) χ t X
  rw [he] at hb
  have hlow : 1 ≤ |(d:ℝ)*t| := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hnd.le.trans (mul_le_mul hdn hg hδ.le (Nat.cast_nonneg _))
  have hhigh : |(d:ℝ)*t| ≤ X^3 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_succ']
    exact mul_le_mul hx ht (abs_nonneg _) ((Nat.cast_nonneg d).trans hx)
  have hw := (hX _ hlow hhigh).trans_le (principal_cost q _ X)
  have hc' : (d:ℝ)^2 * C < (d:ℝ)^2 * distSq (fun _ => 1) (twist χ t) X := by linarith
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (d:ℝ)^2)).mp hc'

theorem targets_arch (ordinary : RegisteredOrdinary) (h : Arch14) (hf : FactorInput) :
    OMA.S_mo_491174.MainTarget ∧ OMA.R_mo_491174_R1.H2 :=
  ⟨mother_reduction ordinary (fixed_of_arch h) (sparse_from_local (local_of_factors hf)),
   h2_reduction ordinary (fixed_of_arch h) (sparse_from_local (local_of_factors hf))⟩

#print axioms principal_cost
#print axioms fixed_of_arch
#print axioms targets_arch
end MO491174

end
end

/-! ## Away -/
section
open Filter Finset
open scoped Topology ComplexConjugate Classical
noncomputable section
namespace MO491174

def Away (p : ℕ) (c : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (T : ℕ) (g : ℕ → ℂ), 0 < T ∧ p.Coprime T ∧ Function.Periodic g T ∧
    (∀ n, ‖g n‖ ≤ 1) ∧ ∀ N : ℕ, (∑ n ∈ range N, ‖c (n+1)-g (n+1)‖) ≤ N * ε

theorem away_sparse {p m : ℕ} (hp : p.Prime) (χ : DirichletCharacter ℂ m)
    (hm : 0 < m) (hpm : p.Coprime m) {c : ℕ → ℂ} (hc : CM c)
    (hu : ∀ n, 0 < n → ‖c n‖ = 1) (he : c p = χ p)
    (hs : Summable (exceptions c χ)) : Away p c := by
  intro ε hε
  obtain ⟨R,hR⟩ := ((total_mass_zero χ hs).eventually_le_const (half_pos hε)).exists
  have hcop : p.Coprime (cutoff c χ R) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hb : bad c χ q := (mem_filter.mp hq).2
    have hne : p ≠ q := by rintro rfl; exact hb.2 he
    exact (Nat.coprime_primes hp hb.1 |>.mpr hne).pow_right _
  refine ⟨cutoff c χ R * m, approx c χ (cutoff c χ R), Nat.mul_pos (cutoff_pos χ R) hm,
    hcop.mul_right hpm,approx_period c χ (cutoff_pos χ R),approx_bound χ (cutoff_pos χ R) hu,?_⟩
  intro N
  exact (uniform_error χ hc hu hs R N).trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))

theorem from_periodic {T : ℕ} (ht : 0 < T) {g : ℕ → ℂ} (hg : Function.Periodic g T)
    (i : ℕ) : g (i:ZMod T).val = g i := by
  let : NeZero T := ⟨ht.ne'⟩
  rw [ZMod.val_natCast]
  have h := hg.nat_mul (i/T) (i%T)
  rw [Nat.cast_id,Nat.mul_comm (i/T),Nat.mod_add_div] at h
  exact h.symm

theorem sum_error_progression {c g : ℕ → ℂ} {δ : ℝ}
    (he : ∀ N : ℕ, (∑ n ∈ range N, ‖c (n+1)-g (n+1)‖) ≤ N * δ)
    {K : ℕ} (hk : 0 < K) (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, av (fun y => ‖c (y*K+j+1)-g (y*K+j+1)‖) N ≤ 2*K*δ := by
  filter_upwards [eventually_ge_atTop j,eventually_gt_atTop 0] with N hj hN
  let S := (range N).image (fun y => y*K+j)
  have sub : S ⊆ range (2*K*N) := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    have hy' := Nat.mul_lt_mul_of_pos_right (mem_range.mp hy) hk
    have hj' := hj.trans (Nat.le_mul_of_pos_right N hk)
    rw [mem_range, mul_assoc, mul_comm K N]
    omega
  have h := (sum_le_sum_of_subset_of_nonneg
    (f := fun n => ‖c (n+1)-g (n+1)‖) sub (fun _ _ _ => norm_nonneg _)).trans (he _)
  unfold S at h
  rw [sum_image (by
    intro i _ k _ e
    exact Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel e))] at h
  rw [av,div_le_iff₀ (by positivity : (0:ℝ) < N)]
  apply h.trans
  push_cast
  exact le_of_eq (by ring)

theorem mul_error {x y z w : ℂ} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖x*y-z*w‖ ≤ ‖x-z‖+‖y-w‖ := by
  rw [show x*y-z*w = (x-z)*y+z*(y-w) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hy)
    (mul_le_of_le_one_left (norm_nonneg _) hz)

theorem av_le {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) (N : ℕ) : av f N ≤ av g N :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

theorem av_sum (f : ℕ → ℕ → ℝ) (H N : ℕ) :
    av (fun y => ∑ i ∈ range H, f i y) N = ∑ i ∈ range H, av (f i) N := by
  simp only [av,←sum_div]
  rw [sum_comm]

#print axioms away_sparse
#print axioms from_periodic
#print axioms sum_error_progression
#print axioms mul_error
end MO491174

end
end

/-! ## LocalLaw -/
section
open Filter Finset
open scoped Topology ComplexConjugate Classical
noncomputable section
namespace MO491174

structure Law (p a : ℕ) (u : ℕ → ℂ) : Prop where
  prime : p.Prime
  pos : 0 < a
  cm : CM u
  unit : ∀ n, 0 < n → ‖u n‖ = 1
  stable : ∀ n t, ¬ p ∣ n → u (n+p^a*t) = u n
  jump : ∃ w : ℕ, 0 < w ∧ p^(a-1) ∣ w ∧ u (w+1) ≠ 1

variable {p a : ℕ} {u : ℕ → ℂ}

theorem Law.extend (h : Law p a u) (s n t : ℕ) (hn : ¬ p^(s+1) ∣ n) :
    u (n+p^(s+a)*t) = u n := by
  have hp := h.prime.pos
  induction s generalizing n with
  | zero => simpa using h.stable n t (by simpa using hn)
  | succ s ih =>
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      have hm : ¬ p^(s+1) ∣ m := fun e => hn (by rw [pow_succ']; exact Nat.mul_dvd_mul_left p e)
      have hm' : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at hm)
      rw [show s+1+a = (s+a)+1 by omega,pow_succ' p (s+a),mul_assoc,←mul_add,
        h.cm _ _ hp (by positivity),ih m hm,h.cm _ _ hp hm']
    · rw [show s+1+a = a+(s+1) by omega,pow_add,mul_assoc]
      exact h.stable _ _ hd

theorem Law.unit_one (h : Law p a u) : u 1 = 1 := by
  have e := h.cm 1 1 one_pos one_pos
  have hn : u 1 ≠ 0 := norm_pos_iff.mp (by rw [h.unit 1 one_pos]; norm_num)
  exact mul_left_cancel₀ hn (by simpa using e.symm)

theorem Law.good {k H r : ℕ} (h : Law p a u) (hk : a ≤ k)
    (hg : Good (p^(k-a+1)) H r) (y j : ℕ) (hj : j ≤ H) :
    block u j (y*p^k+r) = block u j r := by
  apply prod_congr rfl
  intro i hi
  have e := h.extend (k-a) (r+i+1) y (hg i (range_mono hj hi))
  rw [Nat.sub_add_cancel hk] at e
  rw [show y*p^k+r+i+1 = r+i+1+p^k*y by ring,e]

def cycle (u : ℕ → ℂ) (K r y : ℕ) := block u K (y*K+r)

theorem Law.cycle_norm (h : Law p a u) (K r y : ℕ) : ‖cycle u K r y‖ = 1 := by
  rw [cycle,block,norm_prod]
  exact prod_eq_one fun i _ => h.unit _ (by omega)

/-- A shift by a multiple of p^(a-1) leaves all but the unique multiple
of K unchanged. No evaluation or ordering of the other factors is needed. -/
theorem Law.cycle_shift (h : Law p a u) {k r : ℕ} (hk : 0 < k) (hr : r < p^k)
    (y w : ℕ) (hw : p^(a-1) ∣ w) (z : ℂ) (hz : u (y+w+1) = u (y+1)*z) :
    cycle u (p^k) r (y+w) = cycle u (p^k) r y * z := by
  have hp := h.prime.pos
  have ha := h.pos
  let K := p^k
  let j := K-r-1
  have hj : j ∈ range K := mem_range.mpr (by unfold j K; omega)
  have hjs : r+j+1 = K := by unfold j K; omega
  let F (v i : ℕ) := u (v*K+r+i+1)
  have special (v : ℕ) : F v j = u K * u (v+1) := by
    unfold F
    rw [show v*K+r+j+1 = K*(v+1) by rw [mul_add,mul_one,mul_comm K v]; omega]
    exact h.cm _ _ (pow_pos hp _) (by omega)
  have other (i : ℕ) (hi : i ∈ (range K).erase j) : F (y+w) i = F y i := by
    obtain ⟨hne,hik⟩ := mem_erase.mp hi
    have hil := mem_range.mp hik
    have hn : ¬ K ∣ y*K+r+i+1 := by
      intro hd
      have he : K ∣ r+i+1 := by
        rw [show r+i+1 = (y*K+r+i+1)-y*K by omega]
        exact Nat.dvd_sub hd (dvd_mul_left _ _)
      obtain ⟨t,ht⟩ := he
      have htp : t ≠ 0 := by intro e; simp [e] at ht
      have htl : t < 2 := by
        by_contra! hge
        have e := Nat.mul_le_mul_left K hge
        change r < K at hr
        omega
      have : t = 1 := by omega
      rw [this,mul_one] at ht
      omega
    obtain ⟨v,hv⟩ := hw
    have eq : w*K = p^(k-1+a)*v := by
      rw [hv,show k-1+a = (a-1)+k by omega,pow_add]
      unfold K
      ring
    unfold F
    rw [show (y+w)*K+r+i+1 = y*K+r+i+1 + w*K by ring,eq]
    exact h.extend (k-1) _ _ (by rw [Nat.sub_add_cancel hk]; exact hn)
  change (∏ i ∈ range K, F (y+w) i) = (∏ i ∈ range K, F y i) * z
  rw [←mul_prod_erase _ _ hj,←mul_prod_erase (range K) (F y) hj,prod_congr rfl other,
    special,special,hz]
  ring

#print axioms Law.extend
#print axioms Law.good
#print axioms Law.cycle_shift
end MO491174

end
end

/-! ## Cycle -/
section
open Filter Finset
open scoped Topology ComplexConjugate Classical
noncomputable section
namespace MO491174

variable {p a : ℕ} {u : ℕ → ℂ}

theorem Law.cycle_gap (h : Law p a u) :
    ∃ (d : ℕ) (ρ : ℝ), 0 < d ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ (k r : ℕ), 0 < k → r < p^k → ∀ D : ℕ, d ≤ D →
    ‖∑ i ∈ range (p^D), cycle u (p^k) r i‖ ≤ ρ * ↑(p^D : ℕ) := by
  obtain ⟨w,hw,hd,hne⟩ := h.jump
  obtain ⟨s,hs⟩ := (tendsto_pow_atTop_atTop_of_one_lt h.prime.one_lt |>.eventually_gt_atTop
    (w+1)).exists
  let d := s+a
  have hdp : 0 < d := by unfold d; have := h.pos; omega
  have hp := h.prime.one_lt
  have hbig : w+1 < p^d := hs.trans_le (pow_le_pow_right₀ hp.le (by unfold d; omega))
  have h1 : 1 < p^d := by omega
  obtain ⟨ρ,hρ,hρ',hrho⟩ := repeated_cancel h1 (h.unit (w+1) (by omega)) hne
  refine ⟨d,ρ,hdp,hρ,hρ',?_⟩
  intro k r hk hr D hD
  have he (t : ℕ) : u (t*p^d+w+1) = u (t*p^d+1)*u (w+1) := by
    have hno : ¬ p^(s+1) ∣ w+1 := fun e =>
      (not_le.mpr (hs.trans_le (pow_le_pow_right₀ hp.le (by omega : s ≤ s+1))))
        (Nat.le_of_dvd (by omega) e)
    have he1 : u (t*p^d+1) = 1 := by
      rw [show t*p^d+1 = 1+p^(s+a)*t by unfold d; ring,
        h.extend s 1 t (by
          intro hdiv
          have := Nat.le_of_dvd one_pos hdiv
          have hl := pow_le_pow_right₀ hp.le (by omega : s ≤ s+1)
          omega),h.unit_one]
    rw [he1,one_mul,show t*p^d+w+1 = w+1+p^(s+a)*t by unfold d; ring,h.extend s _ _ hno]
  have hblocks (t : ℕ) : ∃ i j : ℕ, i < p^d ∧ j < p^d ∧ i ≠ j ∧
      cycle u (p^k) r (t*p^d+j) = cycle u (p^k) r (t*p^d+i)*u (w+1) := by
    refine ⟨0,w,by omega,by omega,by omega,?_⟩
    rw [Nat.add_zero]
    exact h.cycle_shift hk hr _ w hd _ (he t)
  have H := hrho (cycle u (p^k) r) (fun i => (h.cycle_norm _ _ _).le) hblocks (p^(D-d))
  rwa [←pow_add,Nat.sub_add_cancel hD] at H

theorem Law.cycle_approx (h : Law p a u) {k r : ℕ} (hk : 0 < k) (hr : r < p^k)
    (s D : ℕ) (hD : s+a ≤ D) (y : ℕ) (hy : ¬ p^(s+1) ∣ y+1) :
    cycle u (p^k) r (y % p^D) = cycle u (p^k) r y := by
  let w := p^D * (y / p^D)
  have hw : p^(s+a) ∣ w := dvd_mul_of_dvd_left (pow_dvd_pow p hD) _
  have hd : p^(a-1) ∣ w := dvd_trans (pow_dvd_pow p (by omega : a-1 ≤ s+a)) hw
  have eq : y%p^D+w = y := Nat.mod_add_div y _
  have hs : ¬ p^(s+1) ∣ y%p^D+1 := by
    intro ht
    have ha := h.pos
    have hh := dvd_trans (pow_dvd_pow p (by omega : s+1 ≤ s+a)) hw
    apply hy
    rw [show y+1 = y%p^D+1+w by omega]
    exact dvd_add ht hh
  have hu : u (y%p^D+w+1) = u (y%p^D+1)*1 := by
    obtain ⟨t,ht⟩ := hw
    rw [mul_one,show y%p^D+w+1 = y%p^D+1+p^(s+a)*t by omega,h.extend s _ t hs]
  have e := h.cycle_shift hk hr _ w hd 1 hu
  rw [eq,mul_one] at e
  exact e.symm

theorem Law.cycle_error (h : Law p a u) {k r : ℕ} (hk : 0 < k) (hr : r < p^k)
    (s D : ℕ) (hD : s+a ≤ D) (N : ℕ) (hN : 0 < N) :
    av (fun y => ‖cycle u (p^k) r y - cycle u (p^k) r (y%p^D)‖) N ≤
      2 / (↑(p^(s+1) : ℕ) : ℝ) := by
  have hb (y : ℕ) (_ : y ∈ range N) :
      ‖cycle u (p^k) r y - cycle u (p^k) r (y%p^D)‖ ≤
        2 * (if p^(s+1) ∣ y+1 then (1:ℝ) else 0) := by
    split
    · exact (norm_sub_le _ _).trans (by rw [h.cycle_norm,h.cycle_norm]; norm_num)
    · next hn => simp [h.cycle_approx hk hr s D hD y hn]
  have hp := h.prime.pos
  rw [av,div_le_div_iff₀ (by positivity : (0:ℝ)<N) (by positivity)]
  apply (mul_le_mul_of_nonneg_right (sum_le_sum hb) (Nat.cast_nonneg _)).trans
  rw [←mul_sum,sum_boole,Nat.card_multiples,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast Nat.div_mul_le_self N (p^(s+1))

#print axioms Law.cycle_gap
#print axioms Law.cycle_approx
#print axioms Law.cycle_error
end MO491174

end
end

/-! ## Weights -/
section
open Finset Filter
open scoped Topology ComplexConjugate Classical
noncomputable section
namespace MO491174

def short (u c : ℕ → ℂ) (H r n : ℕ) :=
  (∑ j ∈ range H, block u j r * block c j n) / (H:ℂ)
def wt (u c : ℕ → ℂ) (K H r n : ℕ) :=
  block c K n * short u c H r (n+K) * conj (short u c H r n)

variable {p a : ℕ} {u b c g : ℕ → ℂ}

theorem short_le (hu : ∀ n, 0 < n → ‖u n‖ = 1) (hc : ∀ n, 0 < n → ‖c n‖ ≤ 1)
    (H r n : ℕ) : ‖short u c H r n‖ ≤ 1 := by
  by_cases h : H = 0
  · simp [short,h]
  rw [short,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ) < H),one_mul]
  apply (norm_sum_le _ _).trans
  have h1 (i : ℕ) (_ : i ∈ range H) : ‖block u i r * block c i n‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (block_bound hc i n)).trans
      (block_bound (fun n hn => (hu n hn).le) i r)
  simpa using sum_le_sum h1

theorem wt_le (hu : ∀ n, 0 < n → ‖u n‖ = 1) (hc : ∀ n, 0 < n → ‖c n‖ ≤ 1)
    (K H r n : ℕ) : ‖wt u c K H r n‖ ≤ 1 := by
  rw [wt,norm_mul,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (by positivity) (short_le hu hc _ _ _)).trans
    ((mul_le_of_le_one_right (by positivity) (short_le hu hc _ _ _)).trans (block_bound hc _ _))

theorem wt_period {T : ℕ} (hg : Function.Periodic g T) (u : ℕ → ℂ) (K H r : ℕ) :
    Function.Periodic (fun y => wt u g K H r (y*K+r)) T := by
  have he (j n : ℕ) : block g j (n+K*T) = block g j n := by
    apply prod_congr rfl
    intro i _
    rw [show n+K*T+i+1 = n+i+1+K*T by ring]
    exact hg.nat_mul K _
  have hs (n : ℕ) : short u g H r (n+K*T) = short u g H r n := by simp only [short,he]
  intro y
  simp only [wt,show (y+T)*K+r = y*K+r+K*T by ring,
    show y*K+r+K*T+K = y*K+r+K+K*T by ring,hs,he]

theorem block_split (h : ∀ n, 0 < n → b n = u n*c n) (j n : ℕ) :
    block b j n = block u j n * block c j n := by
  unfold block
  rw [←prod_mul_distrib]
  exact prod_congr rfl fun i _ => h _ (by omega)

theorem split_product (h : Law p a u) (hm : CM b) (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    (hs : ∀ n, 0 < n → b n = u n*c n) {H k r : ℕ} (hk : a ≤ k)
    (hg : Good (p^(k-a+1)) H r) (y : ℕ) :
    fiberProduct (win (factorialPhase b) H) (p^k) r y =
      cycle u (p^k) r y * wt u c (p^k) H r (y*p^k+r) := by
  have fact (n i : ℕ) : factorialPhase b (n+i) = factorialPhase b n * block b i n := by
    rw [factorialPhase,factorialPhase,←Nat.factorial_mul_ascFactorial,
      hm _ _ (Nat.factorial_pos _) (Nat.ascFactorial_pos _ _),asc_block hm hu]
  have sh (t : ℕ) : win (factorialPhase b) H (t*p^k+r) =
      factorialPhase b (t*p^k+r) * short u c H r (t*p^k+r) := by
    rw [win,short,←mul_div_assoc,mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [fact,block_split hs,h.good hk hg t i (mem_range.mp hi).le]
  have sh' : win (factorialPhase b) H (y*p^k+r+p^k) =
      factorialPhase b (y*p^k+r+p^k) * short u c H r (y*p^k+r+p^k) := by
    rw [show y*p^k+r+p^k = (y+1)*p^k+r by ring,sh]
  have e : factorialPhase b (y*p^k+r) * conj (factorialPhase b (y*p^k+r)) = 1 := by
    simp [Complex.mul_conj',factorialPhase,hu _ (Nat.factorial_pos _)]
  rw [fiberProduct,sh',sh,map_mul,fact (y*p^k+r) (p^k),block_split hs]
  unfold cycle wt
  linear_combination (norm := ring)
    block u (p^k) (y*p^k+r) * block c (p^k) (y*p^k+r) *
    short u c H r (y*p^k+r+p^k) * conj (short u c H r (y*p^k+r)) * e

def err (c g : ℕ → ℂ) (L n : ℕ) := ∑ i ∈ range L, ‖c (n+i+1)-g (n+i+1)‖

theorem wt_error (hu : ∀ n, 0 < n → ‖u n‖ = 1) (hc : ∀ n, 0 < n → ‖c n‖ ≤ 1)
    (hg : ∀ n, ‖g n‖ ≤ 1) (K H r n : ℕ) (hH : 0 < H) :
    ‖wt u c K H r n - wt u g K H r n‖ ≤
      err c g K n + err c g H (n+K) + err c g H n := by
  have sh (i : ℕ) : ‖short u c H r i - short u g H r i‖ ≤ err c g H i := by
    rw [short,short,←sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ)<H),
      ←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    have hb (j : ℕ) (hj : j ∈ range H) :
        ‖block u j r * block c j i - block u j r * block g j i‖ ≤ err c g H i := by
      rw [←mul_sub,norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (block_bound (fun t ht => (hu t ht).le) j r)).trans
      exact (block_error hc hg j i).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hj).le) (fun _ _ _ => norm_nonneg _))
    simpa [mul_comm] using sum_le_sum hb
  have hg' : ∀ i, 0 < i → ‖g i‖ ≤ 1 := fun i _ => hg i
  unfold wt
  apply (mul_error (by rw [RCLike.norm_conj]; exact short_le hu hc _ _ _) (by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (short_le hu hg' _ _ _)).trans (block_bound hg' _ _))).trans
  rw [←map_sub,RCLike.norm_conj]
  exact add_le_add ((mul_error (short_le hu hc _ _ _) (block_bound hg' _ _)).trans
    (add_le_add (block_error hc hg _ _) (sh _))) (sh _)

#print axioms wt_period
#print axioms split_product
#print axioms wt_error
end MO491174

end
end

/-! ## Characters -/
section
open Filter Finset
open scoped Topology ComplexConjugate Classical
noncomputable section
namespace MO491174

theorem fit_transfer {m l : ℕ} {b c : ℕ → ℂ} {χ : DirichletCharacter ℂ m}
    (hs : Summable (exceptions b χ)) (ψ : DirichletCharacter ℂ l)
    (h : ∀ p : ℕ, p.Prime → b p = χ p → c p = ψ p) :
    Summable (exceptions c ψ) := by
  apply Summable.of_nonneg_of_le _ _ hs
  · intro p
    unfold exceptions
    split <;> positivity
  intro p
  unfold exceptions
  split
  · next hx =>
      rw [ite_eq_left (show p.Prime ∧ b p ≠ χ p from ⟨hx.1,fun e => hx.2 (h p hx.1 e)⟩)]
  · split <;> positivity

theorem primitive_fit {m : ℕ} [NeZero m] {b : ℕ → ℂ} (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    {χ : DirichletCharacter ℂ m} (hs : Summable (exceptions b χ)) :
    Summable (exceptions b χ.primitiveCharacter) := by
  apply fit_transfer hs
  intro p hp e
  have h : IsUnit (p : ZMod m) := by
    by_contra hn
    have h0 : b p ≠ 0 := norm_pos_iff.mp (by rw [hu p hp.pos]; norm_num)
    exact h0 (e.trans (χ.map_nonunit hn))
  have he := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter
    χ.conductor_dvd_level h.unit
  rw [χ.changeLevel_primitiveCharacter] at he
  apply e.trans
  simpa [ZMod.cast_natCast χ.conductor_dvd_level] using he

variable {p a m : ℕ}

def leftChar (h : (p^a).Coprime m) (χ : DirichletCharacter ℂ (p^a*m)) :
    DirichletCharacter ℂ (p^a) where
  toFun x := χ ((ZMod.chineseRemainder h).symm (x,1))
  map_one' := by rw [show ((1:ZMod (p^a)),(1:ZMod m)) = 1 from rfl,map_one,map_one]
  map_mul' x y := by
    rw [show (x*y,(1:ZMod m)) = (x,1)*(y,1) by simp,map_mul,map_mul]
  map_nonunit' x hx := by
    apply χ.map_nonunit
    intro e
    apply hx
    have he := e.map ((RingHom.fst (ZMod (p^a)) (ZMod m)).comp (ZMod.chineseRemainder h).toRingHom)
    simpa using he

def rightChar (h : (p^a).Coprime m) (χ : DirichletCharacter ℂ (p^a*m)) :
    DirichletCharacter ℂ m where
  toFun x := χ ((ZMod.chineseRemainder h).symm (1,x))
  map_one' := by rw [show ((1:ZMod (p^a)),(1:ZMod m)) = 1 from rfl,map_one,map_one]
  map_mul' x y := by
    rw [show ((1:ZMod (p^a)),x*y) = (1,x)*(1,y) by simp,map_mul,map_mul]
  map_nonunit' x hx := by
    apply χ.map_nonunit
    intro e
    apply hx
    have he := e.map ((RingHom.snd (ZMod (p^a)) (ZMod m)).comp (ZMod.chineseRemainder h).toRingHom)
    simpa using he

theorem split_char (h : (p^a).Coprime m) (χ : DirichletCharacter ℂ (p^a*m)) (n : ℕ) :
    χ n = leftChar h χ n * rightChar h χ n := by
  change χ _ = χ ((ZMod.chineseRemainder h).symm (n,1)) *
    χ ((ZMod.chineseRemainder h).symm (1,n))
  rw [←map_mul,←map_mul]
  congr 1
  apply (ZMod.chineseRemainder h).injective
  apply Prod.ext <;> simp

def loc (z : ℂ) (ψ : DirichletCharacter ℂ (p^a)) (n : ℕ) : ℂ :=
  z^(n.factorization p) * ψ (ordCompl[p] n : ℕ)

theorem loc_cm (z : ℂ) (ψ : DirichletCharacter ℂ (p^a)) : CM (loc z ψ) := by
  intro i j hi hj
  unfold loc
  rw [Nat.ordCompl_mul i j p,Nat.cast_mul,map_mul,Nat.factorization_mul hi.ne' hj.ne',add_apply,pow_add]
  ring

theorem loc_unit (hp : p.Prime) {z : ℂ} (hz : ‖z‖ = 1) (ψ : DirichletCharacter ℂ (p^a))
    (n : ℕ) (hn : 0 < n) : ‖loc z ψ n‖ = 1 := by
  have : NeZero (p^a) := ⟨(pow_pos hp.pos a).ne'⟩
  rw [loc,norm_mul,norm_pow,hz,one_pow,one_mul]
  have hu := (ZMod.isUnit_iff_coprime (ordCompl[p] n) (p^a)).mpr
    ((Nat.coprime_ordCompl hp hn.ne').symm.pow_right _)
  exact ψ.unit_norm_eq_one hu.unit

theorem loc_at (hp : p.Prime) (z : ℂ) (ψ : DirichletCharacter ℂ (p^a)) :
    loc z ψ p = z := by
  simp [loc,hp.factorization_self,Nat.div_self hp.pos]

theorem loc_off (z : ℂ) (ψ : DirichletCharacter ℂ (p^a)) {n : ℕ} (hn : ¬p ∣ n) :
    loc z ψ n = ψ n := by
  simp [loc,Nat.factorization_eq_zero_of_not_dvd hn]

theorem loc_stable (ha : 0 < a) (z : ℂ) (ψ : DirichletCharacter ℂ (p^a))
    (n t : ℕ) (hn : ¬p ∣ n) : loc z ψ (n+p^a*t) = loc z ψ n := by
  have h : ¬p ∣ n+p^a*t := by
    intro h
    apply hn
    have e := dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') t
    simpa using Nat.dvd_sub h e
  rw [loc_off z ψ h,loc_off z ψ hn,Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_self,zero_mul,add_zero]

#print axioms primitive_fit
#print axioms split_char
#print axioms loc_cm
#print axioms loc_unit
#print axioms loc_at
#print axioms loc_stable
end MO491174

end
end

/-! ## Jump -/
section
open Filter Finset DirichletCharacter
open scoped Topology ComplexConjugate Classical
noncomputable section
namespace MO491174

theorem primitive_jump {p a m : ℕ} (hp : p.Prime) (ha : 0 < a) (hm : 0 < m)
    (hpm : (p^a).Coprime m) (χ : DirichletCharacter ℂ (p^a*m)) (hχ : χ.IsPrimitive) :
    ∃ w : ℕ, 0 < w ∧ p^(a-1) ∣ w ∧ ¬p ∣ w+1 ∧ leftChar hpm χ (w+1 : ℕ) ≠ 1 := by
  let d := p^(a-1)*m
  let M := p^a*m
  have hp' := hp.pos
  have hd : 0 < d := by unfold d; positivity
  have hM : 0 < M := by unfold M; positivity
  let : NeZero (p^a*m) := ⟨hM.ne'⟩
  have he : M = d*p := by
    unfold M d
    rw [mul_right_comm,←pow_succ,Nat.sub_add_cancel ha]
  have hdM : d ∣ p^a*m := ⟨p,he⟩
  have hlt : d < M := by rw [he]; nlinarith [hp.one_lt]
  have hbad : ¬ (ZMod.unitsMap hdM).ker ≤ χ.toUnitHom.ker := by
    intro hk
    have hmem := (factorsThrough_iff_ker_unitsMap hdM).mpr hk
    have hle := Nat.le_of_dvd hd (χ.conductor_dvd_of_mem_conductorSet hmem)
    change χ.conductor = p^a*m at hχ
    rw [hχ] at hle
    exact (not_lt.mpr hle) hlt
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hbad
  change (ZMod.unitsMap hdM) x = 1 at hx
  change χ.toUnitHom x ≠ 1 at hx'
  let v := (x : ZMod (p^a*m)).val
  have hv : (v : ZMod (p^a*m)) = x := ZMod.natCast_zmod_val _
  have hvu : IsUnit (v : ZMod (p^a*m)) := hv.symm ▸ x.isUnit
  have hvp : ¬p ∣ v := by
    intro hvd
    have hc := (ZMod.isUnit_iff_coprime v (p^a*m)).mp hvu
    exact (hp.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') m))) hvd
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by intro e; simp [e] at hvp)
  have hv1 : (v : ZMod d) = 1 := by
    have h := congrArg (fun u : (ZMod d)ˣ => (u : ZMod d)) hx
    change ZMod.cast (↑x : ZMod (p^a*m)) = (1 : ZMod d) at h
    rw [←hv,ZMod.cast_natCast hdM] at h
    exact h
  have hne : χ v ≠ 1 := by
    intro h
    apply hx'
    apply Units.ext
    rw [MulChar.coe_toUnitHom,Units.val_one,←hv]
    exact h
  let w := v-1
  have ew : w+1 = v := Nat.sub_add_cancel hv0
  have hdw : d ∣ w := by
    apply (ZMod.natCast_eq_zero_iff w d).mp
    rw [←ew,Nat.cast_add,Nat.cast_one] at hv1
    exact add_right_cancel (hv1.trans (zero_add _).symm)
  have hwn : 0 < w := Nat.pos_of_ne_zero (by
    intro h
    apply hne
    rw [←ew,h,zero_add,Nat.cast_one,map_one])
  refine ⟨w,hwn,dvd_trans (dvd_mul_right _ _) hdw,by rwa [ew],?_⟩
  have hright : (v : ZMod m) = 1 := by
    have he0 := (ZMod.natCast_eq_zero_iff w m).mpr (dvd_trans (dvd_mul_left _ _) hdw)
    rw [←ew,Nat.cast_add,he0,zero_add,Nat.cast_one]
  rw [ew]
  intro e
  apply hne
  rw [split_char hpm χ v,e,hright,map_one,mul_one]

theorem nontrivial_prime {b : ℕ → ℂ} (hm : CM b) (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    (hn : ∃ n : ℕ, 0 < n ∧ b n ≠ 1) : ∃ p : ℕ, p.Prime ∧ b p ≠ 1 := by
  by_contra! he
  obtain ⟨n,hp,hne⟩ := hn
  apply hne
  clear hne
  induction n using Nat.recOnMul with
  | zero => omega
  | one =>
    have e := hm 1 1 one_pos one_pos
    have h : b 1 ≠ 0 := norm_pos_iff.mp (by rw [hu _ one_pos]; norm_num)
    exact mul_left_cancel₀ h (by simpa using e.symm)
  | prime p h => exact he p h
  | mul i j hi hj =>
    have hip : 0 < i := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
    have hjp : 0 < j := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
    rw [hm i j hip hjp,hi hip,hj hjp,mul_one]

#print axioms primitive_jump
#print axioms nontrivial_prime
end MO491174

end
end

/-! ## Split -/
section
open Filter Finset DirichletCharacter
open scoped Topology ComplexConjugate Classical
noncomputable section
namespace MO491174

def HasSplit (b : ℕ → ℂ) : Prop :=
  ∃ (p a : ℕ) (u c : ℕ → ℂ), Law p a u ∧
    (∀ n, 0 < n → b n = u n * c n) ∧ (∀ n, 0 < n → ‖c n‖ = 1) ∧ Away p c

variable {p a m q : ℕ} {b u : ℕ → ℂ}

theorem finish_split (hm : CM b) (hu : ∀ i, 0 < i → ‖b i‖ = 1)
    (h : Law p a u) (hm' : 0 < m) (hpm : p.Coprime m) (χ : DirichletCharacter ℂ m)
    (he : b p = u p * χ p) {ψ : DirichletCharacter ℂ q}
    (hs : Summable (exceptions b ψ))
    (ha : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → b ℓ = ψ ℓ → b ℓ = u ℓ * χ ℓ) : HasSplit b := by
  let c := fun n => b n / u n
  have hne (i : ℕ) (hi : 0 < i) : u i ≠ 0 :=
    norm_pos_iff.mp (by rw [h.unit i hi]; norm_num)
  have hcm : CM c := by
    intro i j hi hj
    simp only [c,hm i j hi hj,h.cm i j hi hj,mul_div_mul_comm]
  have hcu (i : ℕ) (hi : 0 < i) : ‖c i‖ = 1 := by
    simp [c,norm_div,hu i hi,h.unit i hi]
  have hep : c p = χ p := by
    rw [show c p = b p / u p from rfl,he,mul_div_cancel_left₀ _ (hne p h.prime.pos)]
  have hsc : Summable (exceptions c χ) := by
    apply fit_transfer hs
    intro ℓ hℓ hfit
    by_cases e : ℓ = p
    · exact e.symm ▸ hep
    unfold c
    rw [ha ℓ hℓ e hfit,mul_div_cancel_left₀ _ (hne ℓ hℓ.pos)]
  exact ⟨p,a,u,c,h,fun n hn => (mul_div_cancel₀ _ (hne n hn)).symm,
    hcu,away_sparse h.prime χ hm' hpm hcm hcu hep hsc⟩

theorem split_trivial (hm : CM b) (hu : ∀ i, 0 < i → ‖b i‖ = 1)
    (hn : ∃ n : ℕ, 0 < n ∧ b n ≠ 1) (χ : DirichletCharacter ℂ 1)
    (hs : Summable (exceptions b χ)) : HasSplit b := by
  obtain ⟨p,hp,hneq⟩ := nontrivial_prime hm hu hn
  let ψ : DirichletCharacter ℂ (p^1) := 1
  let u := loc (b p) ψ
  have he : u p = b p := loc_at hp _ ψ
  have h : Law p 1 u := by
    refine ⟨hp,one_pos,loc_cm _ _,loc_unit hp (hu p hp.pos) _,loc_stable one_pos _ _,?_⟩
    refine ⟨p-1,by have := hp.one_lt; omega,by simp,?_⟩
    rw [Nat.sub_add_cancel hp.pos,he]
    exact hneq
  have h1 : χ p = 1 := by
    rw [level_one χ,MulChar.one_apply ((ZMod.isUnit_iff_coprime p 1).mpr (by simp))]
  apply finish_split hm hu h one_pos (by simp) χ (by rw [he,h1,mul_one]) hs
  intro ℓ hℓ hne hfit
  have hnd : ¬p ∣ ℓ := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd).symm
  have he' : u ℓ = 1 := by
    unfold u
    rw [loc_off _ _ hnd]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime ℓ (p^1)).mpr
      ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right _))
  rw [he',one_mul,hfit]

theorem split_prime_power (hm : CM b) (hu : ∀ i, 0 < i → ‖b i‖ = 1)
    (hp : p.Prime) (ha : 0 < a) (hm' : 0 < m) (hpm : p.Coprime m)
    (χ : DirichletCharacter ℂ (p^a*m)) (hχ : χ.IsPrimitive)
    (hs : Summable (exceptions b χ)) : HasSplit b := by
  let : NeZero m := ⟨hm'.ne'⟩
  let ψ := leftChar (hpm.pow_left a) χ
  let ξ := rightChar (hpm.pow_left a) χ
  let z := b p / ξ p
  have hξ : ‖ξ p‖ = 1 := ξ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime p m).mpr hpm).unit
  have hz : ‖z‖ = 1 := by simp [z,norm_div,hu p hp.pos,hξ]
  let u := loc z ψ
  have h : Law p a u := by
    refine ⟨hp,ha,loc_cm _ _,loc_unit hp hz _,loc_stable ha _ _,?_⟩
    obtain ⟨w,hw,hd,hn,hjump⟩ := primitive_jump hp ha hm' (hpm.pow_left a) χ hχ
    refine ⟨w,hw,hd,?_⟩
    unfold u
    rw [loc_off _ _ hn]
    exact hjump
  have he : b p = u p * ξ p := by
    unfold u
    rw [loc_at hp z ψ]
    exact (div_mul_cancel₀ _ (norm_pos_iff.mp (by rw [hξ]; norm_num : 0 < ‖ξ p‖))).symm
  apply finish_split hm hu h hm' hpm ξ he hs
  intro ℓ hℓ hne hfit
  have hnd : ¬p ∣ ℓ := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd).symm
  unfold u
  rw [loc_off _ _ hnd,hfit]
  exact split_char (hpm.pow_left a) χ ℓ

theorem split_primitive (hm : CM b) (hu : ∀ i, 0 < i → ‖b i‖ = 1)
    (hn : ∃ n : ℕ, 0 < n ∧ b n ≠ 1)
    (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hs : Summable (exceptions b χ)) : HasSplit b := by
  by_cases hq1 : q = 1
  · subst q
    exact split_trivial hm hu hn χ hs
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hq1
  let a := q.factorization p
  let m := ordCompl[p] q
  have he : p^a*m = q := Nat.ordProj_mul_ordCompl_eq_self q p
  have hall : ∀ (d : ℕ), p^a*m = d → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
      Summable (exceptions b χ) → HasSplit b := by
    rintro _ rfl ψ hψ hsp
    exact split_prime_power hm hu hp (hp.factorization_pos_of_dvd hq.ne' hpd)
      (Nat.ordCompl_pos p hq.ne') (Nat.coprime_ordCompl hp hq.ne') ψ hψ hsp
  exact hall q he χ hχ hs

theorem split_sparse (hm : CM b) (hu : ∀ i, 0 < i → ‖b i‖ = 1)
    (hn : ∃ n : ℕ, 0 < n ∧ b n ≠ 1) (hs : SparseCharacter b) : HasSplit b := by
  obtain ⟨m,hm',χ,hχ⟩ := hs
  let : NeZero m := ⟨hm'.ne'⟩
  exact split_primitive hm hu hn (Nat.pos_of_ne_zero χ.conductor_ne_zero)
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive (primitive_fit hu hχ)

#print axioms finish_split
#print axioms split_trivial
#print axioms split_prime_power
#print axioms split_primitive
#print axioms split_sparse
end MO491174

end
end

/-! ## Compose -/
section
open Finset Filter MO491174Elliott437
open scoped Topology ComplexConjugate Classical
noncomputable section
namespace MO491174

theorem err_av {c g : ℕ → ℂ} {δ : ℝ}
    (he : ∀ N : ℕ, (∑ n ∈ range N, ‖c (n+1)-g (n+1)‖) ≤ N * δ)
    {K : ℕ} (hk : 0 < K) (j L : ℕ) :
    ∀ᶠ N : ℕ in atTop, av (fun y => err c g L (y*K+j)) N ≤ L * (2*K*δ) := by
  induction L with
  | zero => simp [err,av]
  | succ L ih =>
    filter_upwards [ih,sum_error_progression he hk (j+L)] with N hn hn'
    simp only [av,err,sum_range_succ,sum_add_distrib,add_div,Nat.cast_succ,add_mul,one_mul,
      Nat.add_assoc] at hn hn' ⊢
    exact add_le_add hn hn'

theorem weight_approx {p : ℕ} {c u : ℕ → ℂ} (hu : ∀ n, 0 < n → ‖u n‖ = 1)
    (hc : ∀ n, 0 < n → ‖c n‖ = 1) (ha : Away p c)
    {K H : ℕ} (hK : 0 < K) (hH : 0 < H) (r : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ (T : ℕ) (_ : NeZero T) (g : ZMod T → ℂ), p.Coprime T ∧
      (∀ i, ‖g i‖ ≤ 1) ∧ ∀ᶠ N : ℕ in atTop, av (fun y => ‖wt u c K H r (y*K+r) - g y‖) N ≤ η := by
  let δ := η / (((K:ℝ)+2*H)*(2*K))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨T,g,ht,hpt,hper,hg,he'⟩ := ha δ hd
  let : NeZero T := ⟨ht.ne'⟩
  refine ⟨T,inferInstance,fun i => wt u g K H r (i.val*K+r),hpt,
    fun _ => wt_le hu (fun i _ => hg i) _ _ _ _,?_⟩
  filter_upwards [err_av he' hK r K,err_av he' hK (r+K) H,err_av he' hK r H]
    with N h1 h2 h3
  have h4 (y : ℕ) : wt u g K H r ((y : ZMod T).val*K+r) = wt u g K H r (y*K+r) :=
    from_periodic ht (wt_period hper u K H r) y
  simp_rw [h4]
  have hb := av_le (fun y => wt_error hu (fun i hi => (hc i hi).le) hg K H r (y*K+r) hH) N
  apply hb.trans
  simp only [av,sum_add_distrib,add_div, Nat.add_assoc] at h1 h2 h3 ⊢
  have e : ((K:ℝ)+2*H)*(2*K)*δ = η := by unfold δ; field_simp
  linarith

theorem zsum {m : ℕ} [NeZero m] (f : ℕ → ℂ) :
    (∑ i : ZMod m, f i.val) = ∑ j ∈ range m, f j := by
  refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt) ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ he
    simpa using congrArg (fun z : ℕ => (z : ZMod m)) he
  · intro j hj
    exact ⟨j,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hj)]⟩

theorem factors_of_split {p a : ℕ} {u b c : ℕ → ℂ} (h : Law p a u)
    (hm : CM b) (hu : ∀ n, 0 < n → ‖b n‖ = 1)
    (hs : ∀ n, 0 < n → b n = u n*c n) (hc : ∀ n, 0 < n → ‖c n‖ = 1)
    (ha : Away p c) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ H : ℕ, 0 < H → ∀ᶠ k : ℕ in atTop,
        ∀ r ∈ range (p^k), Good (p^(k-a+1)) H r →
          PeriodicFactors (fiberProduct (win (factorialPhase b) H) (p^k) r) ρ := by
  obtain ⟨d,ρ,hd,hρ,hρ',hrho⟩ := h.cycle_gap
  refine ⟨ρ,hρ,hρ',?_⟩
  intro H hH
  filter_upwards [eventually_ge_atTop a] with k hk r hr hg η he
  have hK := pow_pos h.prime.pos k
  have hk' := h.pos.trans_le hk
  have hr' := mem_range.mp hr
  obtain ⟨T,hT,g,hpt,hg',hw⟩ := weight_approx h.unit hc ha hK hH r (half_pos he)
  have ht : Tendsto (fun s : ℕ => 2 / (↑(p^(s+1) : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      ((tendsto_pow_atTop_atTop_of_one_lt h.prime.one_lt).comp (tendsto_add_atTop_nat 1)))
  obtain ⟨s,hsmall⟩ := (ht.eventually_le_const (half_pos he)).exists
  let D := max d (s+a)
  let : NeZero (p^D) := ⟨(pow_pos h.prime.pos _).ne'⟩
  let : NeZero T := hT
  refine ⟨p^D,T,inferInstance,hT,hpt.pow_left D,fun i => cycle u (p^k) r i.val,g,
    fun _ => h.cycle_norm _ _ _,hg',?_,?_⟩
  · rw [zsum]
    exact hrho k r hk' hr' D (le_max_left _ _)
  filter_upwards [hw,eventually_gt_atTop 0] with N hw' hN
  have hside := (h.cycle_error hk' hr' s D (le_max_right _ _) N hN).trans hsmall
  simp_rw [split_product h hm hu hs hk hg,ZMod.val_natCast]
  have hb := av_le (fun y => mul_error (x := cycle u (p^k) r y) (w := g y)
    (wt_le h.unit (fun i hi => (hc i hi).le) (p^k) H r (y*p^k+r))
    (h.cycle_norm (p^k) r (y%p^D)).le) N
  apply hb.trans
  simp only [av,sum_add_distrib,add_div] at hside hw' ⊢
  exact (add_le_add hside hw').trans_eq (add_halves η)

def SplitInput : Prop :=
  ∀ b : ℕ → ℂ, CM b → (∀ n, 0 < n → ‖b n‖ = 1) →
    (∃ n : ℕ, 0 < n ∧ b n ≠ 1) → SparseCharacter b →
    ∃ (p a : ℕ) (u c : ℕ → ℂ), Law p a u ∧
      (∀ n, 0 < n → b n = u n * c n) ∧ (∀ n, 0 < n → ‖c n‖ = 1) ∧ Away p c

theorem factor_of_split (hi : SplitInput) : FactorInput := by
  intro b hm hu _ hn hs
  obtain ⟨p,a,u,c,h,he,hc,ha⟩ := hi b hm hu hn hs
  exact ⟨p,a,h.prime,h.pos,factors_of_split h hm hu he hc ha⟩

#print axioms weight_approx
#print axioms factors_of_split
#print axioms factor_of_split
end MO491174

end
end

/-! ## SparseClosed -/
section
open MO491174Elliott437
namespace MO491174

theorem split_proved : SplitInput := by
  intro b hm hu hn hs
  exact split_sparse hm hu hn hs

theorem factors_proved : FactorInput := factor_of_split split_proved

theorem local_proved : LocalInput := local_of_factors factors_proved

theorem sparse_proved : SparseInput := sparse_from_local local_proved

theorem via_external (ordinary : RegisteredOrdinary) (ext : GapAfterGRH) :
    OMA.S_mo_491174.MainTarget ∧ OMA.R_mo_491174_R1.H2 :=
  targets_of_factors ordinary ext factors_proved

theorem via_arch14 (ordinary : RegisteredOrdinary) (ext : Arch14) :
    OMA.S_mo_491174.MainTarget ∧ OMA.R_mo_491174_R1.H2 :=
  targets_arch ordinary ext factors_proved

#check factors_proved
#check sparse_proved
#check via_external
#check via_arch14
#print axioms split_proved
#print axioms factors_proved
#print axioms local_proved
#print axioms sparse_proved
#print axioms via_external
#print axioms via_arch14
end MO491174

end
