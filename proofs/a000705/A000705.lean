/-
A000705. Conditional proof from the complex four exponentials statement.
Based on https://github.com/lefttosolve2/open-math-agents (Apache-2.0).
Adaptations: narrowed imports, omitted the unproved task declaration, inlined
its statement in the reduction, renamed the H1 theorem and added the proof of
H2 and the final composition. The divisor-count lemma is re-proved by a bijection. See LICENSE.txt and the accompanying notes.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination



/-!
# A000705: ratios of consecutive superior highly composite numbers

Source: https://oeis.org/A000705
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

Ramanujan asserted (listed in A000705) that the ratio of consecutive superior highly composite
numbers is always prime; the argument depends on an unproved transcendence statement.

Conventions:
* `n ≥ 1` is superior highly composite if for some `ε > 0`, `d(n)/n^ε ≥ d(k)/k^ε` for every
  `k ≥ 1`, where `d` is the number of divisors (Ramanujan's definition, as in A002201).
* Consecutive: `m < n` both superior highly composite with none strictly between. The ratio is
  prime means `n = p m` for a prime `p`.
-/

namespace OMA.S_oeis_a000705

/-- Superior highly composite numbers. -/
def IsSHC (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 ≤ k →
    (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ ε

end OMA.S_oeis_a000705

-- Adapted from Left to Solve, reductions/oeis-a000705.R1.lean, @Gallium71.

namespace OMA.R_oeis_a000705_R1

/-- Adjacent supported points with increasing horizontal coordinates share a support line. -/
theorem adjacent_common_support (A B : ℕ → ℝ)
    (hB : ∀ i j : ℕ, 1 ≤ i → i < j → B i < B j)
    {m n : ℕ} (hmpos : 1 ≤ m) (hnpos : 1 ≤ n) (hmn : m < n)
    (hm : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      A k - α * B k ≤ A m - α * B m)
    (hn : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      A k - β * B k ≤ A n - β * B n)
    (hnext : ∀ j : ℕ, m < j → j < n →
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        A k - t * B k ≤ A j - t * B j)) :
    ∃ t : ℝ, 0 < t ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A m - t * B m) ∧
      (∀ k : ℕ, 1 ≤ k → A k - t * B k ≤ A n - t * B n) := by
  classical
  obtain ⟨α, hαpos, hα⟩ := hm
  obtain ⟨β, hβpos, hβ⟩ := hn
  have hD : 0 < B n - B m := sub_pos.mpr (hB m n hmpos hmn)
  let t := (A n - A m) / (B n - B m)
  have hβt : β ≤ t := by
    apply (le_div_iff₀ hD).mpr
    have := hβ m hmpos
    nlinarith
  have htα : t ≤ α := by
    apply (div_le_iff₀ hD).mpr
    have := hα n hnpos
    nlinarith
  have htpos : 0 < t := lt_of_lt_of_le hβpos hβt
  have heq : A m - t * B m = A n - t * B n := by
    have hx : t * (B n - B m) = A n - A m :=
      div_mul_cancel₀ _ (ne_of_gt hD)
    nlinarith
  have hleft (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
      A k - t * B k ≤ A m - t * B m := by
    have hBk : B k ≤ B m := by
      rcases lt_or_eq_of_le hkm with hlt | rfl
      · exact le_of_lt (hB k m hk hlt)
      · exact le_rfl
    have := hα k hk
    nlinarith [mul_nonneg (sub_nonneg.mpr htα) (sub_nonneg.mpr hBk)]
  have hright (k : ℕ) (hnk : n ≤ k) :
      A k - t * B k ≤ A n - t * B n := by
    have hBk : B n ≤ B k := by
      rcases lt_or_eq_of_le hnk with hlt | rfl
      · exact le_of_lt (hB n k hnpos hlt)
      · exact le_rfl
    have := hβ k (hnpos.trans hnk)
    nlinarith [mul_nonneg (sub_nonneg.mpr hβt) (sub_nonneg.mpr hBk)]
  obtain ⟨j, hj, hmax⟩ := (Finset.Icc 1 n).exists_max_image
    (fun k => A k - t * B k) ⟨n, Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩⟩
  have hjpos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hnj := hmax n (Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩)
  have hjmax (k : ℕ) (hk : 1 ≤ k) :
      A k - t * B k ≤ A j - t * B j := by
    by_cases hkn : k ≤ n
    · exact hmax k (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
    · exact (hright k (by omega)).trans hnj
  have hjm : A j - t * B j ≤ A m - t * B m := by
    by_cases h : j ≤ m
    · exact hleft j hjpos h
    · have hj_eq : j = n := by
        by_contra hne
        exact hnext j (by omega) (by omega) ⟨t, htpos, hjmax⟩
      simpa [hj_eq] using le_of_eq heq.symm
  refine ⟨t, htpos, ?_, ?_⟩
  · intro k hk
    exact (hjmax k hk).trans hjm
  · intro k hk
    exact ((hjmax k hk).trans hjm).trans (le_of_eq heq)

/-- Taking logarithms converts the divisor objective into an affine score. -/
theorem log_score_le_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ε : ℝ) :
    Real.log (m.divisors.card : ℝ) - ε * Real.log (m : ℝ) ≤
      Real.log (n.divisors.card : ℝ) - ε * Real.log (n : ℝ) ↔
    (m.divisors.card : ℝ) / (m : ℝ) ^ ε ≤
      (n.divisors.card : ℝ) / (n : ℝ) ^ ε := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmd : 0 < (m.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : m ≠ 0)))
  have hnd : 0 < (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega : n ≠ 0)))
  have hmp := Real.rpow_pos_of_pos hm0 ε
  have hnp := Real.rpow_pos_of_pos hn0 ε
  rw [← Real.log_le_log_iff (div_pos hmd hmp) (div_pos hnd hnp),
    Real.log_div (ne_of_gt hmd) (ne_of_gt hmp),
    Real.log_div (ne_of_gt hnd) (ne_of_gt hnp),
    Real.log_rpow hm0, Real.log_rpow hn0]

open OMA.S_oeis_a000705

/-- Consecutive SHC integers share a positive maximizing exponent. -/
theorem shc_common_exponent (m n : ℕ) (hm : IsSHC m) (hn : IsSHC n)
    (hmn : m < n) (hnext : ∀ k, m < k → k < n → ¬ IsSHC k) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
          (m.divisors.card : ℝ) / (m : ℝ) ^ ε) ∧
      (∀ k : ℕ, 1 ≤ k →
        (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
          (n.divisors.card : ℝ) / (n : ℝ) ^ ε) := by
  have hB (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
      Real.log (i : ℝ) < Real.log (j : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (show 0 < i by omega)) (by exact_mod_cast hij)
  have hm' : ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (k.divisors.card : ℝ) - α * Real.log (k : ℝ) ≤
        Real.log (m.divisors.card : ℝ) - α * Real.log (m : ℝ) := by
    obtain ⟨α, hα, hmax⟩ := hm.2
    exact ⟨α, hα, fun k hk => (log_score_le_iff hk hm.1 α).mpr (hmax k hk)⟩
  have hn' : ∃ β : ℝ, 0 < β ∧ ∀ k : ℕ, 1 ≤ k →
      Real.log (k.divisors.card : ℝ) - β * Real.log (k : ℝ) ≤
        Real.log (n.divisors.card : ℝ) - β * Real.log (n : ℝ) := by
    obtain ⟨β, hβ, hmax⟩ := hn.2
    exact ⟨β, hβ, fun k hk => (log_score_le_iff hk hn.1 β).mpr (hmax k hk)⟩
  have hnext' (j : ℕ) (hmj : m < j) (hjn : j < n) :
      ¬ (∃ t : ℝ, 0 < t ∧ ∀ k : ℕ, 1 ≤ k →
        Real.log (k.divisors.card : ℝ) - t * Real.log (k : ℝ) ≤
          Real.log (j.divisors.card : ℝ) - t * Real.log (j : ℝ)) := by
    rintro ⟨t, ht, hmax⟩
    apply hnext j hmj hjn
    have hj : 1 ≤ j := by omega
    exact ⟨hj, t, ht, fun k hk => (log_score_le_iff hk hj t).mp (hmax k hk)⟩
  obtain ⟨t, ht, hmt, hnt⟩ := adjacent_common_support
    (fun k => Real.log (k.divisors.card : ℝ)) (fun k => Real.log (k : ℝ))
    hB hm.1 hn.1 hmn hm' hn' hnext'
  exact ⟨t, ht, fun k hk => (log_score_le_iff hk hm.1 t).mp (hmt k hk),
    fun k hk => (log_score_le_iff hk hn.1 t).mp (hnt k hk)⟩

/-- The integer equation obtained by clearing a rational exponent is rigid. -/
theorem threshold_power_equation {p a r s : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hs : 0 < s)
    (h : p ^ r * a ^ s = (a + 1) ^ s) :
    p = 2 ∧ a = 1 ∧ r = s := by
  have hcop : Nat.Coprime a (a + 1) := by simp
  have had : a ^ s ∣ (a + 1) ^ s :=
    ⟨p ^ r, by simpa [Nat.mul_comm] using h.symm⟩
  have ha : a = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right s)
    dvd_rfl ((dvd_pow_self a (Nat.ne_of_gt hs)).trans had)
  have heq : p ^ r = 2 ^ s := by simpa [ha] using h
  have hpdiv : p ∣ 2 := hp.dvd_of_dvd_pow
    (heq ▸ dvd_pow_self p (Nat.ne_of_gt hr))
  have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hpdiv).resolve_left hp.ne_one
  refine ⟨hp2, ha, ?_⟩
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (hp2 ▸ heq)

/-- At a positive rational exponent the only threshold is p=2, a=1, epsilon=1. -/
theorem rational_threshold_unique {p a r s : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s)
    (h : (p : ℝ) ^ ((r : ℝ) / (s : ℝ)) = ((a : ℝ) + 1) / (a : ℝ)) :
    p = 2 ∧ a = 1 ∧ r = s := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hpow := congrArg (fun x : ℝ => x ^ s) h
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), div_mul_cancel₀ _ hs0,
    Real.rpow_natCast, div_pow] at hpow
  have hreal : (p : ℝ) ^ r * (a : ℝ) ^ s = ((a : ℝ) + 1) ^ s :=
    (eq_div_iff (pow_ne_zero s ha0)).mp hpow
  have hnat : p ^ r * a ^ s = (a + 1) ^ s := by exact_mod_cast hreal
  exact threshold_power_equation hp hr hs hnat

/-- Distinct primes cannot have simultaneous ties at a positive rational exponent. -/
theorem no_rational_threshold_collision {p q a b r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s)
    (hpa : (p : ℝ) ^ ((r : ℝ) / (s : ℝ)) = ((a : ℝ) + 1) / (a : ℝ)) :
    (q : ℝ) ^ ((r : ℝ) / (s : ℝ)) ≠ ((b : ℝ) + 1) / (b : ℝ) := by
  intro hqb
  have hp2 := (rational_threshold_unique hp ha hr hs hpa).1
  have hq2 := (rational_threshold_unique hq hb hr hs hqb).1
  exact hpq (hp2.trans hq2.symm)

/- Local prime factors classify two distinct global maximizers. -/
def H1 : Prop :=
∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m < n →
    ∀ ε : ℝ, 0 < ε →
    (∀ k : ℕ, 1 ≤ k →
      (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
        (m.divisors.card : ℝ) / (m : ℝ) ^ ε) →
    (∀ k : ℕ, 1 ≤ k →
      (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤
        (n.divisors.card : ℝ) / (n : ℝ) ^ ε) →
    (∃ p : ℕ, p.Prime ∧ n = p * m) ∨
      ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
        0 < a ∧ 0 < b ∧
        (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) ∧
        (q : ℝ) ^ ε = ((b : ℝ) + 1) / (b : ℝ)

/- Distinct primes cannot tie together; the rational case is proved above. -/
def H2 : Prop :=
∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
    0 < a → 0 < b → ∀ ε : ℝ, 0 < ε →
    (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →
    (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ)

theorem main : H1 → H2 → ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → (∀ k, m < k → k < n → ¬ IsSHC k) →
      ∃ p : ℕ, p.Prime ∧ n = p * m := by
  intro h1 h2 m n hm hn hmn hnext
  obtain ⟨ε, hε, hmε, hnε⟩ := shc_common_exponent m n hm hn hmn hnext
  rcases h1 m n hm.1 hn.1 hmn ε hε hmε hnε with hprime | hcollision
  · exact hprime
  · obtain ⟨p, q, a, b, hp, hq, hpq, ha, hb, hpa, hqb⟩ := hcollision
    exact False.elim (h2 p q a b hp hq hpq ha hb ε hε hpa hqb)

end OMA.R_oeis_a000705_R1


-- Left to Solve, proofs/oeis-a000705.R1.H1.lean, renamed theorem.

-- Proof of oeis-a000705.R1.H1
-- Local prime-exponent optimality for global maximizers of d(k) / k^ε
-- (Ramanujan's superior highly composite number characterization).
-- Credit: @DPS0340

open Finset

/-- Direct divisor bijection. This avoids any dependency on ArithmeticFunction. -/
private theorem coprime_divisor_count {m n : ℕ} (hmn : m.Coprime n) :
    (m*n).divisors.card = m.divisors.card * n.divisors.card := by
  rw [← Finset.card_product]
  symm
  have unique {x y u v : ℕ} (hx : x ∣ m) (hy : y ∣ n) (hu : u ∣ m) (hv : v ∣ n)
      (eq : x * y = u * v) : x ∣ u :=
    (hmn.of_dvd_left hx |>.of_dvd_right hv).dvd_of_dvd_mul_right
      (eq ▸ dvd_mul_right x y)
  refine Finset.card_bij (fun z _ => z.1 * z.2) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    obtain ⟨dx,m0⟩ := Nat.mem_divisors.mp hx
    obtain ⟨dy,n0⟩ := Nat.mem_divisors.mp hy
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul dx dy, Nat.mul_ne_zero m0 n0⟩
  · rintro ⟨x,y⟩ h ⟨u,v⟩ k eq
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp k
    obtain ⟨dx,m0⟩ := Nat.mem_divisors.mp hx
    have dy := (Nat.mem_divisors.mp hy).1
    have du := (Nat.mem_divisors.mp hu).1
    have dv := (Nat.mem_divisors.mp hv).1
    change x * y = u * v at eq
    have xu : x = u := Nat.dvd_antisymm (unique dx dy du dv eq) (unique du dv dx dy eq.symm)
    subst u
    have yv := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos dx (Nat.pos_of_ne_zero m0)) eq
    exact Prod.ext rfl yv
  · intro d hd
    obtain ⟨dd,h0⟩ := Nat.mem_divisors.mp hd
    have hz := mul_ne_zero_iff.mp h0
    refine ⟨(d.gcd m, d.gcd n), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hz.1⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hz.2⟩⟩, ?_⟩
    exact (hmn.gcd_mul d).symm.trans (Nat.gcd_eq_left dd)


theorem A000705.local_optimality : OMA.R_oeis_a000705_R1.H1 := by
  classical
  intro m n hm hn hmn ε hε hmax_m hmax_n
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have succ_pos_real (k : ℕ) : (0 : ℝ) < (k : ℝ) + 1 := by
    exact_mod_cast (show 0 < k + 1 by omega)
  -- For any x ≥ 1 and prime p with e = x.factorization p:
  -- d(p * x) / (p * x)^ε ≤ d(x) / x^ε gives (e + 2) / (e + 1) ≤ p^ε
  -- and if 1 ≤ e, d(x / p) / (x / p)^ε ≤ d(x) / x^ε gives p^ε ≤ (e + 1) / e.
  have hlocal : ∀ {x : ℕ} (hx : 1 ≤ x)
      (hmax : ∀ k : ℕ, 1 ≤ k → (k.divisors.card : ℝ) / (k : ℝ) ^ ε ≤ (x.divisors.card : ℝ) / (x : ℝ) ^ ε)
      {p : ℕ} (hp : p.Prime),
      let e := x.factorization p
      ((e : ℝ) + 2) / ((e : ℝ) + 1) ≤ (p : ℝ) ^ ε ∧
      (1 ≤ e → (p : ℝ) ^ ε ≤ ((e : ℝ) + 1) / (e : ℝ)) := by
    intro x hx hmax p hp
    have hx0 : x ≠ 0 := by omega
    let e := x.factorization p
    let y := x / p ^ e
    have hdvd : p ^ e ∣ x := Nat.ordProj_dvd x p
    have hxy : p ^ e * y = x := Nat.mul_div_cancel' hdvd
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hxy; exact hx0 hxy.symm
    have hndvd : ¬ p ∣ y := Nat.not_dvd_ordCompl hp hx0
    have hcop_pe : Nat.Coprime (p ^ e) y := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
    have hcop_pe1 : Nat.Coprime (p ^ (e + 1)) y := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (e + 1)
    have hdx : x.divisors.card = (e + 1) * y.divisors.card := by
      rw [← hxy, coprime_divisor_count hcop_pe, Nat.divisors_prime_pow hp, card_map, card_range]
    have hdy_pos : (0 : ℝ) < (y.divisors.card : ℝ) := by
      exact_mod_cast card_pos.mpr (Nat.nonempty_divisors.mpr hy0)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hpε_pos : (0 : ℝ) < (p : ℝ) ^ ε := Real.rpow_pos_of_pos hp_pos ε
    have hxε_pos : (0 : ℝ) < (x : ℝ) ^ ε := Real.rpow_pos_of_pos hx_pos ε
    constructor
    · -- Compare p * x with x
      have hpx_ge1 : 1 ≤ p * x := Nat.mul_pos hp.pos (by omega)
      have hpx_eq : p * x = p ^ (e + 1) * y := by rw [← hxy, pow_succ']; ring
      have hdpx : (p * x).divisors.card = (e + 2) * y.divisors.card := by
        rw [hpx_eq, coprime_divisor_count hcop_pe1, Nat.divisors_prime_pow hp, card_map, card_range]
      have hle := hmax (p * x) hpx_ge1
      rw [hdpx, hdx, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Real.mul_rpow hp_pos.le hx_pos.le] at hle
      have h1 : (((e + 2 : ℕ) : ℝ) * (y.divisors.card : ℝ)) / ((p : ℝ) ^ ε * (x : ℝ) ^ ε) ≤
          (((e + 1 : ℕ) : ℝ) * (y.divisors.card : ℝ)) / (x : ℝ) ^ ε := hle
      have h2 : ((e + 2 : ℕ) : ℝ) ≤ (p : ℝ) ^ ε * ((e + 1 : ℕ) : ℝ) := by
        apply le_of_mul_le_mul_right _ hdy_pos
        apply le_of_mul_le_mul_right _ hxε_pos
        rw [div_le_div_iff₀ (mul_pos hpε_pos hxε_pos) hxε_pos] at h1
        convert h1 using 1
        ring
      rw [div_le_iff₀ (succ_pos_real e)]
      push_cast at h2
      exact h2
    · -- Compare x / p with x when 1 ≤ e
      intro he1
      have hcop_em1 : Nat.Coprime (p ^ (e - 1)) y :=
        (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (e - 1)
      let x' := p ^ (e - 1) * y
      have hx'_mul : p * x' = x := by
        dsimp [x']
        rw [← hxy, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he1]
      have hx'_ge1 : 1 ≤ x' := Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pos_of_ne_zero hy0)
      have hx'_pos : (0 : ℝ) < (x' : ℝ) := by exact_mod_cast (show 0 < x' by omega)
      have hx'ε_pos : (0 : ℝ) < (x' : ℝ) ^ ε := Real.rpow_pos_of_pos hx'_pos ε
      have hdx' : x'.divisors.card = e * y.divisors.card := by
        dsimp [x']
        rw [coprime_divisor_count hcop_em1, Nat.divisors_prime_pow hp, card_map, card_range,
          Nat.sub_add_cancel he1]
      have hle := hmax x' hx'_ge1
      rw [hdx', hdx, ← hx'_mul] at hle
      rw [Nat.cast_mul e, Nat.cast_mul (e + 1), Nat.cast_mul p x',
        Real.mul_rpow hp_pos.le hx'_pos.le] at hle
      have h1 : ((e : ℝ) * (y.divisors.card : ℝ)) / (x' : ℝ) ^ ε ≤
          (((e + 1 : ℕ) : ℝ) * (y.divisors.card : ℝ)) / ((p : ℝ) ^ ε * (x' : ℝ) ^ ε) := hle
      have h2 : (p : ℝ) ^ ε * (e : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by
        apply le_of_mul_le_mul_right _ hdy_pos
        apply le_of_mul_le_mul_right _ hx'ε_pos
        rw [div_le_div_iff₀ hx'ε_pos (mul_pos hpε_pos hx'ε_pos)] at h1
        convert h1 using 1
        ring
      have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
      rw [le_div_iff₀ he_pos]
      push_cast at h2
      exact h2
  -- Whenever two maximizers differ at a prime p, their exponents differ by 1 and p^ε = (a+1)/a
  have hdiff : ∀ {p : ℕ}, p.Prime → m.factorization p ≠ n.factorization p →
      (n.factorization p = m.factorization p + 1 ∨ m.factorization p = n.factorization p + 1) ∧
      ∃ a : ℕ, 0 < a ∧ (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) := by
    intro p hp hne
    have hm_loc := hlocal hm hmax_m hp
    have hn_loc := hlocal hn hmax_n hp
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he2_ge1 : 1 ≤ n.factorization p := by omega
      have hlo : ((m.factorization p : ℝ) + 2) / ((m.factorization p : ℝ) + 1) ≤ (p : ℝ) ^ ε := hm_loc.1
      have hhi : (p : ℝ) ^ ε ≤ ((n.factorization p : ℝ) + 1) / (n.factorization p : ℝ) := hn_loc.2 he2_ge1
      have hstep : ((n.factorization p : ℝ) + 1) / (n.factorization p : ℝ) ≤
          ((m.factorization p : ℝ) + 2) / ((m.factorization p : ℝ) + 1) := by
        have hm1_pos : (0 : ℝ) < (m.factorization p : ℝ) + 1 := succ_pos_real _
        have hn_pos : (0 : ℝ) < (n.factorization p : ℝ) := by exact_mod_cast (show 0 < n.factorization p by omega)
        have hle_R : (m.factorization p : ℝ) + 1 ≤ (n.factorization p : ℝ) := by exact_mod_cast hlt
        rw [div_le_div_iff₀ hn_pos hm1_pos]
        nlinarith
      have hpeq : (p : ℝ) ^ ε = ((m.factorization p : ℝ) + 2) / ((m.factorization p : ℝ) + 1) := by
        linarith
      have hfrac_eq : ((n.factorization p : ℝ) + 1) / (n.factorization p : ℝ) =
          ((m.factorization p : ℝ) + 2) / ((m.factorization p : ℝ) + 1) := by linarith
      have hm1_pos : (0 : ℝ) < (m.factorization p : ℝ) + 1 := succ_pos_real _
      have hn_pos : (0 : ℝ) < (n.factorization p : ℝ) := by exact_mod_cast (show 0 < n.factorization p by omega)
      have hcross := (div_eq_div_iff hn_pos.ne' hm1_pos.ne').mp hfrac_eq
      have heq_R : (n.factorization p : ℝ) = (m.factorization p : ℝ) + 1 := by nlinarith
      have heq : n.factorization p = m.factorization p + 1 := by exact_mod_cast heq_R
      refine ⟨Or.inl heq, m.factorization p + 1, by omega, ?_⟩
      rw [hpeq]; push_cast; ring
    · have he1_ge1 : 1 ≤ m.factorization p := by omega
      have hlo : ((n.factorization p : ℝ) + 2) / ((n.factorization p : ℝ) + 1) ≤ (p : ℝ) ^ ε := hn_loc.1
      have hhi : (p : ℝ) ^ ε ≤ ((m.factorization p : ℝ) + 1) / (m.factorization p : ℝ) := hm_loc.2 he1_ge1
      have hstep : ((m.factorization p : ℝ) + 1) / (m.factorization p : ℝ) ≤
          ((n.factorization p : ℝ) + 2) / ((n.factorization p : ℝ) + 1) := by
        have hn1_pos : (0 : ℝ) < (n.factorization p : ℝ) + 1 := succ_pos_real _
        have hm_pos : (0 : ℝ) < (m.factorization p : ℝ) := by exact_mod_cast (show 0 < m.factorization p by omega)
        have hle_R : (n.factorization p : ℝ) + 1 ≤ (m.factorization p : ℝ) := by exact_mod_cast hgt
        rw [div_le_div_iff₀ hm_pos hn1_pos]
        nlinarith
      have hpeq : (p : ℝ) ^ ε = ((n.factorization p : ℝ) + 2) / ((n.factorization p : ℝ) + 1) := by
        linarith
      have hfrac_eq : ((m.factorization p : ℝ) + 1) / (m.factorization p : ℝ) =
          ((n.factorization p : ℝ) + 2) / ((n.factorization p : ℝ) + 1) := by linarith
      have hn1_pos : (0 : ℝ) < (n.factorization p : ℝ) + 1 := succ_pos_real _
      have hm_pos : (0 : ℝ) < (m.factorization p : ℝ) := by exact_mod_cast (show 0 < m.factorization p by omega)
      have hcross := (div_eq_div_iff hm_pos.ne' hn1_pos.ne').mp hfrac_eq
      have heq_R : (m.factorization p : ℝ) = (n.factorization p : ℝ) + 1 := by nlinarith
      have heq : m.factorization p = n.factorization p + 1 := by exact_mod_cast heq_R
      refine ⟨Or.inr heq, n.factorization p + 1, by omega, ?_⟩
      rw [hpeq]; push_cast; ring
  let D := (m.primeFactors ∪ n.primeFactors).filter fun p => m.factorization p ≠ n.factorization p
  have hD_prime : ∀ p ∈ D, p.Prime := by
    intro p hp
    rcases mem_union.mp (mem_filter.mp hp).1 with h | h
    · exact (Nat.mem_primeFactors.mp h).1
    · exact (Nat.mem_primeFactors.mp h).1
  have hD_nonempty : D.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hfeq : m.factorization = n.factorization := by
      ext p
      by_contra hne
      have hmem : p ∈ m.primeFactors ∪ n.primeFactors := by
        by_cases hm_p : m.factorization p = 0
        · have hn_p : n.factorization p ≠ 0 := by omega
          exact mem_union_right _ (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hn_p |> fun h => by
              rwa [Nat.support_factorization] at h),
              Nat.dvd_of_factorization_pos hn_p, hn0⟩)
        · exact mem_union_left _ (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hm_p |> fun h => by
              rwa [Nat.support_factorization] at h),
              Nat.dvd_of_factorization_pos hm_p, hm0⟩)
      have : p ∈ D := mem_filter.mpr ⟨hmem, hne⟩
      rw [hemp] at this
      exact notMem_empty p this
    have heq : m = n := Nat.factorization_inj hm0 hn0 hfeq
    omega
  by_cases hcard : 1 < D.card
  · right
    obtain ⟨p, hpD, q, hqD, hpq⟩ := one_lt_card.mp hcard
    have hp := hD_prime p hpD
    have hq := hD_prime q hqD
    obtain ⟨_, a, ha, hpa⟩ := hdiff hp (mem_filter.mp hpD).2
    obtain ⟨_, b, hb, hqb⟩ := hdiff hq (mem_filter.mp hqD).2
    exact ⟨p, q, a, b, hp, hq, hpq, ha, hb, hpa, hqb⟩
  · left
    have hcard1 : D.card = 1 := by
      have := card_pos.mpr hD_nonempty
      omega
    obtain ⟨p, hpD⟩ := card_eq_one.mp hcard1
    have hp_in : p ∈ D := by rw [hpD]; exact mem_singleton_self p
    have hp := hD_prime p hp_in
    have hp_ne := (mem_filter.mp hp_in).2
    have hother : ∀ q, q ≠ p → m.factorization q = n.factorization q := by
      intro q hqp
      by_contra hne
      have hmem : q ∈ m.primeFactors ∪ n.primeFactors := by
        by_cases hmq : m.factorization q = 0
        · have hnq : n.factorization q ≠ 0 := by omega
          exact mem_union_right _ (by
            have h1 : q ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hnq
            rwa [Nat.support_factorization] at h1)
        · exact mem_union_left _ (by
            have h1 : q ∈ m.factorization.support := Finsupp.mem_support_iff.mpr hmq
            rwa [Nat.support_factorization] at h1)
      have hqD : q ∈ D := mem_filter.mpr ⟨hmem, hne⟩
      rw [hpD] at hqD
      exact hqp (mem_singleton.mp hqD)
    rcases (hdiff hp hp_ne).1 with hinc | hdec
    · refine ⟨p, hp, ?_⟩
      apply Nat.factorization_inj hn0 (Nat.mul_ne_zero hp.ne_zero hm0)
      ext q
      rw [Nat.factorization_mul hp.ne_zero hm0, Finsupp.add_apply, hp.factorization]
      by_cases hqp : q = p
      · subst hqp; simp [hinc]; omega
      · rw [Finsupp.single_eq_of_ne hqp, zero_add, hother q hqp]
    · exfalso
      have hmeq : m = p * n := by
        apply Nat.factorization_inj hm0 (Nat.mul_ne_zero hp.ne_zero hn0)
        ext q
        rw [Nat.factorization_mul hp.ne_zero hn0, Finsupp.add_apply, hp.factorization]
        by_cases hqp : q = p
        · subst hqp; simp [hdec]; omega
        · rw [Finsupp.single_eq_of_ne hqp, zero_add, hother q hqp]
      have hp2 := hp.two_le
      nlinarith



namespace A000705

/-- The input is exactly the complex four exponentials statement.
    This definition does not assert it as an axiom. -/
def FourExponentials : Prop :=
  ∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

private theorem fraction_of_positive_rat {t : ℝ} (ht : 0 < t) (hr : ¬ Irrational t) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ t = (r : ℝ) / (s : ℝ) := by
  obtain ⟨u, rfl⟩ := exists_rat_of_not_irrational hr
  have hu : 0 < u := by exact_mod_cast ht
  have hn : 0 ≤ u.num := Rat.num_nonneg.mpr hu.le
  have he : (u : ℝ) = (u.num.toNat : ℝ) / (u.den : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Rat.cast_def]
  refine ⟨u.num.toNat, u.den, ?_, u.den_pos, he⟩
  by_contra! h
  rw [he, show u.num.toNat = 0 by omega, Nat.cast_zero, zero_div] at ht
  exact lt_irrefl _ ht

/-- A rational dependence between two prime logarithms would give equal
    positive integral powers of distinct primes. -/
theorem prime_logs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    LinearIndependent ℚ ![(Real.log p : ℂ), (Real.log q : ℂ)] := by
  have lp := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt)
  have lq := Real.log_pos (show 1 < (q : ℝ) by exact_mod_cast hq.one_lt)
  refine linearIndependent_fin2.mpr ⟨?_, ?_⟩
  · change (Real.log q : ℂ) ≠ 0
    exact_mod_cast lq.ne'
  intro u he
  change u • (Real.log q : ℂ) = (Real.log p : ℂ) at he
  have h : (u : ℝ) * Real.log q = Real.log p := by
    apply Complex.ofReal_injective
    simpa [Rat.smul_def] using he
  have hu : 0 < (u : ℝ) := pos_of_mul_pos_left (h.symm ▸ lp : 0 < (u : ℝ) * Real.log q) lq.le
  obtain ⟨r, s, hr, hs, heq⟩ := fraction_of_positive_rat hu (fun hi => hi ⟨u, rfl⟩)
  rw [heq, div_mul_eq_mul_div] at h
  have hh := (div_eq_iff (show (s : ℝ) ≠ 0 by positivity)).mp h
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hpow : (p : ℝ) ^ s = (q : ℝ) ^ r := by
    apply Real.log_injOn_pos (pow_pos hp0 s) (pow_pos hq0 r)
    rw [Real.log_pow, Real.log_pow, hh, mul_comm]
  have hnat : p ^ s = q ^ r := by exact_mod_cast hpow
  have hd : p ∣ q := hp.dvd_of_dvd_pow (hnat ▸ dvd_pow_self p hs.ne')
  exact hne (((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one)

private theorem exp_of_threshold {p a : ℕ} {t : ℝ} (hp : p.Prime)
    (ht : (p : ℝ) ^ t = ((a : ℝ) + 1) / (a : ℝ)) :
    IsAlgebraic ℚ (Complex.exp ((Real.log p : ℂ) * (t : ℂ))) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hp0, ht]
  simpa using (isAlgebraic_ratCast ℚ (((a : ℚ) + 1) / a) :
    IsAlgebraic ℚ ((((a : ℚ) + 1) / a : ℚ) : ℂ))

private theorem exp_of_log_prime {p : ℕ} (hp : p.Prime) :
    IsAlgebraic ℚ (Complex.exp ((Real.log p : ℂ) * 1)) := by
  rw [mul_one, ← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hp.pos),
    Complex.ofReal_natCast]
  exact isAlgebraic_natCast p

/-- No restriction such as t < 1/6 is needed for the irrational case. -/
theorem irrational_case (four : FourExponentials) {p q a b : ℕ} {t : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hi : Irrational t)
    (hpa : (p : ℝ) ^ t = ((a : ℝ) + 1) / (a : ℝ))
    (hqb : (q : ℝ) ^ t = ((b : ℝ) + 1) / (b : ℝ)) : False := by
  have hy : LinearIndependent ℚ ![(t : ℂ), 1] := by
    refine linearIndependent_fin2.mpr ⟨one_ne_zero, ?_⟩
    intro u hu
    change u • (1 : ℂ) = (t : ℂ) at hu
    exact hi ⟨u, Complex.ofReal_injective (by simpa [Rat.smul_def] using hu)⟩
  obtain ⟨i, j, hij⟩ := four _ _ (prime_logs hp hq hne) hy
  apply hij
  fin_cases i <;> fin_cases j
  · exact exp_of_threshold hp hpa
  · exact exp_of_log_prime hp
  · exact exp_of_threshold hq hqb
  · exact exp_of_log_prime hq

end A000705


namespace A000705
open OMA.R_oeis_a000705_R1 OMA.S_oeis_a000705

/-- Left to Solve oeis-a000705.R1.H2, derived from four exponentials. -/
theorem no_collision (four : FourExponentials) : OMA.R_oeis_a000705_R1.H2 := by
  intro p q a b hp hq hne ha hb t ht hpa hqb
  by_cases hi : Irrational t
  · exact irrational_case four hp hq hne hi hpa hqb
  · obtain ⟨r, s, hr, hs, rfl⟩ := fraction_of_positive_rat ht hi
    exact no_rational_threshold_collision hp hq hne ha hb hr hs hpa hqb

/-- A000705 in the exact quantifier order used by Left to Solve. -/
theorem prime_ratio (four : FourExponentials) :
    ∀ m n : ℕ, IsSHC m → IsSHC n → m < n → (∀ k, m < k → k < n → ¬ IsSHC k) →
      ∃ p : ℕ, p.Prime ∧ n = p * m := by
  exact OMA.R_oeis_a000705_R1.main local_optimality (no_collision four)

end A000705

#print axioms A000705.no_collision
#print axioms A000705.prime_ratio
