import Mathlib.Computability.Ackermann
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
Extracted from the merged Left to Solve proof of Erdős 782, no_four_term_ap.
Credit: @nitdaman (PR #852), @kernl (PR #136053).
Source: https://github.com/lefttosolve2/open-math-agents/blob/f372745e030940be412b68c531f4eaff012c120d/proofs/Erdos782.erdos_782.variants.no_four_term_ap.lean
Imports and the final OMA.solution wrapper have been changed/removed; two unused binder names have an underscore for strict linting.
-/
namespace OMAErdos782

lemma sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [sq, Nat.mul_mod, h]

lemma sq_mod_four_of_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [hk]
  grind

lemma sq_mod_four_of_even {n : ℕ} (h : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [hk]
  grind

lemma coprime_mul_eq_mul_pos {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (_hD : 0 < D) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D) (heq : A * B = C * D) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      A = a * b ∧ B = c * d ∧ C = a * c ∧ D = b * d ∧
      Nat.Coprime a b ∧ Nat.Coprime a d ∧ Nat.Coprime b c ∧ Nat.Coprime c d := by
  set a := Nat.gcd A C
  have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left C hA
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_left A C
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right A C
  have hb_pos : 0 < b := by grind
  have hc_pos : 0 < c := by grind
  have hbc : Nat.Coprime b c := by
    have hgcd : Nat.gcd (a * b) (a * c) = a := by rw [← hb, ← hc]
    rw [Nat.gcd_mul_left] at hgcd
    nlinarith
  have hmul : b * B = c * D := by nlinarith
  obtain ⟨d, hd⟩ := hbc.symm.dvd_of_dvd_mul_left ⟨D, hmul⟩
  have hd_pos : 0 < d := by grind
  have hD_eq : D = b * d := by nlinarith
  have hab : Nat.Coprime a b := by
    rw [hc, hD_eq] at hCD
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCD).1).1
  have had : Nat.Coprime a d := by
    rw [hb, hd] at hAB
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hAB).1).2
  have hcd : Nat.Coprime c d := by
    rw [hc, hD_eq] at hCD
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hCD).2).2
  exact ⟨a, b, c, d, ha_pos, hb_pos, hc_pos, hd_pos, hb, hd, hc, hD_eq, hab, had, hbc, hcd⟩

lemma isSquare_of_coprime_mul_eq_sq_left {x y z : ℕ} (hxy : Nat.Coprime x y)
    (heq : x * y = z ^ 2) : ∃ u : ℕ, x = u ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · set u := Nat.gcd x z
    have hx_pos : 0 < x := Nat.pos_of_ne_zero hx
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left z hx_pos
    obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x z
    obtain ⟨z', hz'⟩ := Nat.gcd_dvd_right x z
    have hx'_pos : 0 < x' := by grind
    have hcop_xz : Nat.Coprime x' z' := by
      have hgcd : Nat.gcd (u * x') (u * z') = u := by rw [← hx', ← hz']
      rw [Nat.gcd_mul_left] at hgcd
      nlinarith
    have hmul : x' * y = u * z' ^ 2 := by nlinarith
    have hx'_dvd_u : x' ∣ u := (hcop_xz.pow_right 2).dvd_of_dvd_mul_right ⟨y, hmul.symm⟩
    obtain ⟨k, hk⟩ := hx'_dvd_u
    have hy_eq : y = k * z' ^ 2 := by nlinarith
    have hk_dvd_x : k ∣ x := ⟨x' * x', by change x = u * x' at hx'; rw [hx', hk]; ring⟩
    have hk_dvd_y : k ∣ y := ⟨z' ^ 2, hy_eq⟩
    have hk1 : k = 1 := by
      have hkg : k ∣ Nat.gcd x y := Nat.dvd_gcd hk_dvd_x hk_dvd_y
      rw [hxy.gcd_eq_one] at hkg
      exact Nat.dvd_one.mp hkg
    refine ⟨u, ?_⟩
    change x = u * x' at hx'
    rw [hx', hk, hk1, mul_one, sq]

lemma coprime_mul_eq_sq {x y z : ℕ} (hxy : Nat.Coprime x y) (heq : x * y = z ^ 2) :
    ∃ u v : ℕ, x = u ^ 2 ∧ y = v ^ 2 ∧ Nat.Coprime u v := by
  obtain ⟨u, hx⟩ := isSquare_of_coprime_mul_eq_sq_left hxy heq
  obtain ⟨v, hy⟩ := isSquare_of_coprime_mul_eq_sq_left hxy.symm (by rwa [mul_comm])
  have huv : Nat.Coprime u v := by aesop
  exact ⟨u, v, hx, hy, huv⟩

lemma coprime_half_sum_diff {m n : ℕ} (hmn : Nat.Coprime m n) (hsame : m % 2 = n % 2)
    (hlt : n < m) : Nat.Coprime ((m + n) / 2) ((m - n) / 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ (m + n) / 2 := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ (m - n) / 2 := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hpm : p ∣ m := by
    have : (m + n) / 2 + (m - n) / 2 = m := by omega
    rw [← this]; exact dvd_add hp1 hp2
  have hpn : p ∣ n := by
    have : (m + n) / 2 - (m - n) / 2 = n := by omega
    rw [← this]; exact Nat.dvd_sub hp1 hp2
  have hpg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
  rw [hmn.gcd_eq_one] at hpg
  exact hp.not_dvd_one hpg

lemma coprime_sq_add_four_sq {a d : ℕ} (had : Nat.Coprime a d) :
    Nat.Coprime (a ^ 2 + d ^ 2) (4 * a ^ 2 + d ^ 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ a ^ 2 + d ^ 2 := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ 4 * a ^ 2 + d ^ 2 := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hp3a : p ∣ 3 * a ^ 2 := by
    have hsub : 4 * a ^ 2 + d ^ 2 - (a ^ 2 + d ^ 2) = 3 * a ^ 2 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hp2 hp1
  rcases hp.dvd_mul.mp hp3a with hp3 | hpa2
  · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    subst hp_eq
    have hmod : (a ^ 2 + d ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd hp1
    have hsq : (a ^ 2 + d ^ 2) % 3 = ((a % 3) ^ 2 + (d % 3) ^ 2) % 3 := by
      simp [sq, Nat.add_mod, Nat.mul_mod]
    rw [hsq] at hmod
    have ha3 : 3 ∣ a := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hd_cases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      grind
    have hd3 : 3 ∣ d := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hd_cases : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      grind
    have h3 : 3 ∣ Nat.gcd a d := Nat.dvd_gcd ha3 hd3
    rw [had.gcd_eq_one] at h3
    omega
  · have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpd2 : p ∣ d ^ 2 := by
      have hsub : a ^ 2 + d ^ 2 - a ^ 2 = d ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hp1 hpa2
    have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg

lemma eq_of_coprime_mul_eq {x y u v : ℕ} (hxy : Nat.Coprime x y) (huv : Nat.Coprime u v)
    (heq : x * u = y * v) : x = v ∧ y = u := by
  have hxv : x ∣ v := hxy.dvd_of_dvd_mul_left ⟨u, heq.symm⟩
  have hvx : v ∣ x := huv.symm.dvd_of_dvd_mul_right ⟨y, by rw [mul_comm v y, ← heq]⟩
  have h1 : x = v := Nat.dvd_antisymm hxv hvx
  have hyu : y ∣ u := hxy.symm.dvd_of_dvd_mul_left ⟨v, heq⟩
  have huy : u ∣ y := huv.dvd_of_dvd_mul_right ⟨x, by rw [mul_comm u x, heq]⟩
  exact ⟨h1, Nat.dvd_antisymm hyu huy⟩

lemma system_S_to_P {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAB_lt : B < A) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D)
    (hsq : A ^ 2 + D ^ 2 = C ^ 2 + B ^ 2) (hmul : A * B = 2 * C * D) :
    ∃ a d b c : ℕ, 0 < a ∧ 0 < d ∧ Nat.Coprime a d ∧
      a ^ 2 + d ^ 2 = b ^ 2 ∧ 4 * a ^ 2 + d ^ 2 = c ^ 2 ∧ c ≤ A := by
  have h2AB : 2 ∣ A * B := ⟨C * D, by linarith⟩
  rcases Nat.prime_two.dvd_mul.mp h2AB with ⟨A', hA'⟩ | ⟨B', hB'⟩
  · have hA'_pos : 0 < A' := by omega
    have hA'B : Nat.Coprime A' B := by
      rw [hA'] at hAB
      exact (Nat.coprime_mul_iff_left.mp hAB).2
    have hmul' : A' * B = C * D := by nlinarith
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hA'eq, hBeq, hCeq, hDeq, _, had, hbc, _⟩ :=
      coprime_mul_eq_mul_pos hA'_pos hB hC hD hA'B hCD hmul'
    have hpoly : b ^ 2 * (4 * a ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + d ^ 2) := by grind
    have hcop1 : Nat.Coprime (b ^ 2) (c ^ 2) := hbc.pow 2 2
    have hcop2 : Nat.Coprime (4 * a ^ 2 + d ^ 2) (a ^ 2 + d ^ 2) :=
      (coprime_sq_add_four_sq had).symm
    obtain ⟨h1, h2⟩ := eq_of_coprime_mul_eq hcop1 hcop2 hpoly
    refine ⟨a, d, b, c, ha, hd, had, h1.symm, h2.symm, ?_⟩
    have hcB : c ≤ B := by aesop
    omega
  · have hB'_pos : 0 < B' := by omega
    have hAB' : Nat.Coprime A B' := by
      rw [hB'] at hAB
      exact (Nat.coprime_mul_iff_right.mp hAB).2
    have hmul' : A * B' = C * D := by nlinarith
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hAeq, hB'eq, hCeq, hDeq, _, had, hbc, _⟩ :=
      coprime_mul_eq_mul_pos hA hB'_pos hC hD hAB' hCD hmul'
    have hpoly : b ^ 2 * (a ^ 2 + d ^ 2) = c ^ 2 * (a ^ 2 + 4 * d ^ 2) := by grind
    have hcop1 : Nat.Coprime (b ^ 2) (c ^ 2) := hbc.pow 2 2
    have hcop2 : Nat.Coprime (a ^ 2 + d ^ 2) (a ^ 2 + 4 * d ^ 2) := by
      have h := coprime_sq_add_four_sq had.symm
      grind
    obtain ⟨h1, h2⟩ := eq_of_coprime_mul_eq hcop1 hcop2 hpoly
    refine ⟨d, a, c, b, hd, ha, had.symm, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · aesop

lemma system_P_odd_step {a d b c : ℕ} (ha : 0 < a) (hd : 0 < d) (had : Nat.Coprime a d)
    (hdeven : ¬ 2 ∣ d) (hb : a ^ 2 + d ^ 2 = b ^ 2) (hc : 4 * a ^ 2 + d ^ 2 = c ^ 2) :
    ∃ a1 d1 b1 c1 : ℕ, 0 < a1 ∧ 0 < d1 ∧ Nat.Coprime a1 d1 ∧
      a1 ^ 2 + d1 ^ 2 = b1 ^ 2 ∧ 4 * a1 ^ 2 + d1 ^ 2 = c1 ^ 2 ∧ c1 < c := by
  have hd_odd : d % 2 = 1 := by omega
  have haeven : 2 ∣ a := by
    by_contra haodd
    have ha_odd : a % 2 = 1 := by omega
    have h1 := sq_mod_four_of_odd ha_odd
    have h2 := sq_mod_four_of_odd hd_odd
    rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · have := sq_mod_four_of_even hb0; omega
    · have := sq_mod_four_of_odd hb1; omega
  obtain ⟨a', ha'⟩ := haeven
  have ha2_mod : a ^ 2 % 2 = 0 := by
    rw [ha']
    grind
  have hb_odd : b % 2 = 1 := by
    have h1 : b ^ 2 % 2 = 1 := by rw [← hb, Nat.add_mod, ha2_mod, sq_mod_two, hd_odd]
    rw [sq_mod_two] at h1; exact h1
  have hc_odd : c % 2 = 1 := by
    have h1 : c ^ 2 % 2 = 1 := by
      rw [← hc, Nat.add_mod]
      have h4 : (4 * a ^ 2) % 2 = 0 := by omega
      rw [h4, sq_mod_two, hd_odd]
    rw [sq_mod_two] at h1; exact h1
  have hdb : d < b := by nlinarith
  have hdc : d < c := by nlinarith
  have hbd_cop : Nat.Coprime b d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpb : p ∣ b := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpd : p ∣ d := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpa2 : p ∣ a ^ 2 := by
      have hsub : b ^ 2 - d ^ 2 = a ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpb (by norm_num)) (dvd_pow hpd (by norm_num))
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hcd_cop : Nat.Coprime c d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpc : p ∣ c := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpd : p ∣ d := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by grind
    have hp4a2 : p ∣ 4 * a ^ 2 := by
      have hsub : c ^ 2 - d ^ 2 = 4 * a ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpc (by norm_num)) (dvd_pow hpd (by norm_num))
    have hpa2 : p ∣ a ^ 2 := by
      rcases hp.dvd_mul.mp hp4a2 with hp4 | hpa2
      · have : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hp4 : p ∣ 2 ^ 2)
        exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this) hpne2
      · exact hpa2
    have hpa : p ∣ a := hp.dvd_of_dvd_pow hpa2
    have hpg : p ∣ Nat.gcd a d := Nat.dvd_gcd hpa hpd
    rw [had.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hxy1_cop : Nat.Coprime ((b + d) / 2) ((b - d) / 2) :=
    coprime_half_sum_diff hbd_cop (by omega) hdb
  have hxy1_mul : ((b + d) / 2) * ((b - d) / 2) = a' ^ 2 := by
    set x1 := (b + d) / 2
    set y1 := (b - d) / 2
    have h1 : 2 * x1 = b + d := by omega
    have h2 : 2 * y1 = b - d := by omega
    zify [hdb.le] at h1 h2 hb ha' ⊢
    grind
  obtain ⟨p, q, hp_eq, hq_eq, hpq_cop⟩ := coprime_mul_eq_sq hxy1_cop hxy1_mul
  have hp_pos : 0 < p := by grind
  have hq_pos : 0 < q := by grind
  have ha'_pq : a' = p * q := by
    have hsq : a' ^ 2 = (p * q) ^ 2 := by grind
    exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
  have hxy2_cop : Nat.Coprime ((c + d) / 2) ((c - d) / 2) :=
    coprime_half_sum_diff hcd_cop (by omega) hdc
  have hxy2_mul : ((c + d) / 2) * ((c - d) / 2) = a ^ 2 := by
    set x2 := (c + d) / 2
    set y2 := (c - d) / 2
    have h1 : 2 * x2 = c + d := by omega
    have h2 : 2 * y2 = c - d := by omega
    zify [hdc.le] at h1 h2 hc ⊢
    grind
  obtain ⟨u, v, hu_eq, hv_eq, huv_cop⟩ := coprime_mul_eq_sq hxy2_cop hxy2_mul
  have hu_pos : 0 < u := by grind
  have hv_pos : 0 < v := by grind
  have ha_uv : a = u * v := by
    have hsq : a ^ 2 = (u * v) ^ 2 := by grind
    exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsq
  have huv_lt : v < u := by
    have : v ^ 2 < u ^ 2 := by omega
    nlinarith only [this]
  have hS_sq : u ^ 2 + q ^ 2 = p ^ 2 + v ^ 2 := by omega
  have hS_mul : u * v = 2 * p * q := by grind
  obtain ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, hc1_le⟩ :=
    system_S_to_P hu_pos hv_pos hp_pos hq_pos huv_lt huv_cop hpq_cop hS_sq hS_mul
  have hu_lt_c : u < c := by
    have hu_le : u ≤ u ^ 2 := Nat.le_self_pow (by norm_num : 2 ≠ 0) u
    omega
  exact ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, lt_of_le_of_lt hc1_le hu_lt_c⟩

lemma no_system_P :
    ∀ c : ℕ, ∀ a d b : ℕ, 0 < a → 0 < d → Nat.Coprime a d →
      a ^ 2 + d ^ 2 = b ^ 2 → 4 * a ^ 2 + d ^ 2 = c ^ 2 → False := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro a d b ha hd had hb hc
    have hbc : b < c := by nlinarith
    by_cases hdeven : 2 ∣ d
    · obtain ⟨e, he⟩ := hdeven
      have he_pos : 0 < e := by omega
      have hc2 : 2 ∣ c := by
        have h2c2 : 2 ∣ c ^ 2 := ⟨2 * a ^ 2 + 2 * e ^ 2, by rw [← hc, he]; ring⟩
        exact Nat.prime_two.dvd_of_dvd_pow h2c2
      obtain ⟨f, hf⟩ := hc2
      have hea : Nat.Coprime e a := by
        rw [he] at had
        exact (Nat.coprime_mul_iff_right.mp had).2.symm
      have hf_eq : e ^ 2 + a ^ 2 = f ^ 2 := by nlinarith
      have hb_eq : 4 * e ^ 2 + a ^ 2 = b ^ 2 := by nlinarith
      exact ih b hbc e a f he_pos ha hea hf_eq hb_eq
    · obtain ⟨a1, d1, b1, c1, ha1, hd1, had1, hb1, hc1, hlt⟩ :=
        system_P_odd_step ha hd had hdeven hb hc
      exact ih c1 hlt a1 d1 b1 ha1 hd1 had1 hb1 hc1

lemma no_system_S {A B C D : ℕ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hAB_lt : B < A) (hAB : Nat.Coprime A B) (hCD : Nat.Coprime C D)
    (hsq : A ^ 2 + D ^ 2 = C ^ 2 + B ^ 2) (hmul : A * B = 2 * C * D) : False := by
  obtain ⟨a, d, b, c, ha, hd, had, hb, hc, _⟩ :=
    system_S_to_P hA hB hC hD hAB_lt hAB hCD hsq hmul
  exact no_system_P c a d b ha hd had hb hc

lemma no_R_S_T_U {R S T U : ℕ} (hR : 0 < R) (hS : 0 < S) (_hT : 0 < T) (hU : 0 < U)
    (hRU : Nat.Coprime R U) (hTS : Nat.Coprime T S)
    (heq1 : T ^ 2 = S ^ 2 + 2 * R * U) (heq2 : R ^ 2 = U ^ 2 + T * S) : False := by
  have hTS_same : T % 2 = S % 2 := by grind [sq_mod_two]
  have hS_lt_T : S < T := by nlinarith
  have hU_lt_R : U < R := by nlinarith
  set α := (T + S) / 2
  set β := (T - S) / 2
  have hα_pos : 0 < α := by omega
  have hβ_pos : 0 < β := by omega
  have hαβ_cop : Nat.Coprime α β := coprime_half_sum_diff hTS hTS_same hS_lt_T
  have h1 : 2 * α = T + S := by omega
  have h2 : 2 * β = T - S := by omega
  have hS_sq : R ^ 2 + β ^ 2 = α ^ 2 + U ^ 2 := by
    zify [hS_lt_T.le] at h1 h2 heq2 ⊢
    grind
  have hS_mul : R * U = 2 * α * β := by
    zify [hS_lt_T.le] at h1 h2 heq1 ⊢
    grind
  exact no_system_S hR hU hα_pos hβ_pos hU_lt_R hRU hαβ_cop hS_sq hS_mul

lemma no_sq_eq_two_mul_sq : ∀ x y : ℕ, 0 < x → y ^ 2 = 2 * x ^ 2 → False := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx heq
    have hy2 : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨x ^ 2, heq⟩
    obtain ⟨y', rfl⟩ := hy2
    have hx2 : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨y' ^ 2, by linarith⟩
    obtain ⟨x', rfl⟩ := hx2
    have hx'_pos : 0 < x' := by omega
    exact ih x' (by omega) y' hx'_pos (by linarith)

lemma no_four_odd_coprime_squares_ap {w1 x1 y1 z1 d1 : ℕ} (hd1 : 0 < d1)
    (hw1_pos : 0 < w1) (hwx_cop : Nat.Coprime w1 x1)
    (hw1_odd : w1 % 2 = 1) (hx1_odd : x1 % 2 = 1) (hy1_odd : y1 % 2 = 1) (hz1_odd : z1 % 2 = 1)
    (hx1_eq : x1 ^ 2 = w1 ^ 2 + d1) (hy1_eq : y1 ^ 2 = x1 ^ 2 + d1)
    (hz1_eq : z1 ^ 2 = y1 ^ 2 + d1) : False := by
  have hw1_lt_y1 : w1 < y1 := by nlinarith
  have hx1_lt_z1 : x1 < z1 := by nlinarith
  have hwy_cop : Nat.Coprime w1 y1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpw : p ∣ w1 := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpy : p ∣ y1 := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; omega
    have hp2d1 : p ∣ 2 * d1 := by
      have hsub : y1 ^ 2 - w1 ^ 2 = 2 * d1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpy (by norm_num)) (dvd_pow hpw (by norm_num))
    have hpd1 : p ∣ d1 := by
      rcases hp.dvd_mul.mp hp2d1 with hp2 | hpd1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hpne2
      · exact hpd1
    have hpx2 : p ∣ x1 ^ 2 := by
      rw [hx1_eq]
      exact dvd_add (dvd_pow hpw (by norm_num)) hpd1
    have hpx : p ∣ x1 := hp.dvd_of_dvd_pow hpx2
    have hpg : p ∣ Nat.gcd w1 x1 := Nat.dvd_gcd hpw hpx
    rw [hwx_cop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  have hxz_cop : Nat.Coprime x1 z1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpx : p ∣ x1 := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpz : p ∣ z1 := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hpne2 : p ≠ 2 := by intro h2; subst h2; omega
    have hp2d1 : p ∣ 2 * d1 := by
      have hsub : z1 ^ 2 - x1 ^ 2 = 2 * d1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpz (by norm_num)) (dvd_pow hpx (by norm_num))
    have hpd1 : p ∣ d1 := by
      rcases hp.dvd_mul.mp hp2d1 with hp2 | hpd1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2) hpne2
      · exact hpd1
    have hpw2 : p ∣ w1 ^ 2 := by
      have hsub : x1 ^ 2 - d1 = w1 ^ 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_pow hpx (by norm_num)) hpd1
    have hpw : p ∣ w1 := hp.dvd_of_dvd_pow hpw2
    have hpg : p ∣ Nat.gcd w1 x1 := Nat.dvd_gcd hpw hpx
    rw [hwx_cop.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  set A0 := (y1 + w1) / 2
  set B0 := (y1 - w1) / 2
  set P0 := (z1 + x1) / 2
  set Q0 := (z1 - x1) / 2
  have hA0_pos : 0 < A0 := by omega
  have hB0_pos : 0 < B0 := by omega
  have hP0_pos : 0 < P0 := by omega
  have hQ0_pos : 0 < Q0 := by omega
  have hAB0_cop : Nat.Coprime A0 B0 := coprime_half_sum_diff hwy_cop.symm (by omega) hw1_lt_y1
  have hPQ0_cop : Nat.Coprime P0 Q0 := coprime_half_sum_diff hxz_cop.symm (by omega) hx1_lt_z1
  have hA0B0_eq : A0 * B0 = P0 * Q0 := by
    have h1 : 2 * A0 = y1 + w1 := by omega
    have h2 : 2 * B0 = y1 - w1 := by omega
    have h3 : 2 * P0 = z1 + x1 := by omega
    have h4 : 2 * Q0 = z1 - x1 := by omega
    zify [hw1_lt_y1.le, hx1_lt_z1.le] at h1 h2 h3 h4 hx1_eq hy1_eq hz1_eq ⊢
    grind
  have hsq_rel : ((A0 : ℤ) ^ 2 + (B0 : ℤ) ^ 2) = ((P0 : ℤ) - (Q0 : ℤ)) ^ 2 := by
    have h1 : 2 * (A0 : ℤ) = (y1 : ℤ) + (w1 : ℤ) := by omega
    have h2 : 2 * (B0 : ℤ) = (y1 : ℤ) - (w1 : ℤ) := by omega
    have h3 : 2 * (P0 : ℤ) = (z1 : ℤ) + (x1 : ℤ) := by omega
    have h4 : 2 * (Q0 : ℤ) = (z1 : ℤ) - (x1 : ℤ) := by omega
    have h5 : (y1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2 = 2 * (x1 : ℤ) ^ 2 := by grind
    grind
  obtain ⟨r, s, t, u, hr, hs, ht, hu, hA0_eq, hB0_eq, hP0_eq, hQ0_eq, _, hru, hst, _⟩ :=
    coprime_mul_eq_mul_pos hA0_pos hB0_pos hP0_pos hQ0_pos hAB0_cop hPQ0_cop hA0B0_eq
  have hmaster : ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) =
      2 * (r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ) := by
    have hA0z : (A0 : ℤ) = (r : ℤ) * (s : ℤ) := by omega
    have hB0z : (B0 : ℤ) = (t : ℤ) * (u : ℤ) := by omega
    have hP0z : (P0 : ℤ) = (r : ℤ) * (t : ℤ) := by omega
    have hQ0z : (Q0 : ℤ) = (s : ℤ) * (u : ℤ) := by omega
    rw [hA0z, hB0z, hP0z, hQ0z] at hsq_rel
    linear_combination -hsq_rel
  have hcop_ru_diff : IsCoprime ((r : ℤ) * (u : ℤ)) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
    have h1 : IsCoprime (r : ℤ) (u : ℤ) := by aesop
    have hr_diff : IsCoprime (r : ℤ) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      have h2 : IsCoprime (r : ℤ) (-(u : ℤ) ^ 2) := (h1.pow_right).neg_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (r : ℤ)
    have hu_diff : IsCoprime (u : ℤ) ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) := by
      have h2 : IsCoprime (u : ℤ) ((r : ℤ) ^ 2) := h1.symm.pow_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (-(u : ℤ))
    exact hr_diff.mul_left hu_diff
  have hcop_ts_diff : IsCoprime ((t : ℤ) * (s : ℤ)) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
    have h1 : IsCoprime (t : ℤ) (s : ℤ) := by exact_mod_cast hst.symm.isCoprime
    have ht_diff : IsCoprime (t : ℤ) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
      have h2 : IsCoprime (t : ℤ) (-(s : ℤ) ^ 2) := (h1.pow_right).neg_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (t : ℤ)
    have hs_diff : IsCoprime (s : ℤ) ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by
      have h2 : IsCoprime (s : ℤ) ((t : ℤ) ^ 2) := h1.symm.pow_right
      simpa [sub_eq_add_neg, sq] using h2.add_mul_right_right (-(s : ℤ))
    exact ht_diff.mul_left hs_diff
  have hru_dvd : (r : ℤ) * (u : ℤ) ∣ (t : ℤ) ^ 2 - (s : ℤ) ^ 2 := by
    have h1 : (r : ℤ) * (u : ℤ) ∣ ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) :=
      ⟨2 * (s : ℤ) * (t : ℤ), by linarith⟩
    exact hcop_ru_diff.dvd_of_dvd_mul_left h1
  have hts_dvd : (t : ℤ) * (s : ℤ) ∣ (r : ℤ) ^ 2 - (u : ℤ) ^ 2 := by
    have h1 : (t : ℤ) * (s : ℤ) ∣ ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) :=
      ⟨2 * (r : ℤ) * (u : ℤ), by linarith⟩
    exact hcop_ts_diff.dvd_of_dvd_mul_right h1
  obtain ⟨k1, hk1⟩ := hru_dvd
  obtain ⟨k2, hk2⟩ := hts_dvd
  have hprod_k : k1 * k2 = 2 := by
    have hrstu : (0 : ℤ) < (r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ) := by positivity
    have h1 : (k1 * k2) * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) =
        2 * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) := by
      calc (k1 * k2) * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ))
          = ((t : ℤ) * (s : ℤ) * k2) * ((r : ℤ) * (u : ℤ) * k1) := by ring
        _ = ((r : ℤ) ^ 2 - (u : ℤ) ^ 2) * ((t : ℤ) ^ 2 - (s : ℤ) ^ 2) := by rw [← hk1, ← hk2]
        _ = 2 * ((r : ℤ) * (s : ℤ) * (t : ℤ) * (u : ℤ)) := by linarith
    exact mul_right_cancel₀ hrstu.ne' h1
  have hk_cases : (k1 = 2 ∧ k2 = 1) ∨ (k1 = 1 ∧ k2 = 2) ∨
      (k1 = -2 ∧ k2 = -1) ∨ (k1 = -1 ∧ k2 = -2) := by
    have hk1_dvd : k1 ∣ 2 := ⟨k2, hprod_k.symm⟩
    have hle : k1.natAbs ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.mpr hk1_dvd)
    have hne0 : k1 ≠ 0 := by grind
    have hcases : k1 = 1 ∨ k1 = 2 ∨ k1 = -1 ∨ k1 = -2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · omega
    · left; exact ⟨rfl, by omega⟩
    · omega
    · omega
  rcases hk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_R_S_T_U hr hs ht hu hru hst.symm (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U ht hu hr hs hst.symm hru (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U hu ht hs hr hru.symm hst (by zify; linarith) (by zify; linarith)
  · exact no_R_S_T_U hs hr hu ht hst hru.symm (by zify; linarith) (by zify; linarith)

lemma no_four_squares_ap {w x y z d : ℕ} (hd : 0 < d)
    (hx : x ^ 2 = w ^ 2 + d) (hy : y ^ 2 = x ^ 2 + d) (hz : z ^ 2 = y ^ 2 + d) : False := by
  have hw_pos : 0 < w := by
    by_contra h
    have hw0 : w = 0 := by omega
    subst hw0
    have hx_pos : 0 < x := by nlinarith
    exact no_sq_eq_two_mul_sq x y hx_pos (by linarith)
  set g := Nat.gcd w x
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left x hw_pos
  obtain ⟨w1, hw1⟩ := Nat.gcd_dvd_left w x
  obtain ⟨x1, hx1⟩ := Nat.gcd_dvd_right w x
  have hg2_pos : 0 < g ^ 2 := by positivity
  have hwx_eq : g ^ 2 * x1 ^ 2 = g ^ 2 * w1 ^ 2 + d := by grind
  have hle : w1 ^ 2 ≤ x1 ^ 2 := by nlinarith
  have hd_dvd : g ^ 2 ∣ d := by
    refine ⟨x1 ^ 2 - w1 ^ 2, ?_⟩
    zify [hle] at hwx_eq ⊢
    grind
  obtain ⟨d1, hd1⟩ := hd_dvd
  have hgy2 : g ^ 2 ∣ y ^ 2 := ⟨x1 ^ 2 + d1, by rw [hy, hx1, hd1]; ring⟩
  have hgy : g ∣ y := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgy2
  obtain ⟨y1, hy1⟩ := hgy
  have hgz2 : g ^ 2 ∣ z ^ 2 := ⟨y1 ^ 2 + d1, by rw [hz, hy1, hd1]; ring⟩
  have hgz : g ∣ z := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgz2
  obtain ⟨z1, hz1⟩ := hgz
  have hd1_pos : 0 < d1 := by nlinarith
  have hx1_eq : x1 ^ 2 = w1 ^ 2 + d1 := by
    have : g ^ 2 * x1 ^ 2 = g ^ 2 * (w1 ^ 2 + d1) := by grind
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hy1_eq : y1 ^ 2 = x1 ^ 2 + d1 := by
    have : g ^ 2 * y1 ^ 2 = g ^ 2 * (x1 ^ 2 + d1) := by grind
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hz1_eq : z1 ^ 2 = y1 ^ 2 + d1 := by
    have : g ^ 2 * z1 ^ 2 = g ^ 2 * (y1 ^ 2 + d1) := by grind
    exact Nat.eq_of_mul_eq_mul_left hg2_pos this
  have hwx_cop : Nat.Coprime w1 x1 := by
    have hgcd : Nat.gcd (g * w1) (g * x1) = g := by rw [← hw1, ← hx1]
    rw [Nat.gcd_mul_left] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgcd)
  have hw1_pos : 0 < w1 := by grind
  have hd1_even : d1 % 2 = 0 := by
    by_contra hdodd
    have hwx_odd : w1 % 2 = 1 ∨ x1 % 2 = 1 := by
      by_contra h
      have h2g : 2 ∣ Nat.gcd w1 x1 := Nat.dvd_gcd (by omega) (by omega)
      omega
    rcases hwx_odd with hw_odd | hx_odd
    · have hy_odd : y1 % 2 = 1 := by
        have h1 : y1 ^ 2 % 2 = 1 := by
          have : y1 ^ 2 = w1 ^ 2 + 2 * d1 := by linarith
          rw [this, Nat.add_mod, sq_mod_two, hw_odd]; omega
        rwa [sq_mod_two] at h1
      have h1 := sq_mod_four_of_odd hw_odd
      have h2 := sq_mod_four_of_odd hy_odd
      have h3 : y1 ^ 2 = w1 ^ 2 + 2 * d1 := by linarith
      omega
    · have hz_odd : z1 % 2 = 1 := by
        have h1 : z1 ^ 2 % 2 = 1 := by
          have : z1 ^ 2 = x1 ^ 2 + 2 * d1 := by linarith
          rw [this, Nat.add_mod, sq_mod_two, hx_odd]; omega
        rwa [sq_mod_two] at h1
      have h1 := sq_mod_four_of_odd hx_odd
      have h2 := sq_mod_four_of_odd hz_odd
      have h3 : z1 ^ 2 = x1 ^ 2 + 2 * d1 := by linarith
      omega
  have hw1_odd : w1 % 2 = 1 := by
    by_contra h
    have hw2 : w1 % 2 = 0 := by omega
    have hx2 : x1 % 2 = 0 := by
      have h1 : x1 ^ 2 % 2 = 0 := by rw [hx1_eq, Nat.add_mod, sq_mod_two, hw2, hd1_even]
      rwa [sq_mod_two] at h1
    have h2g : 2 ∣ Nat.gcd w1 x1 := Nat.dvd_gcd (by omega) (by omega)
    omega
  have hx1_odd : x1 % 2 = 1 := by
    have h1 : x1 ^ 2 % 2 = 1 := by rw [hx1_eq, Nat.add_mod, sq_mod_two, hw1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  have hy1_odd : y1 % 2 = 1 := by
    have h1 : y1 ^ 2 % 2 = 1 := by rw [hy1_eq, Nat.add_mod, sq_mod_two, hx1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  have hz1_odd : z1 % 2 = 1 := by
    have h1 : z1 ^ 2 % 2 = 1 := by rw [hz1_eq, Nat.add_mod, sq_mod_two, hy1_odd, hd1_even]
    rwa [sq_mod_two] at h1
  exact no_four_odd_coprime_squares_ap hd1_pos hw1_pos hwx_cop
    hw1_odd hx1_odd hy1_odd hz1_odd hx1_eq hy1_eq hz1_eq

end OMAErdos782

#print axioms OMAErdos782.no_four_squares_ap


open Finset
open scoped BigOperators
namespace MO152689

def WindowSquare (K : ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2

def OfficialTarget : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ a : ℕ → ℤ,
    (∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) →
      ∀ n, a n = a 0

/-- Geometric conclusion of sections 3.1–3.3, restricted to a single indexed point set. -/
def NearMobius (H : ℕ) : Prop :=
  ∀ (N : ℕ), H ≤ N → ∀ (x y : ℕ → ℚ),
    (∀ i j : ℕ, i < j → j ≤ N →
      x i ≠ x j ∧ y i ≠ y j ∧ IsSquare ((x j - x i) * (y j - y i))) →
    ∃ A B C D : ℚ, A * D - B * C ≠ 0 ∧
      ∃ bad : Finset ℕ, bad.card ≤ 4 ∧
        ∀ i ≤ N, i ∉ bad → C * x i + D ≠ 0 ∧ y i * (C * x i + D) = A * x i + B

/-- No nonconstant rational square AP of M+1 terms. -/
def NoAP (M : ℕ) : Prop :=
  ∀ q r : ℚ, (∀ i : ℕ, i ≤ M → IsSquare (q + r * (i : ℚ))) → r = 0

theorem goodRun (bad : Finset ℕ) (hb : bad.card ≤ 4) (R : ℕ) (hR : 0 < R) :
    ∃ t < 5, ∀ j < R, t * R + j ∉ bad := by
  classical
  by_contra! h
  have hh : ∀ t : Fin 5, ∃ j : ℕ, j < R ∧ (t : ℕ) * R + j ∈ bad :=
    fun t => h t t.isLt
  choose j hj hmem using hh
  let f : Fin 5 → ℕ := fun t => (t : ℕ) * R + j t
  have hdiv (t : Fin 5) : f t / R = t := by
    dsimp [f]
    rw [Nat.mul_comm (t : ℕ) R, Nat.mul_add_div hR, Nat.div_eq_of_lt (hj t), add_zero]
  have hf : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    rw [← hdiv a, ← hdiv b, hab]
  have hi : (Finset.univ.image f) ⊆ bad := by
    intro v hv
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hv
    exact hmem t
  have hc := Finset.card_le_card hi
  rw [Finset.card_image_of_injective _ hf] at hc
  simp at hc
  omega

theorem noAP_of_geometry (H : ℕ) (hgeo : NearMobius H) :
    NoAP (2 * max H 19) := by
  let N := max H 19
  intro q r hs
  by_contra hr
  let x : ℕ → ℚ := fun i => i
  let y : ℕ → ℚ := fun i => q * i + r * (i : ℚ)^2
  have hp : ∀ i j : ℕ, i < j → j ≤ N →
      x i ≠ x j ∧ y i ≠ y j ∧ IsSquare ((x j - x i) * (y j - y i)) := by
    intro i j hij hj
    have hij' : (i : ℚ) < j := by exact_mod_cast hij
    have hpos : 0 < q + r * ((i + j : ℕ) : ℚ) := by
      have hlo : 0 ≤ q := by
        obtain ⟨u, hu⟩ := hs 0 (by omega)
        simp at hu
        rw [hu, ← pow_two]
        positivity
      have hhi : 0 ≤ q + r * ((2 * N : ℕ) : ℚ) := by
        obtain ⟨u, hu⟩ := hs (2 * N) (by rfl)
        rw [hu, ← pow_two]
        positivity
      have h₁ : (0 : ℚ) < ((i+j : ℕ) : ℚ) := by exact_mod_cast (show 0 < i+j by omega)
      have h₂ : ((i+j : ℕ) : ℚ) < ((2*N : ℕ) : ℚ) := by exact_mod_cast (show i+j < 2*N by omega)
      rcases lt_or_gt_of_ne hr with hneg | hpos
      · nlinarith [mul_pos_of_neg_of_neg hneg (sub_neg.mpr h₂)]
      · nlinarith [mul_pos hpos h₁]
    obtain ⟨u, hu⟩ := hs (i+j) (by omega)
    have hd : y j - y i = ((j : ℚ) - i) * (q + r * ((i+j : ℕ) : ℚ)) := by
      dsimp [y]
      push_cast
      ring
    refine ⟨by exact ne_of_lt hij', ?_, ?_⟩
    · intro h
      have hp' := mul_pos (sub_pos.mpr hij') hpos
      rw [← hd, h, sub_self] at hp'
      exact (lt_irrefl 0 hp')
    · refine ⟨((j : ℚ) - i) * u, ?_⟩
      change ((j : ℚ) - i) * (y j - y i) = _
      rw [hd, hu]
      ring
  obtain ⟨A,B,C,D,hdet,bad,hbad,hgraph⟩ := hgeo N (le_max_left _ _) x y hp
  obtain ⟨t, ht, htgood⟩ := goodRun bad hbad 4 (by omega)
  have hh (j : ℕ) (hj : j < 4) :
      (q * ((t*4+j : ℕ) : ℚ) + r * ((t*4+j : ℕ) : ℚ)^2) *
        (C * ((t*4+j : ℕ) : ℚ) + D) = A * ((t*4+j : ℕ) : ℚ) + B :=
    (hgraph (t*4+j) (by dsimp [N]; omega) (htgood j hj)).2
  have h0 := hh 0 (by omega)
  have h1 := hh 1 (by omega)
  have h2 := hh 2 (by omega)
  have h3 := hh 3 (by omega)
  push_cast at h0 h1 h2 h3
  have hC : r * C = 0 := by
    linear_combination (h3 - 3*h2 + 3*h1 - h0) / 6
  have hcz : C = 0 := (mul_eq_zero.mp hC).resolve_left hr
  subst C
  simp at h0 h1 h2 hdet
  have hD : r * D = 0 := by
    linear_combination (h2 - 2*h1 + h0) / 2
  have hdz : D = 0 := (mul_eq_zero.mp hD).resolve_left hr
  simp [hdz] at hdet

#print axioms goodRun
#print axioms noAP_of_geometry
theorem square_two_false : ¬ IsSquare (2 : ℚ) := by
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Rat.isSquare_natCast_iff]
  exact Nat.prime_two.not_isSquare

theorem zero_adjacent (x y : ℤ) (hx : IsSquare x) (hy : IsSquare y)
    (hxy : ∃ z : ℤ, x+y=2*z^2) : x=0 ↔ y=0 := by
  have step (x y : ℤ) (hy : IsSquare y) (hxy : ∃ z : ℤ, x+y=2*z^2)
      (hzero : x=0) : y=0 := by
    obtain ⟨u, hu⟩ := hy
    obtain ⟨v, hv⟩ := hxy
    rw [hzero, zero_add, hu] at hv
    by_contra hn
    have hvn : v ≠ 0 := by
      intro h
      subst v
      simp at hv
      simp [hu, hv] at hn
    have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hvn
    have hq : (u : ℚ)*(u:ℚ)=2*(v:ℚ)^2 := by exact_mod_cast hv
    apply square_two_false
    refine ⟨(u:ℚ)/(v:ℚ), ?_⟩
    field_simp
    nlinarith
  exact ⟨step x y hy hxy, step y x hx (by simpa [add_comm] using hxy)⟩

theorem termSquare {a : ℕ → ℤ} {K : ℕ} (hw : WindowSquare K a) (hK : 1 ≤ K)
    (n : ℕ) : IsSquare (a n) := by
  obtain ⟨m, hm⟩ := hw n 1 (by omega) hK
  refine ⟨m, ?_⟩
  simpa [pow_two] using hm

theorem zero_or_positive {a : ℕ → ℤ} {K : ℕ} (hw : WindowSquare K a)
    (hK : 2 ≤ K) : (∀ n, a n = 0) ∨ (∀ n, 0 < a n) := by
  have hz (n : ℕ) : a n = 0 ↔ a (n+1) = 0 := by
    apply zero_adjacent _ _ (termSquare hw (by omega) _) (termSquare hw (by omega) _)
    obtain ⟨m, hm⟩ := hw n 2 (by omega) hK
    exact ⟨m, by simpa [Finset.sum_range_succ, add_assoc] using hm⟩
  have h0 (n : ℕ) : a n = 0 ↔ a 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hz n).symm.trans ih
  by_cases h : a 0 = 0
  · exact Or.inl fun n => (h0 n).mpr h
  · right
    intro n
    have hne : a n ≠ 0 := fun hh => h ((h0 n).mp hh)
    obtain ⟨m, hm⟩ := termSquare hw (by omega) n
    have hnonneg : 0 ≤ a n := by rw [hm, ← pow_two]; positivity
    omega

def prefixSum (a : ℕ → ℤ) (i : ℕ) : ℚ := ((∑ j ∈ Finset.range i, a j : ℤ) : ℚ)

theorem partial_diff (a : ℕ → ℤ) (i k : ℕ) :
    prefixSum a (i+k) - prefixSum a i = ((∑ j ∈ Finset.range k, a (i+j) : ℤ) : ℚ) := by
  simp [prefixSum, Finset.sum_range_add, Int.cast_add]

theorem partial_succ (a : ℕ → ℤ) (i : ℕ) :
    prefixSum a (i+1) - prefixSum a i = a i := by
  rw [partial_diff]
  simp

theorem partial_strict {a : ℕ → ℤ} (h : ∀ n, 0 < a n) :
    StrictMono (prefixSum a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hh : (0 : ℚ) < (a n : ℚ) := by exact_mod_cast h n
  linarith [partial_succ a n]

theorem slopeSquare {a : ℕ → ℤ} {K : ℕ} (hw : WindowSquare K a)
    {i j : ℕ} (hij : i < j) (hK : j-i ≤ K) :
    IsSquare ((prefixSum a j - prefixSum a i)/((j : ℚ)-i)) := by
  obtain ⟨m, hm⟩ := hw i (j-i) (by omega) hK
  have hdiff : prefixSum a j - prefixSum a i = ((j:ℚ)-i)*(m:ℚ)^2 := by
    have e : i+(j-i)=j := by omega
    rw [← e, partial_diff, hm]
    push_cast [Nat.cast_sub (show i ≤ j by omega)]
    ring
  have hne : ((j:ℚ)-i) ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hij))
  refine ⟨(m:ℚ), ?_⟩
  rw [hdiff]
  field_simp

theorem partial_points {a : ℕ → ℤ} {K : ℕ} (hw : WindowSquare K a)
    (hpos : ∀ n, 0 < a n) (i j : ℕ) (hij : i < j) (hj : j ≤ K) :
    (i : ℚ) ≠ j ∧ prefixSum a i ≠ prefixSum a j ∧
      IsSquare (((j:ℚ)-i)*(prefixSum a j - prefixSum a i)) := by
  have hjq : (i:ℚ) < j := by exact_mod_cast hij
  refine ⟨ne_of_lt hjq, ne_of_lt (partial_strict hpos hij), ?_⟩
  obtain ⟨m, hm⟩ := slopeSquare hw hij (by omega)
  have hne : ((j:ℚ)-i) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hjq)
  have h := (div_eq_iff hne).mp hm
  refine ⟨((j:ℚ)-i)*m, ?_⟩
  rw [h]
  ring

/-- A run of M+2 graph points and the square AP bound force its denominator constant. -/
theorem mobius_affine_of_run {a : ℕ → ℤ} {K M s : ℕ} (hw : WindowSquare K a)
    (hpos : ∀ n, 0 < a n) (hap : NoAP M) (hK : M+1 ≤ K)
    {A B C D : ℚ} (_hdet : A*D-B*C ≠ 0)
    (hg : ∀ j ≤ M+1, C * ((s+j : ℕ):ℚ)+D ≠ 0 ∧
      prefixSum a (s+j) * (C*((s+j : ℕ):ℚ)+D)= A*((s+j : ℕ):ℚ)+B) :
    C = 0 := by
  let e := s+M+1
  let den : ℕ → ℚ := fun i => C*(i:ℚ)+D
  have hde : den e ≠ 0 := by
    simpa [den, e, Nat.add_assoc] using (hg (M+1) (by omega)).1
  have hge : prefixSum a e * den e = A*(e:ℚ)+B := by
    simpa [den, e, Nat.add_assoc] using (hg (M+1) (by omega)).2
  have hdi (i : ℕ) (hi : i ≤ M) : den (s+i) ≠ 0 := (hg i (by omega)).1
  have hall (i : ℕ) (hi : i ≤ M) :
      ∃ m : ℚ, m ≠ 0 ∧ m^2 * den (s+i) = (A*D-B*C)/den e := by
    have hlt : s+i < e := by dsimp [e]; omega
    have hltq : ((s+i : ℕ):ℚ) < e := by exact_mod_cast hlt
    obtain ⟨m, hm⟩ := slopeSquare hw hlt (by dsimp [e]; omega)
    have hdiff : prefixSum a e - prefixSum a (s+i) =
      ((e:ℚ)-((s+i:ℕ):ℚ))*m^2 := by
      have th := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hltq))).mp hm
      rw [th]
      ring
    have hmne : m ≠ 0 := by
      intro hh
      rw [hh] at hdiff
      simp at hdiff
      have hstrict := partial_strict hpos hlt
      linarith
    have hgi := (hg i (by omega)).2
    change prefixSum a (s+i) * den (s+i) = _ at hgi
    have hid : (prefixSum a e - prefixSum a (s+i)) * (den (s+i) * den e) =
      (A*D-B*C)*((e:ℚ)-((s+i:ℕ):ℚ)) := by
      calc
        _ = (prefixSum a e * den e) * den (s+i) -
            (prefixSum a (s+i) * den (s+i)) * den e := by ring
        _ = _ := by rw [hge, hgi]; dsimp [den]; ring
    rw [hdiff] at hid
    have hcancel : ((e:ℚ)-((s+i:ℕ):ℚ)) *
      (m^2 * den (s+i) * den e - (A*D-B*C)) = 0 := by linear_combination hid
    have hmul : m^2 * den (s+i) * den e = A*D-B*C := by
      exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left (sub_ne_zero.mpr (ne_of_gt hltq)))
    exact ⟨m, hmne, (eq_div_iff hde).mpr hmul⟩
  obtain ⟨m0, hm0, heq0⟩ := hall 0 (by omega)
  have hds : den s ≠ 0 := by simpa using hdi 0 (by omega)
  have heq0' : m0^2 * den s = (A*D-B*C)/den e := by simpa using heq0
  have hsq (i : ℕ) (hi : i ≤ M) :
      IsSquare (den s * den (s+i)) := by
    obtain ⟨m, hm, heq⟩ := hall i hi
    refine ⟨den s * m0 / m, ?_⟩
    have h : den (s+i) = (m0^2 * den s) / m^2 := by
      apply (eq_div_iff (pow_ne_zero 2 hm)).2
      rw [mul_comm (den (s+i))]
      exact heq.trans heq0'.symm
    rw [h]
    ring
  have hzer := hap (den s * den s) (den s * C) (fun i hi => by
    convert hsq i hi using 1
    dsimp [den]
    push_cast
    ring)
  exact (mul_eq_zero.mp hzer).resolve_left hds


/-- Arithmetic propagation: D is any positive common multiple of 1,...,M. -/
theorem adjacent_of_noAP {M D : ℕ} (hap : NoAP M) (hD : 0 < D)
    (hdiv : ∀ j, 0 < j → j ≤ M → j ∣ D) (m v : ℤ)
    (hm : IsSquare (m : ℚ))
    (hav : ∀ k : ℕ, 0 < k → k ≤ D → IsSquare ((m:ℚ) + ((v:ℚ)-m)/k)) :
    v = m := by
  have hDq : (D:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hz := hap (m:ℚ) (((v:ℚ)-m)/D) (fun j hj => by
    by_cases h : j = 0
    · simpa [h] using hm
    · obtain ⟨k,hk⟩ := hdiv j (by omega) hj
      have hkp : 0 < k := by
        by_contra! h
        have he : k = 0 := by omega
        simp [he] at hk
        omega
      have hkle : k ≤ D := by
        rw [hk]
        exact Nat.le_mul_of_pos_left k (by omega)
      have heq : (D:ℚ) = (j:ℚ)*(k:ℚ) := by exact_mod_cast hk
      have hkq : (k:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hkp)
      have hh := hav k hkp hkle
      convert hh using 1
      field_simp
      rw [heq]
      ring)
  have hz' : (v:ℚ)-m=0 := (div_eq_zero_iff.mp hz).resolve_right hDq
  exact_mod_cast (sub_eq_zero.mp hz')

theorem neighbor_from_sum {a : ℕ → ℤ} {K M D : ℕ} (hw : WindowSquare K a)
    (hap : NoAP M) (hD : 0 < D) (hDK : D ≤ K)
    (hdiv : ∀ j, 0 < j → j ≤ M → j ∣ D) (m v : ℤ) (hm : IsSquare (m:ℚ))
    (hsum : ∀ k : ℕ, 0 < k → k ≤ D → ∃ n : ℕ,
      ∑ i ∈ Finset.range k, a (n+i) = (k:ℤ)*m+v-m) :
    v = m := by
  apply adjacent_of_noAP hap hD hdiv m v hm
  intro k hk hkD
  obtain ⟨n, hsum⟩ := hsum k hk hkD
  obtain ⟨u, hu⟩ := hw n k (by omega) (by omega)
  have h : (k:ℚ)*m+v-m = (k:ℚ)*(u:ℚ)^2 := by exact_mod_cast (hsum.symm.trans hu)
  have hkq : (k:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  refine ⟨(u:ℚ), ?_⟩
  field_simp
  nlinarith

theorem constant_tail_of_run {a : ℕ → ℤ} {K M D s : ℕ} (hw : WindowSquare K a)
    (hap : NoAP M) (hD : 2 ≤ D) (hDK : D ≤ K)
    (hdiv : ∀ j, 0 < j → j ≤ M → j ∣ D)
    (m : ℤ) (hrun : ∀ i < D-1, a (s+i)=m) :
    ∀ n, a n=m := by
  have hm : IsSquare (m:ℚ) := by
    rw [← hrun 0 (by omega)]
    exact Rat.isSquare_intCast_iff.mpr (termSquare hw (by omega) _)
  have hright (n : ℕ) (hn : ∀ i < D-1, a (n+i)=m) : a (n+D-1)=m := by
    apply neighbor_from_sum hw hap (by omega : 0<D) hDK hdiv m _ hm
    intro k hk hkD
    let start := n+D-k
    refine ⟨start, ?_⟩
    have hk' : k = (k-1)+1 := by omega
    have hsingle : a (start+(k-1))=a (n+D-1) := by congr 1; dsimp [start]; omega
    have hh : ∑ i ∈ Finset.range (k-1), a (start+i) = ((k-1:ℕ):ℤ)*m := by
      calc
        _ = ∑ i ∈ Finset.range (k-1), m := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          have he : start+i=n+(D-k+i) := by dsimp [start]; omega
          rw [he, hn _ (by omega)]
        _ = _ := by simp
    conv_lhs => rw [hk', Finset.sum_range_succ, hh, hsingle]
    have he : ((k-1:ℕ):ℤ) = (k:ℤ)-1 := by omega
    rw [he]
    ring
  have hleft (n : ℕ) (hn : ∀ i < D-1, a (n+1+i)=m) : a n=m := by
    apply neighbor_from_sum hw hap (by omega : 0<D) hDK hdiv m _ hm
    intro k hk hkD
    refine ⟨n, ?_⟩
    have hk' : k=(k-1)+1 := by omega
    have hh : ∑ i ∈ Finset.range (k-1), a (n+(i+1)) = ((k-1:ℕ):ℤ)*m := by
      calc
        _ = ∑ i ∈ Finset.range (k-1), m := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [show n+(i+1)=n+1+i by omega, hn _ (by omega)]
        _ = _ := by simp
    conv_lhs => rw [hk', Finset.sum_range_succ', hh]
    have he : ((k-1:ℕ):ℤ) = (k:ℤ)-1 := by omega
    rw [he]
    simp
    ring
  have hr : ∀ t, ∀ i < D-1, a (s+t+i)=m := by
    intro t
    induction t with
    | zero => simpa using hrun
    | succ t ih =>
      intro i hi
      by_cases h : i+1 < D-1
      · simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih (i+1) h
      · have he : s+(t+1)+i=s+t+D-1 := by omega
        rw [he]
        exact hright (s+t) ih
  have htail : ∀ n ≥ s, a n=m := by
    intro n hn
    have hh := hr (n-s) 0 (by omega)
    have he : s+(n-s)+0=n := by omega
    rwa [he] at hh
  have hback (t : ℕ) : ∀ n ≥ s-t, a n=m := by
    induction t with
    | zero => simpa using htail
    | succ t ih =>
      intro n hn
      by_cases h : s-t ≤ n
      · exact ih n h
      · apply hleft n
        intro i hi
        exact ih (n+1+i) (by omega)
  intro n
  exact hback s n (by omega)

/-- Full arithmetic implication for all n, with the geometric proposition and AP theorem
    explicit as hypotheses.  For M=3 and D=6, this implements the original finite K argument. -/
theorem main_of_geometry_AP {H M D K : ℕ}
    (hgeo : NearMobius H) (hap : NoAP M) (hD : 2 ≤ D)
    (hdiv : ∀ j, 0 < j → j ≤ M → j ∣ D)
    (hHK : H ≤ K) (hK : 5*max (M+2) D ≤ K+1) :
    0 < K ∧ ∀ a : ℕ → ℤ, WindowSquare K a → ∀ n, a n=a 0 := by
  let R := max (M+2) D
  have hR : 0 < R := by dsimp [R]; omega
  have hDR : D ≤ R := le_max_right _ _
  have hMR : M+2 ≤ R := le_max_left _ _
  have hDK : D ≤ K := by change 5*R ≤ K+1 at hK; omega
  refine ⟨by omega, ?_⟩
  intro a hw
  rcases zero_or_positive hw (by omega) with hz | hp
  · intro n; rw [hz n,hz 0]
  obtain ⟨A,B,C,E,hdet,bad,hbad,hgraph⟩ :=
    hgeo K hHK (fun i => (i:ℚ)) (prefixSum a) (fun i j hij hj => partial_points hw hp i j hij hj)
  obtain ⟨t,ht,htgood⟩ := goodRun bad hbad R hR
  let s := t*R
  have hseg (j : ℕ) (hj : j < R) :
      C*((s+j:ℕ):ℚ)+E ≠ 0 ∧
      prefixSum a (s+j)*(C*((s+j:ℕ):ℚ)+E)=A*((s+j:ℕ):ℚ)+B := by
    have htr : t*R+R ≤ 5*R := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    exact hgraph (s+j) (by dsimp [s]; omega) (htgood j hj)
  have hC : C=0 := mobius_affine_of_run hw hp hap (by omega) hdet
    (fun j hj => hseg j (by omega))
  subst C
  have hE : E ≠ 0 := by
    simpa using (hseg 0 hR).1
  have hline (j : ℕ) (hj : j < R) :
      prefixSum a (s+j)*E=A*((s+j:ℕ):ℚ)+B := by simpa using (hseg j hj).2
  have hterm (j : ℕ) (hj : j < D-1) : (a (s+j):ℚ)*E=A := by
    have h1 := hline j (by omega)
    have h2 := hline (j+1) (by omega)
    have h3 := partial_succ a (s+j)
    rw [show s+(j+1)=s+j+1 by omega] at h2
    push_cast at h1 h2
    linear_combination h2-h1-h3*E
  have hrun (j : ℕ) (hj : j < D-1) : a (s+j)=a s := by
    have he : ((a (s+j):ℚ)-(a s:ℚ))*E=0 := by
      have h0 := hterm 0 (by omega)
      simp at h0
      linear_combination hterm j hj - h0
    have hh : (a (s+j):ℚ)=(a s:ℚ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hE)
    exact_mod_cast hh
  have hc := constant_tail_of_run hw hap hD hDK hdiv _ hrun
  intro n
  exact (hc n).trans (hc 0).symm

/-- The only unproved hypothesis of this reduction is the precise rational-point geometry.
    We derive the necessary (long) square-AP bound from the same hypothesis. -/
theorem main_of_geometry (H : ℕ) (hgeo : NearMobius H) : OfficialTarget := by
  let M := 2*max H 19
  let D := M.factorial
  let K := max H (5*max (M+2) D)
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hD : 2 ≤ D := by
    exact hM.trans (Nat.self_le_factorial M)
  have hdiv (j : ℕ) (hj : 0<j) (hjM : j ≤ M) : j ∣ D := Nat.dvd_factorial hj hjM
  exact ⟨K, main_of_geometry_AP hgeo (noAP_of_geometry H hgeo) hD hdiv
    (le_max_left _ _) (by dsimp [K]; omega)⟩

#print axioms main_of_geometry_AP
#print axioms main_of_geometry

/-- The bidegree inequality obtained from the ten marked fibers and genus formula. -/
theorem bidegree_one (b S : ℕ) (hb : 1 ≤ b)
    (hS : 6*b ≤ S)
    (hgenus : (S:ℚ)^2/10-S ≤ 2*((b:ℚ)-1)^2) : b = 1 := by
  by_contra hn
  have hb2 : (2:ℚ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have hs : 6*(b:ℚ) ≤ S := by exact_mod_cast hS
  have hprod := mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ (S:ℚ)+6*(b:ℚ)-10 by linarith)
  have hpoly : 0 ≤ ((b:ℚ)-2)^2 := sq_nonneg _
  nlinarith

/-- Original K=H route, with the independent Fermat–Euler theorem explicit. -/
theorem main_at_original_bound (H : ℕ) (hgeo : NearMobius H) (hH : 29 ≤ H)
    (hFermat : NoAP 3) :
    0 < H ∧ ∀ a : ℕ → ℤ, WindowSquare H a → ∀ n, a n=a 0 := by
  apply main_of_geometry_AP (M := 3) (D := 6) hgeo hFermat (by omega)
  · intro j hj hj3
    rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl | rfl | rfl <;> decide
  · exact le_rfl
  · norm_num; omega

/-- This is an implication to the literal Lean target published by Left to Solve. -/
theorem reduction_to_official_target (h : ∃ H : ℕ, NearMobius H) :
    ∃ K : ℕ, 0 < K ∧ ∀ a : ℕ → ℤ,
      (∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) →
        ∀ n, a n = a 0 := by
  obtain ⟨H,hH⟩ := h
  exact main_of_geometry H hH

#print axioms bidegree_one
#print axioms main_at_original_bound
#print axioms reduction_to_official_target

end MO152689






namespace MO152689

/-- Clearing denominators reduces an ascending rational square AP to the
    already verified natural-number Fermat–Euler theorem. -/
theorem noAP3_positive (q r : ℚ) (hr : 0 < r)
    (hs : ∀ i : ℕ, i ≤ 3 → IsSquare (q+r*(i:ℚ))) : False := by
  let L : ℤ := (q.den:ℤ)*r.den
  let b : ℤ := q.num * (r.den:ℤ) * L
  let d : ℤ := r.num * (q.den:ℤ) * L
  have hqd : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hrd : (r.den:ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hqnum : (q.num:ℚ) = q*(q.den:ℚ) := (div_eq_iff hqd).mp q.num_div_den
  have hrnum : (r.num:ℚ) = r*(r.den:ℚ) := (div_eq_iff hrd).mp r.num_div_den
  have hL : 0 < (L:ℚ) := by
    dsimp [L]
    push_cast
    exact mul_pos (by exact_mod_cast q.den_pos) (by exact_mod_cast r.den_pos)
  have hb : (b:ℚ) = (L:ℚ)^2*q := by
    dsimp [b,L]
    push_cast
    rw [hqnum]
    ring
  have hd : (d:ℚ) = (L:ℚ)^2*r := by
    dsimp [d,L]
    push_cast
    rw [hrnum]
    ring
  have hdp : 0 < d := by
    have h : 0 < (d:ℚ) := by rw [hd]; positivity
    exact_mod_cast h
  have hall (i : ℕ) (hi : i ≤ 3) : IsSquare (b+d*(i:ℤ)) := by
    apply Rat.isSquare_intCast_iff.mp
    have h : ((b+d*(i:ℤ):ℤ):ℚ) = (L:ℚ)^2*(q+r*(i:ℚ)) := by
      push_cast
      rw [hb,hd]
      ring
    rw [h]
    obtain ⟨u,hu⟩ := hs i hi
    refine ⟨(L:ℚ)*u, ?_⟩
    rw [hu]
    ring
  obtain ⟨a0,ha0⟩ := hall 0 (by omega)
  obtain ⟨a1,ha1⟩ := hall 1 (by omega)
  obtain ⟨a2,ha2⟩ := hall 2 (by omega)
  obtain ⟨a3,ha3⟩ := hall 3 (by omega)
  have habs (a : ℤ) : ((a.natAbs:ℕ):ℤ)^2 = a^2 := by rw [Int.natCast_natAbs, sq_abs]
  have hdcast : (d.toNat:ℤ)=d := Int.toNat_of_nonneg (by omega)
  have he1 : (a1.natAbs:ℤ)^2 = (a0.natAbs:ℤ)^2 + (d.toNat:ℤ) := by
    rw [habs, habs, hdcast]
    norm_num at ha0 ha1
    nlinarith
  have he2 : (a2.natAbs:ℤ)^2 = (a1.natAbs:ℤ)^2 + (d.toNat:ℤ) := by
    rw [habs, habs, hdcast]
    norm_num at ha1 ha2
    nlinarith
  have he3 : (a3.natAbs:ℤ)^2 = (a2.natAbs:ℤ)^2 + (d.toNat:ℤ) := by
    rw [habs, habs, hdcast]
    norm_num at ha2 ha3
    nlinarith
  exact OMAErdos782.no_four_squares_ap
    (w := a0.natAbs) (x := a1.natAbs) (y := a2.natAbs) (z := a3.natAbs) (d := d.toNat)
    (by omega) (by exact_mod_cast he1) (by exact_mod_cast he2) (by exact_mod_cast he3)

/-- Fermat–Euler over ℚ, using the imported proof over ℕ. -/
theorem noAP3 : NoAP 3 := by
  intro q r hs
  by_contra hr
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · apply noAP3_positive (q+3*r) (-r) (by linarith)
    intro i hi
    have h : (q+3*r)+(-r)*(i:ℚ) = q+r*((3-i:ℕ):ℚ) := by
      rw [Nat.cast_sub hi]
      ring
    rw [h]
    exact hs _ (by omega)
  · exact noAP3_positive q r hpos hs

/-- Original bound, sole missing hypothesis hgeo. -/
theorem original_bound_of_geometry (H : ℕ) (hgeo : NearMobius H) (hH : 29 ≤ H) :
    0 < H ∧ ∀ a : ℕ → ℤ,
      (∀ n k : ℕ, 1 ≤ k → k ≤ H → ∃ m : ℤ, ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) →
        ∀ n, a n = a 0 :=
  main_at_original_bound H hgeo hH noAP3

#print axioms noAP3
#print axioms original_bound_of_geometry

end MO152689



namespace MO152689

open Finset
open scoped BigOperators

private theorem card_cover_bound {V : Finset ℕ} {F : Finset (Finset ℕ)}
    {f : Finset ℕ → Finset ℕ} {B c : ℕ}
    (hF : F.card ≤ B) (hcov : V ⊆ F.biUnion f)
    (hsmall : ∀ S ∈ F, (f S).card ≤ c) : V.card ≤ c*B := by
  calc
    V.card ≤ (F.biUnion f).card := card_le_card hcov
    _ ≤ ∑ S ∈ F, (f S).card := card_biUnion_le
    _ ≤ ∑ S ∈ F, c := sum_le_sum hsmall
    _ = c*F.card := by simp [mul_comm]
    _ ≤ c*B := Nat.mul_le_mul_left _ hF

/-- The set-theoretic gluing step from the nine-anchor theorem.
    Every piece is a singleton or a full graph-incidence set meeting at least five anchors. -/
theorem four_exceptions_of_anchor_cover (U : Finset ℕ) (G : Set (Finset ℕ)) (B : ℕ)
    (hB : 0 < B) (hU : 10*B ≤ U.card)
    (hsub : ∀ T ∈ G, T ⊆ U)
    (hint : ∀ S ∈ G, ∀ T ∈ G, S ≠ T → (S ∩ T).card ≤ 2)
    (hlocal : ∀ A ⊆ U, A.card=9 →
      ∃ F : Finset (Finset ℕ), F.card ≤ B ∧ U ⊆ F.biUnion id ∧
        ∀ S ∈ F, S.card ≤ 1 ∨ (S ∈ G ∧ 5 ≤ (S ∩ A).card)) :
    ∃ T ∈ G, (U \ T).card ≤ 4 := by
  classical
  have hU9 : 9 ≤ U.card := by omega
  obtain ⟨A,hAU,hA9⟩ := exists_subset_card_eq hU9
  obtain ⟨F,hF,hcov,hpieces⟩ := hlocal A hAU hA9
  have hlarge : ∃ T ∈ F, 10 ≤ T.card := by
    by_contra! h
    have hbound := card_cover_bound (f:=id) (c:=9) hF hcov
      (fun S hS => by simpa using (Nat.le_of_lt_succ (h S hS)))
    omega
  obtain ⟨T,hTF,hT10⟩ := hlarge
  have hTG : T ∈ G := by
    rcases hpieces T hTF with h | h
    · omega
    · exact h.1
  have hTU := hsub T hTG
  obtain ⟨A',hA'T,hA'9⟩ := exists_subset_card_eq (show 9 ≤ T.card by omega)
  obtain ⟨F',hF',hc',hp'⟩ := hlocal A' (hA'T.trans hTU) hA'9
  have hout : (U \ T).card ≤ B := by
    have hcov' : U \ T ⊆ F'.biUnion (fun S => S \ T) := by
      intro i hi
      obtain ⟨hiU,hiT⟩ := mem_sdiff.mp hi
      obtain ⟨S,hSF,hiS⟩ := mem_biUnion.mp (hc' hiU)
      exact mem_biUnion.mpr ⟨S,hSF,mem_sdiff.mpr ⟨hiS,hiT⟩⟩
    have hsmall : ∀ S ∈ F', (S \ T).card ≤ 1 := by
      intro S hS
      rcases hp' S hS with hs | ⟨hSG,h5⟩
      · exact (card_le_card sdiff_subset).trans hs
      · by_cases hST : S = T
        · simp [hST]
        · have h2 := hint S hSG T hTG hST
          have hle : (S∩A').card ≤ (S∩T).card := card_le_card (by
            intro i hi
            exact mem_inter.mpr ⟨(mem_inter.mp hi).1,hA'T (mem_inter.mp hi).2⟩)
          omega
    simpa using card_cover_bound (c:=1) hF' hcov' hsmall
  have hTbig : 9*B ≤ T.card := by
    have h := card_sdiff_add_card_eq_card hTU
    omega
  have hanchors (A'' : Finset ℕ) (hA''U : A'' ⊆ U) (hA''9 : A''.card=9) :
      5 ≤ (T∩A'').card := by
    obtain ⟨F'',hF'',hc'',hp''⟩ := hlocal A'' hA''U hA''9
    have hTF'' : T ∈ F'' := by
      by_contra hn
      have hcov'' : T ⊆ F''.biUnion (fun S => S∩T) := by
        intro i hi
        obtain ⟨S,hSF,hiS⟩ := mem_biUnion.mp (hc'' (hTU hi))
        exact mem_biUnion.mpr ⟨S,hSF,mem_inter.mpr ⟨hiS,hi⟩⟩
      have hsmall : ∀ S ∈ F'', (S∩T).card ≤ 2 := by
        intro S hS
        rcases hp'' S hS with hs | ⟨hSG,_⟩
        · have hh := card_le_card (inter_subset_left : S∩T ⊆ S)
          omega
        · exact hint S hSG T hTG (fun he => hn (he ▸ hS))
      have hh := card_cover_bound hF'' hcov'' hsmall
      omega
    rcases hp'' T hTF'' with hs | h
    · omega
    · exact h.2
  refine ⟨T,hTG,?_⟩
  by_contra! hn
  obtain ⟨Z,hZ,hZ5⟩ := exists_subset_card_eq (show 5 ≤ (U\T).card by omega)
  obtain ⟨A'',hZA,hAU'',hA''9⟩ := exists_subsuperset_card_eq
    (hZ.trans sdiff_subset) (show Z.card ≤ 9 by omega) hU9
  have hsubset : Z ⊆ A''\T := by
    intro i hi
    exact mem_sdiff.mpr ⟨hZA hi,(mem_sdiff.mp (hZ hi)).2⟩
  have h5off := card_le_card hsubset
  have h5on := hanchors A'' hAU'' hA''9
  have hadd := card_sdiff_add_card_inter A'' T
  rw [inter_comm A'' T] at hadd
  omega

/-- Full incidence set of a nonconstant fractional linear function on U. -/
def MobiusIncidence (U : Finset ℕ) (x y : ℕ → ℚ) (S : Finset ℕ) : Prop :=
  ∃ A B C D : ℚ, A*D-B*C ≠ 0 ∧
    S = U.filter (fun i => C*x i+D ≠ 0 ∧ y i*(C*x i+D)=A*x i+B)

private theorem cross_zero_implies_incidence {A B C D E F G H x y : ℚ}
    (hdet : E*H-F*G ≠ 0)
    (hcross : (A*x+B)*(G*x+H)=(E*x+F)*(C*x+D))
    (hden : C*x+D ≠ 0) (hval : y*(C*x+D)=A*x+B) :
    G*x+H ≠ 0 ∧ y*(G*x+H)=E*x+F := by
  have hz : (y*(G*x+H)-(E*x+F))*(C*x+D)=0 := by
    linear_combination hcross + hval*(G*x+H)
  have hval' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hden)
  refine ⟨?_,hval'⟩
  intro h
  have hnum : E*x+F=0 := by rw [h, mul_zero] at hval'; exact hval'.symm
  apply hdet
  linear_combination E*h - G*hnum

/-- Two different incidence sets meet in at most two points. -/
theorem mobius_incidence_inter_le_two {U S T : Finset ℕ} {x y : ℕ → ℚ}
    (hx : ∀ i ∈ U, ∀ j ∈ U, x i=x j → i=j)
    (hS : MobiusIncidence U x y S) (hT : MobiusIncidence U x y T) (hST : S ≠ T) :
    (S∩T).card ≤ 2 := by
  classical
  obtain ⟨A,B,C,D,hdetS,rfl⟩ := hS
  obtain ⟨E,F,G,H,hdetT,rfl⟩ := hT
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := Finset.two_lt_card_iff.mp h
  have hUi : i ∈ U := (mem_filter.mp (mem_inter.mp hi).1).1
  have hUj : j ∈ U := (mem_filter.mp (mem_inter.mp hj).1).1
  have hUk : k ∈ U := (mem_filter.mp (mem_inter.mp hk).1).1
  have hxi : x i ≠ x j := fun e => hij (hx i hUi j hUj e)
  have hxk : x i ≠ x k := fun e => hik (hx i hUi k hUk e)
  have hxjk : x j ≠ x k := fun e => hjk (hx j hUj k hUk e)
  let p := A*G-E*C
  let q := A*H+B*G-E*D-F*C
  let r := B*H-F*D
  have hzero (l : ℕ) (hl : l ∈ U.filter (fun l => C*x l+D ≠ 0 ∧ y l*(C*x l+D)=A*x l+B) ∩
      U.filter (fun l => G*x l+H ≠ 0 ∧ y l*(G*x l+H)=E*x l+F)) :
      p*(x l)^2+q*x l+r=0 := by
    have hl1 := (mem_filter.mp (mem_inter.mp hl).1).2.2
    have hl2 := (mem_filter.mp (mem_inter.mp hl).2).2.2
    dsimp [p,q,r]
    linear_combination hl2*(C*x l+D)-hl1*(G*x l+H)
  have hi' := hzero i hi
  have hj' := hzero j hj
  have hk' := hzero k hk
  have hfac (u v : ℚ) (hu : p*u^2+q*u+r=0) (hv : p*v^2+q*v+r=0) (hne : u≠v) :
      p*(u+v)+q=0 := by
    have he : (u-v)*(p*(u+v)+q)=0 := by linear_combination hu-hv
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  have h1 := hfac (x i) (x j) hi' hj' hxi
  have h2 := hfac (x i) (x k) hi' hk' hxk
  have hp : p=0 := by
    have he : p*(x j-x k)=0 := by linear_combination h1-h2
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hxjk)
  have hq : q=0 := by simpa [hp] using h1
  have hr : r=0 := by simpa [hp,hq] using hi'
  have hcross (v : ℚ) : (A*v+B)*(G*v+H)=(E*v+F)*(C*v+D) := by
    dsimp [p] at hp
    dsimp [q] at hq
    dsimp [r] at hr
    linear_combination hp*v^2+hq*v+hr
  apply hST
  ext l
  simp only [mem_filter]
  constructor
  · rintro ⟨hU,hd,hv⟩
    exact ⟨hU,cross_zero_implies_incidence hdetT (hcross _) hd hv⟩
  · rintro ⟨hU,hd,hv⟩
    exact ⟨hU,cross_zero_implies_incidence hdetS (hcross _).symm hd hv⟩

/-- The precise remaining geometric input: for each nine anchors, a uniform
    cover of its square-slope points by singletons and full Möbius incidence sets. -/
def NineAnchorCover (P : ℕ) : Prop :=
  ∀ (N : ℕ), 10*P ≤ N+1 → ∀ (x y : ℕ → ℚ),
    (∀ i j : ℕ, i < j → j ≤ N →
      x i ≠ x j ∧ y i ≠ y j ∧ IsSquare ((x j-x i)*(y j-y i))) →
    ∀ A ⊆ Finset.range (N+1), A.card=9 →
      ∃ F : Finset (Finset ℕ), F.card ≤ P ∧ Finset.range (N+1) ⊆ F.biUnion id ∧
      ∀ S ∈ F, S.card ≤ 1 ∨ (MobiusIncidence (Finset.range (N+1)) x y S ∧ 5 ≤ (S∩A).card)

theorem geometry_of_nine_anchor_cover (P : ℕ) (hP : 0 < P) (h : NineAnchorCover P) :
    NearMobius (10*P) := by
  classical
  intro N hN x y hs
  let U := Finset.range (N+1)
  let G : Set (Finset ℕ) := {S | MobiusIncidence U x y S}
  have hU : 10*P ≤ U.card := by simp [U]; omega
  have hsub (T : Finset ℕ) (hT : T ∈ G) : T ⊆ U := by
    obtain ⟨A,B,C,D,_,rfl⟩ := hT
    exact filter_subset _ _
  have hx (i : ℕ) (hi : i ∈ U) (j : ℕ) (hj : j ∈ U) (he : x i=x j) : i=j := by
    have hi' : i ≤ N := by simpa [U, Nat.lt_succ_iff] using hi
    have hj' : j ≤ N := by simpa [U, Nat.lt_succ_iff] using hj
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · exact (hs i j hlt hj').1 he
    · exact (hs j i hlt hi').1 he.symm
  obtain ⟨T,hT,hbad⟩ := four_exceptions_of_anchor_cover U G P hP hU hsub
    (fun S hS T hT hne => mobius_incidence_inter_le_two hx hS hT hne)
    (h N (by omega) x y hs)
  obtain ⟨A,B,C,D,hdet,hT⟩ := hT
  refine ⟨A,B,C,D,hdet,U\T,hbad,?_⟩
  intro i hi hnot
  have hiU : i ∈ U := by simp [U]; omega
  have hiT : i ∈ T := by
    by_contra hn
    exact hnot (mem_sdiff.mpr ⟨hiU,hn⟩)
  rw [hT] at hiT
  exact (mem_filter.mp hiT).2

theorem reduction_to_nine_anchor_cover (P : ℕ) (hP : 0 < P) (h : NineAnchorCover P) :
    OfficialTarget :=
  main_of_geometry _ (geometry_of_nine_anchor_cover P hP h)

#print axioms four_exceptions_of_anchor_cover
#print axioms mobius_incidence_inter_le_two
#print axioms geometry_of_nine_anchor_cover
#print axioms reduction_to_nine_anchor_cover
end MO152689


namespace MO152689

/-- Original explicit bound, with the remaining nine-anchor input exposed. -/
theorem third_round_bound (h : NineAnchorCover (ack 23 12)) :
    0 < 10 * ack 23 12 ∧ ∀ a : ℕ → ℤ,
      (∀ n k : ℕ, 1 ≤ k → k ≤ 10 * ack 23 12 → ∃ m : ℤ,
        ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) →
        ∀ n, a n = a 0 := by
  have hA : 23 < ack 23 12 := lt_ack_left 23 12
  exact original_bound_of_geometry _ (geometry_of_nine_anchor_cover _ (by omega) h) (by omega)

/-- Explicit single-gap reduction to the exact Left to Solve proposition. -/
theorem third_round_reduction (h : NineAnchorCover (ack 23 12)) :
    ∃ K : ℕ, 0 < K ∧ ∀ a : ℕ → ℤ,
      (∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
        ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) →
        ∀ n, a n = a 0 :=
  ⟨10 * ack 23 12, third_round_bound h⟩

#print axioms third_round_bound
#print axioms third_round_reduction

end MO152689
