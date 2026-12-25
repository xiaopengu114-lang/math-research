import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- OEIS A225106. Integration and abc-to-integer proof by @xiaopengu114-lang with OpenAI Codex.
Upstream source: https://github.com/lefttosolve2/open-math-agents (Apache-2.0).
Statement @luciusacarr #19095, reduction @NONO6202 #207689, H1 @charlesbreeze #340006.
Adapted by turning the source goal into a Prop and inlining the two proof modules.
ABCInput follows OpenAI ClassicalABC, using a local radical. The elementary
pairwise-coprime argument also follows MIT's ClassicalABCBridge.lean. -/



/-!
# A225106: Prime powers (A025475) that can be represented as a sum of two distinct prime powers.

Source: https://oeis.org/A225106
Credit: @luciusacarr

The entry records one conjecture (Alex Ratushnyak, Feb 03 2020): the sequence is finite. Its
known terms are 9, 25, 81, 125, 512, 5041 (9 = 8 + 1, 25 = 16 + 9, 81 = 32 + 49, 125 = 121 + 4,
512 = 169 + 343, 5041 = 128 + 4913); the next term, if it exists, is bigger than 2^64.

Reading of the source:
* "Prime powers" are the terms of A025475: `1` and the numbers `p^m` with `p` prime and `m ≥ 2`
  (primes themselves are excluded). The example 9 = 8 + 1 shows that `1` counts as a summand.
* `n` is a term if `n` is in A025475 and `n = a + b` with `a ≠ b` both in A025475. With this
  reading the terms below `10^6` are exactly the listed ones.
-/

namespace OMA.S_oeis_a225106

/-- `n` is in A025475: `n = 1` or `n = p^m` with `p` prime and `m ≥ 2`. -/
def IsA025475 (n : ℕ) : Prop := n = 1 ∨ ∃ p m : ℕ, p.Prime ∧ 2 ≤ m ∧ n = p ^ m

def Goal : Prop :=
    {n : ℕ | IsA025475 n ∧ ∃ a b : ℕ, a ≠ b ∧ IsA025475 a ∧ IsA025475 b ∧ n = a + b}.Finite

end OMA.S_oeis_a225106



/-!
# A225106 via an abc estimate and a prime-square exception

A common prime in the summands would make all three terms powers of
that prime, impossible for distinct summands. Exactly one term is even.
After removing its radical 2, the other two radicals have product at
most n^(5/6), except for two prime squares. The latter either sum to a
multiple of four (impossible here) or differ by a power of two.
The abc estimate is a hypothesis. All exponent comparisons use integers.
-/

namespace OMA.R_oeis_a225106_R1

open OMA.S_oeis_a225106

def radical (n : ℕ) := n.primeFactors.prod id

theorem radical_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    radical (m*n) ≤ radical m * radical n := by
  unfold radical
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

lemma rad_pp {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : radical (p^k) = p := by
  simp [radical, Nat.primeFactors_pow p hk, hp.primeFactors]

/-- The exceptional difference of prime squares. -/
def H1 : Prop :=
  ∀ p q k : ℕ, p.Prime → q.Prime → 2 ≤ k → p^2 + 2^k = q^2 → q ≤ 5

/-- The abc bound at exponent 7/6, with an unspecified constant. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (a+b)^6 ≤ C * (radical (a*b*(a+b)))^7

lemma positive {a : ℕ} (ha : IsA025475 a) : 0 < a := by
  rcases ha with rfl | ⟨p,m,hp,_,rfl⟩
  · decide
  · exact pow_pos hp.pos _

lemma pure {a p : ℕ} (ha : IsA025475 a) (hp : p.Prime) (h : p ∣ a) :
    ∃ m : ℕ, 2 ≤ m ∧ a = p^m := by
  rcases ha with rfl | ⟨q,m,hq,hm,rfl⟩
  · exact (hp.not_dvd_one h).elim
  have ep := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
  exact ⟨m,hm,by rw [ep]⟩

lemma no_sum {p i j k : ℕ} (hp : p.Prime) (lt : p^i < p^j)
    (eq : p^i + p^j = p^k) : False := by
  have jk : j < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by
    rw [← eq]; exact Nat.lt_add_of_pos_left (pow_pos hp.pos _))
  have h := Nat.pow_le_pow_right hp.pos jk
  rw [pow_succ, ← eq] at h
  nlinarith [Nat.mul_le_mul_left (p^j) hp.two_le]

lemma coprime {a b : ℕ} (ha : IsA025475 a) (hb : IsA025475 b)
    (hn : IsA025475 (a+b)) (ne : a ≠ b) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp pa pb
  obtain ⟨i,_,hi⟩ := pure ha hp pa
  obtain ⟨j,_,hj⟩ := pure hb hp pb
  obtain ⟨k,_,hk⟩ := pure hn hp (dvd_add pa pb)
  rw [hi,hj] at ne hk
  rcases lt_or_gt_of_ne ne with h | h
  · exact no_sum hp h hk
  · exact no_sum hp h ((add_comm _ _).trans hk)

lemma estimates {a : ℕ} (ha : IsA025475 a) :
    (radical a)^2 ≤ a ∧ ((radical a)^3 ≤ a ∨ ∃ p : ℕ, p.Prime ∧ a = p^2) := by
  rcases ha with rfl | ⟨p,m,hp,hm,rfl⟩
  · simp [radical]
  rw [rad_pp hp (by omega : m ≠ 0)]
  refine ⟨Nat.pow_le_pow_right hp.pos hm, ?_⟩
  rcases hm.eq_or_lt with rfl | h
  · exact Or.inr ⟨p,hp,rfl⟩
  · exact Or.inl (Nat.pow_le_pow_right hp.pos h)

lemma pair_bound {x y n : ℕ} (hx : IsA025475 x) (hy : IsA025475 y)
    (lx : x ≤ n) (ly : y ≤ n)
    (squares : ∀ p q : ℕ, p.Prime → q.Prime → x = p^2 → y = q^2 → n ≤ 25) :
    n ≤ 25 ∨ (radical x * radical y)^6 ≤ n^5 := by
  obtain ⟨x2,x3⟩ := estimates hx
  obtain ⟨y2,y3⟩ := estimates hy
  rw [mul_pow]
  rcases x3 with h | ⟨p,hp,px⟩
  · right
    calc
      _ = ((radical x)^3)^2 * ((radical y)^2)^3 := by ring
      _ ≤ n^2 * n^3 := Nat.mul_le_mul (Nat.pow_le_pow_left (h.trans lx) _) (Nat.pow_le_pow_left (y2.trans ly) _)
      _ = _ := by ring
  rcases y3 with h | ⟨q,hq,qy⟩
  · right
    calc
      _ = ((radical x)^2)^3 * ((radical y)^3)^2 := by ring
      _ ≤ n^3 * n^2 := Nat.mul_le_mul (Nat.pow_le_pow_left (x2.trans lx) _) (Nat.pow_le_pow_left (h.trans ly) _)
      _ = _ := by ring
  exact Or.inl (squares p q hp hq px qy)

lemma even_rad {x : ℕ} (hx : IsA025475 x) (he : 2 ∣ x) :
    radical x = 2 ∧ ∃ m : ℕ, 2 ≤ m ∧ x = 2^m := by
  obtain ⟨m,hm,rfl⟩ := pure hx Nat.prime_two he
  exact ⟨rad_pp Nat.prime_two (by omega : m ≠ 0),
    m, hm, rfl⟩

lemma add_even (h1 : H1) {a b n : ℕ} (ha : IsA025475 a) (hb : IsA025475 b)
    (hn : IsA025475 n) (eq : a+b = n) (he : 2 ∣ a) :
    n ≤ 25 ∨ (radical a * radical b * radical n)^6 ≤ 64 * n^5 := by
  obtain ⟨ra,k,hk,hka⟩ := even_rad ha he
  have pair := pair_bound (n := n) hb hn (by omega) le_rfl (by
    intro p q hp hq px qy
    have l := h1 p q k hp hq hk (by omega)
    rw [qy]; exact Nat.pow_le_pow_left l 2)
  rcases pair with h | h
  · exact Or.inl h
  right
  rw [ra, mul_assoc, mul_pow]
  exact Nat.mul_le_mul_left _ h

lemma rad_bound (h1 : H1) {a b n : ℕ} (ha : IsA025475 a) (hb : IsA025475 b)
    (hn : IsA025475 n) (eq : a+b = n) :
    n ≤ 25 ∨ (radical (a*b*n))^6 ≤ 64 * n^5 := by
  have bound : n ≤ 25 ∨ (radical a * radical b * radical n)^6 ≤ 64 * n^5 := by
    by_cases ea : 2 ∣ a
    · exact add_even h1 ha hb hn eq ea
    by_cases eb : 2 ∣ b
    · rw [mul_comm (radical a)]
      exact add_even h1 hb ha hn (by omega) eb
    obtain ⟨rn,k,hk,hkn⟩ := even_rad hn (by omega)
    have four : 4 ∣ n := hkn ▸ pow_dvd_pow 2 hk
    have pair := pair_bound (n := n) ha hb (by omega) (by omega) (by
      intro p q _ _ px qy
      have odd_sq : ∀ x : ℕ, ¬ 2 ∣ x^2 → x^2 % 4 = 1 := by
        intro x hx
        have ho : ¬ 2 ∣ x := fun h => hx (dvd_pow h (by decide))
        rw [Nat.pow_mod]
        have lt := Nat.mod_lt x (by decide : 0 < 4)
        have h : x%4 = 1 ∨ x%4 = 3 := by omega
        rcases h with h|h <;> rw [h]
      have ap : a%4 = 1 := by rw [px] at ea ⊢; exact odd_sq _ ea
      have bp : b%4 = 1 := by rw [qy] at eb ⊢; exact odd_sq _ eb
      omega)
    rcases pair with h | h
    · exact Or.inl h
    right
    rw [rn, mul_comm _ 2, mul_pow]
    exact Nat.mul_le_mul_left _ h
  refine bound.imp_right fun h => le_trans (Nat.pow_le_pow_left ?_ 6) h
  have ha' := positive ha
  have hb' := positive hb
  have hn' := positive hn
  exact le_trans (radical_mul_le (by positivity : a*b ≠ 0) hn'.ne')
    (Nat.mul_le_mul_right _ (radical_mul_le ha'.ne' hb'.ne'))

theorem main : H1 → H2 → OMA.S_oeis_a225106.Goal := by
  rintro h1 ⟨C,abc⟩
  unfold OMA.S_oeis_a225106.Goal
  apply (Set.finite_Iic (max 25 (C^6 * 64^7))).subset
  rintro n ⟨hn,a,b,ne,ha,hb,rfl⟩
  rcases rad_bound h1 ha hb hn rfl with sm | bd
  · exact le_max_of_le_left sm
  rw [Set.mem_Iic]
  apply le_max_of_le_right
  have ap := positive ha
  have bp := positive hb
  have est := abc a b ap bp (coprime ha hb hn ne)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (a+b)^35 by positivity)
  calc
    _ = ((a+b)^6)^6 := by ring
    _ ≤ (C * (radical (a*b*(a+b)))^7)^6 := Nat.pow_le_pow_left est 6
    _ = C^6 * ((radical (a*b*(a+b)))^6)^7 := by ring
    _ ≤ C^6 * (64 * (a+b)^5)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bd 7)
    _ = _ := by ring

end OMA.R_oeis_a225106_R1




-- Agent: codex
-- Model: gpt-6.2-astra

private theorem residues225106 (p : ℕ) : 3 ∣ p ∨ 3 ∣ p+2 ∨ 3 ∣ (p+2)+p := by
  have h := Nat.mod_lt p (by decide : 0 < 3)
  interval_cases hp : p % 3 <;> omega

theorem A225106.primeSquares : OMA.R_oeis_a225106_R1.H1 := by
  intro p q k hp hq hk he
  have hpos : 0 < 2^k := pow_pos (by decide) _
  have hlt : p < q := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hp2 : p ≠ 2 := by
    intro ep
    have hd : 2 ∣ q^2 := by
      rw [← he, ep]
      exact dvd_add (by decide : 2 ∣ 2^2) (dvd_pow_self 2 (by omega : k ≠ 0))
    have hd' : 2 ∣ q := (by decide : Nat.Prime 2).dvd_of_dvd_pow hd
    have := (Nat.dvd_prime hq).mp hd'
    omega
  have hq2 : q ≠ 2 := by have := hp.two_le; omega
  have po := hp.eq_two_or_odd.resolve_left hp2
  have qo := hq.eq_two_or_odd.resolve_left hq2
  have hprod : (q-p)*(q+p) = 2^k := by
    have hd : q-p+p = q := Nat.sub_add_cancel hlt.le
    have hh : (q-p)*(q+p) + p^2 = q^2 := calc
      _ = (q-p+p)^2 := by rw [show q+p = (q-p)+2*p by omega]; ring
      _ = q^2 := by rw [hd]
    omega
  have hd : q-p ∣ 2^k := ⟨q+p, hprod.symm⟩
  have hs : q+p ∣ 2^k := ⟨q-p, by simpa [Nat.mul_comm] using hprod.symm⟩
  obtain ⟨a, ha, ea⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd
  obtain ⟨b, hb, eb⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hs
  have hab : a < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by
    rw [← ea, ← eb]
    have := hp.two_le
    omega)
  have ha2 : a < 2 := by
    by_contra! h
    have h1 : 4 ∣ q-p := by rw [ea]; exact pow_dvd_pow 2 h
    have h2 : 4 ∣ q+p := by rw [eb]; exact pow_dvd_pow 2 (le_trans h hab.le)
    have := Nat.mod_eq_zero_of_dvd h1
    have := Nat.mod_eq_zero_of_dvd h2
    omega
  have eqd : q-p = 2 := by
    have ea1 : a = 1 := by
      by_contra! hn
      have ea0 : a = 0 := by omega
      rw [ea0] at ea
      simp at ea
      omega
    simpa [ea1] using ea
  have eqp : q = p+2 := by omega
  have hnot : ¬ 3 ∣ q+p := by
    rw [eb]
    intro h
    have := (by decide : Nat.Prime 3).dvd_of_dvd_pow h
    omega
  have hm : 3 ∣ p ∨ 3 ∣ q ∨ 3 ∣ q+p := by simpa [eqp] using residues225106 p
  rcases hm with h | h | h
  · have := (Nat.dvd_prime hp).mp h
    omega
  · have := (Nat.dvd_prime hq).mp h
    have := hp.two_le
    omega
  · exact (hnot h).elim

namespace A225106

def rad (n : ℕ) : ℕ := n.primeFactors.prod id

def ABCInput : Prop := ∀ (ε : ℝ) (_hε : 0 < ε), ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (rad <| a * b * c : ℝ)^(1 + ε)

theorem integerABC (h : ABCInput) : OMA.R_oeis_a225106_R1.H2 := by
  obtain ⟨K,hK⟩ := h (1/6) (by norm_num)
  obtain ⟨C,hC⟩ := exists_nat_gt (K^6)
  refine ⟨C, ?_⟩
  intro a b ha hb hab
  have hac : a.Coprime (a+b) := Nat.coprime_self_add_right.mpr hab
  have hbc : b.Coprime (a+b) := Nat.coprime_add_self_right.mpr hab.symm
  have hpair : ({a,b,a+b} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | assumption | (apply Nat.Coprime.symm; assumption)
  have bound := hK a b (a+b) ha hb (by omega) hpair rfl
  have power := pow_le_pow_left₀ (by positivity) bound.le 6
  let d := rad (a*b*(a+b))
  have exponent : ((d : ℝ) ^ ((1:ℝ)+1/6))^6 = (d : ℝ)^7 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (d : ℝ))]
    norm_num
  change ((a+b:ℕ):ℝ)^6 ≤ (K * (d:ℝ)^((1:ℝ)+1/6))^6 at power
  rw [mul_pow,exponent] at power
  have result := power.trans (mul_le_mul_of_nonneg_right hC.le (by positivity))
  change (a+b)^6 ≤ C * d^7
  exact_mod_cast result

open OMA.S_oeis_a225106 in
theorem finite_of_abc (h : ABCInput) :
    {n : ℕ | IsA025475 n ∧ ∃ a b : ℕ, a ≠ b ∧ IsA025475 a ∧ IsA025475 b ∧ n = a + b}.Finite :=
  OMA.R_oeis_a225106_R1.main primeSquares (integerABC h)
end A225106

#print axioms A225106.finite_of_abc
