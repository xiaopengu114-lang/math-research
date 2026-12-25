import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Data.Set.Card

/- A117896 and A088072(ii). Integration and gap estimates by @xiaopengu114-lang
with OpenAI Codex. Sources and attribution in NOTICE.md.
Statements from lefttosolve2/open-math-agents, @Dugongue. -/
namespace OMA.S_oeis_a117896

/-- `x` is a perfect power. -/
def IsPerfectPower (x : ℕ) : Prop := ∃ m k : ℕ, 1 ≤ m ∧ 2 ≤ k ∧ x = m ^ k

/-- `a(n)`. -/
noncomputable def a (n : ℕ) : ℕ := {x : ℕ | n ^ 2 < x ∧ x < (n + 1) ^ 2 ∧ IsPerfectPower x}.ncard

end OMA.S_oeis_a117896

namespace OMA.S_oeis_a088072

/-- `n` is in A088072 if `n ≥ 2`, `n - 1` and `n + 1` each have exactly one distinct
prime divisor, and at least one of `n - 1`, `n + 1` is composite. -/
def InSeq (n : ℕ) : Prop :=
  2 ≤ n ∧
  (n - 1).primeFactors.card = 1 ∧
  (n + 1).primeFactors.card = 1 ∧
  (¬ (n - 1).Prime ∨ ¬ (n + 1).Prime)

end OMA.S_oeis_a088072

namespace GapProof
open OMA.S_oeis_a117896 OMA.S_oeis_a088072

def rad (n : ℕ) : ℕ := n.primeFactors.prod id

def ABCInput : Prop := ∀ (ε : ℝ) (_hε : 0 < ε), ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (rad <| a * b * c : ℝ)^(1 + ε)

/- Adapted from ClassicalABCBridge.lean, MIT verification project. -/
theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

theorem rad_le {n : ℕ} (hn : 0 < n) : rad n ≤ n := Nat.le_of_dvd hn (rad_dvd n)

theorem rad_mono {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : rad m ≤ rad n :=
  Nat.le_of_dvd (rad_pos n) (Finset.prod_dvd_prod_of_subset _ _ id (Nat.primeFactors_mono h hn))

theorem rad_mul_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    rad (m * n) ≤ rad m * rad n := by
  unfold rad
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

theorem rad_pow_le {a : ℕ} (ha : 0 < a) (m : ℕ) : rad (a ^ m) ≤ a := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [rad] using Nat.succ_le_of_lt ha
  · unfold rad
    rw [Nat.primeFactors_pow a hm.ne']
    exact rad_le ha

def Bound (C : ℕ) : Prop := ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (a+b)^42 ≤ C * (rad (a*b*(a+b)))^43

theorem integerABC (h : ABCInput) : ∃ C, Bound C := by
  obtain ⟨K,hK⟩ := h (1/42) (by norm_num)
  obtain ⟨C,hC⟩ := exists_nat_gt (K^42)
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
  have power := pow_le_pow_left₀ (by positivity) bound.le 42
  let d := rad (a*b*(a+b))
  have exponent : ((d : ℝ) ^ ((1:ℝ)+1/42))^42 = (d : ℝ)^43 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (d : ℝ))]
    norm_num
  change ((a+b:ℕ):ℝ)^42 ≤ (K * (d:ℝ)^((1:ℝ)+1/42))^42 at power
  rw [mul_pow,exponent] at power
  have result := power.trans (mul_le_mul_of_nonneg_right hC.le (by positivity))
  change (a+b)^42 ≤ C * d^43
  exact_mod_cast result

theorem gap {C x d : ℕ} (hc : Bound C) (hx : 0 < x) (hd : 0 < d) :
    (x+d)^42 ≤ C * (rad x * rad (x+d) * d)^43 := by
  let g := x.gcd d
  let a := x/g
  let b := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have ga : g*a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have gb : g*b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have gs : g*(a+b) = x+d := by rw [mul_add, ga, gb]
  have ha : 0 < a := Nat.pos_of_mul_pos_left (ga.symm ▸ hx : 0 < g*a)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (gb.symm ▸ hd : 0 < g*b)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have ra : rad a ≤ rad x := rad_mono ⟨g, by rw [mul_comm, ga]⟩ hx.ne'
  have rs : rad (a+b) ≤ rad (x+d) :=
    rad_mono ⟨g, by rw [mul_comm, gs]⟩ (by omega)
  have hrad : rad (a*b*(a+b)) ≤ rad x * b * rad (x+d) :=
    (rad_mul_le (by positivity) (by omega)).trans
      (Nat.mul_le_mul ((rad_mul_le ha.ne' hb.ne').trans
        (Nat.mul_le_mul ra (rad_le hb))) rs)
  calc
    _ = g^42 * (a+b)^42 := by rw [← mul_pow,gs]
    _ ≤ g^43 * (C * (rad x * b * rad (x+d))^43) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hg (by decide))
        ((hc a b ha hb hab).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hrad 43)))
    _ = C * (rad x * rad (x+d) * (g*b))^43 := by
      rw [← mul_assoc, mul_comm (g^43), mul_assoc, ← mul_pow]
      congr 2
      ac_rfl
    _ = _ := by rw [gb]

def cutoff (C : ℕ) := C^42 * (2^42)^43

set_option exponentiation.threshold 2048 in
theorem small {C x y i j k : ℕ} (hc : Bound C) (hx : 0 < x) (hxy : x < y)
    (he : i+j+k ≤ 41) (h1 : rad x ^ 42 ≤ y^i) (h2 : rad y ^ 42 ≤ y^j)
    (hd : (y-x)^42 ≤ 2^42*y^k) : y ≤ cutoff C := by
  have hy : 0 < y := by omega
  have base := gap hc hx (show 0 < y-x by omega)
  rw [Nat.add_sub_of_le hxy.le] at base
  let z := rad x * rad y * (y-x)
  have hz : z^42 ≤ 2^42*y^41 := calc
    _ = rad x ^ 42 * rad y ^ 42 * (y-x)^42 := by simp only [z,mul_pow]
    _ ≤ y^i * y^j * (2^42*y^k) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hd
    _ = 2^42*y^(i+j+k) := by rw [pow_add,pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy he)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < y^1763 by positivity)
  calc
    _ = (y^42)^42 := by rw [← pow_mul]; exact (pow_succ' y 1763).symm
    _ ≤ (C*z^43)^42 := Nat.pow_le_pow_left base 42
    _ = C^42*(z^42)^43 := by rw [mul_pow,← pow_mul,← pow_mul]
    _ ≤ C^42*(2^42*y^41)^43 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz 43)
    _ = cutoff C * y^1763 := by rw [mul_pow,← mul_assoc, ← pow_mul y]; rfl

def wt (p : ℕ) := if p = 2 then 21 else if p = 3 then 14 else if p = 5 then 9 else 6

lemma estimate {a p y : ℕ} (ha : 0 < a) (hp : p.Prime) (hle : a^p ≤ y) :
    rad (a^p)^42 ≤ y^(wt p) := by
  have he : 42 ≤ p * wt p := by
    have := hp.two_le
    have h4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
    have h6 : p ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
    unfold wt
    split_ifs <;> omega
  calc
    _ ≤ a^42 := Nat.pow_le_pow_left (rad_pow_le ha p) _
    _ ≤ a^(p * wt p) := Nat.pow_le_pow_right ha he
    _ = (a^p)^(wt p) := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hle _

/- Two elementary lemmas from @minimumnz's A117896 reduction. -/
lemma exponent_unique {n b c e : ℕ} (he : 2 ≤ e) (hb : 0 < b)
    (lo : n^2 < b^e) (hi : c^e < (n+1)^2) (bc : b ≤ c) : b = c := by
  by_contra ne
  have hbc : b+1 ≤ c := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add] at lo
  have hu : 1 ≤ b^k := Nat.one_le_pow _ _ hb
  have hnb : n < b*b^k := by
    by_contra! h
    have sq := Nat.pow_le_pow_left h 2
    nlinarith [Nat.mul_le_mul_left (b^2 * b^k) hu]
  have powle := Nat.pow_le_pow_left hbc (2+k)
  have other := Nat.pow_le_pow_left (show b ≤ b+1 by omega) k
  rw [pow_add] at powle
  have lower := Nat.mul_le_mul_left ((b+1)^2) other
  nlinarith

lemma interval_prime_power {n x : ℕ} (lo : n^2 < x) (hi : x < (n+1)^2)
    (hx : IsPerfectPower x) :
    ∃ p b : ℕ, p.Prime ∧ 2 < p ∧ 2 ≤ b ∧ x = b^p := by
  obtain ⟨b,e,hb,he,rfl⟩ := hx
  obtain ⟨p,hp,d,hd⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  have eq : b^e = (b^d)^p := by rw [hd, Nat.mul_comm, pow_mul]
  have base : 2 ≤ b^d := by
    by_contra! h
    have h1 : b^d = 1 := by have := Nat.one_le_pow d b hb; omega
    rw [eq,h1,one_pow] at lo hi
    nlinarith
  refine ⟨p,b^d,hp,?_,base,eq⟩
  by_contra! h
  have : p = 2 := by have := hp.two_le; omega
  rw [eq,this] at lo hi
  rcases le_or_gt (b^d) n with h|h
  · exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) lo
  · exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) hi


lemma ordered {C n a b p q : ℕ} (hc : Bound C) (hn : cutoff C < n)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : p.Prime) (hq : q.Prime)
    (lo : n^2 < a^p) (hi : b^q < (n+1)^2) (lt : a^p < b^q) :
    41 < wt p + wt q + 21 := by
  by_contra! he
  have d : b^q-a^p ≤ 2*n := by
    rw [show (n+1)^2 = n^2+2*n+1 by ring] at hi
    omega
  have hd : (b^q-a^p)^42 ≤ 2^42*(b^q)^21 := calc
    _ ≤ (2*n)^42 := Nat.pow_le_pow_left d _
    _ = 2^42*(n^2)^21 := by rw [mul_pow,← pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lo.trans lt).le _)
  have := small hc (by omega) lt he (estimate (by omega) hp lt.le)
    (estimate (by omega) hq le_rfl) hd
  have : n ≤ n^2 := Nat.le_self_pow (by decide) n
  omega

def Window (n x : ℕ) := n^2 < x ∧ x < (n+1)^2 ∧ IsPerfectPower x

theorem shape {C n a b p q : ℕ} (hc : Bound C) (hn : cutoff C < n)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hx : Window n (a^p)) (hy : Window n (b^q))
    (ne : a^p ≠ b^q) : (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3) := by
  have diff : p ≠ q := by
    rintro rfl
    rcases le_total a b with h|h
    · exact ne (congrArg (· ^ p) (exponent_unique hp.two_le (by omega) hx.1 hy.2.1 h))
    · exact ne.symm (congrArg (· ^ p) (exponent_unique hp.two_le (by omega) hy.1 hx.2.1 h))
  have he : 41 < wt p + wt q + 21 := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ordered hc hn ha hb hp hq hx.1 hy.2.1 h
    · rw [Nat.add_comm (wt p)]
      exact ordered hc hn hb ha hq hp hy.1 hx.2.1 h
  unfold wt at he
  split_ifs at he <;> omega

theorem stewart (h : ABCInput) : {n : ℕ | 3 ≤ a n}.Finite := by
  obtain ⟨C,hc⟩ := integerABC h
  refine (Set.finite_Iic (cutoff C)).subset ?_
  intro n hn
  change n ≤ cutoff C
  by_contra! hbig
  let S := {x | Window n x}
  have hf : S.Finite := (Set.finite_Iio ((n+1)^2)).subset (fun _ hx => hx.2.1)
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := (Set.two_lt_ncard_iff hf).mp
    (show 2 < S.ncard from hn)
  obtain ⟨p,b,hp,pp,hb,rfl⟩ := interval_prime_power hx.1 hx.2.1 hx.2.2
  obtain ⟨q,c,hq,qq,hc',rfl⟩ := interval_prime_power hy.1 hy.2.1 hy.2.2
  obtain ⟨r,d,hr,rr,hd,rfl⟩ := interval_prime_power hz.1 hz.2.1 hz.2.2
  have h1 := shape hc hbig hb hc' hp hq pp qq hx hy hxy
  have h2 := shape hc hbig hb hd hp hr pp rr hx hz hxz
  have h3 := shape hc hbig hc' hd hq hr qq rr hy hz hyz
  omega

lemma factor {p t : ℕ} (ht : 0 < t) (hu : ∀ q : ℕ, q.Prime → q ∣ t → q = p) :
    ∃ k : ℕ, t = p^k := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h1 : t = 1
    · exact ⟨0, by simp [h1]⟩
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd h1
    have eq := hu q hq dq
    subst q
    have hmul := Nat.mul_div_cancel' dq
    have hpos : 0 < t/p := Nat.div_pos (Nat.le_of_dvd ht dq) hq.pos
    obtain ⟨k,hk⟩ := ih (t/p) (Nat.div_lt_self ht hq.one_lt) hpos
      (fun r hr dr => hu r hr (dvd_trans dr (Nat.div_dvd_of_dvd dq)))
    exact ⟨k+1, by rw [pow_succ',← hk,hmul]⟩

/- The choice of a prime exponent and pow_gap follow A088072 R1. -/
theorem exists_prime_exponent {t : ℕ} (ht : t.primeFactors.card = 1)
    (hn : ¬t.Prime) : ∃ a e : ℕ, 1 < a ∧ e.Prime ∧ t = a ^ e := by
  obtain ⟨p,hs⟩ := Finset.card_eq_one.mp ht
  have hm : p ∈ t.primeFactors := by rw [hs]; simp
  obtain ⟨hp,_,ht0⟩ := Nat.mem_primeFactors.mp hm
  obtain ⟨k,hpow⟩ := factor (p:=p) (Nat.pos_of_ne_zero ht0) (by
    intro q hq hd
    have hq' := Nat.mem_primeFactors.mpr ⟨hq,hd,ht0⟩
    simpa [hs] using hq')
  have hk : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, pow_zero] at hpow
    simp [hpow] at hm
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hn (by simpa [hpow] using hp)
  obtain ⟨e, he, m, hm'⟩ := Nat.exists_prime_and_dvd hk1
  have hmpos : 0 < m := by
    by_contra! hm0
    have : m = 0 := by omega
    simp [this] at hm'
    omega
  refine ⟨p ^ m, e, Nat.one_lt_pow hmpos.ne' hp.one_lt, he, ?_⟩
  rw [← pow_mul, mul_comm m e, ← hm', hpow]

theorem pow_gap {a b e : ℕ} (ha : 1 < a) (he : 2 ≤ e) :
    a ^ e + 2 ≠ b ^ e := by
  intro h
  have hab : a < b := by
    by_contra! hle
    have hpow := Nat.pow_le_pow_left hle e
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  have hsq : a ^ 2 + 3 ≤ b ^ 2 := by
    have hstep : a + 1 ≤ b := by omega
    have hstep2 := Nat.pow_le_pow_left hstep 2
    nlinarith
  have hk : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
  have hpow := Nat.pow_le_pow_left hab.le k
  have hgap : a ^ (2 + k) + 3 ≤ b ^ (2 + k) := calc
    a ^ (2 + k) + 3 ≤ (a ^ 2 + 3) * a ^ k := by
      rw [pow_add, add_mul]
      omega
    _ ≤ b ^ 2 * b ^ k := Nat.mul_le_mul hsq hpow
    _ = b ^ (2 + k) := (pow_add _ _ _).symm
  omega

theorem neighbors {C n a b p q : ℕ} (hc : Bound C) (ha : 1 < a) (hb : 1 < b)
    (hp : p.Prime) (hq : q.Prime) (hx : n-1 = a^p) (hy : n+1 = b^q) : n ≤ cutoff C := by
  have pos : 0 < a^p := by positivity
  have lt : a^p < b^q := by omega
  have ne : p ≠ q := by
    rintro rfl
    exact pow_gap (b := b) ha hp.two_le (by omega)
  have he : wt p + wt q + 0 ≤ 41 := by unfold wt; split_ifs <;> omega
  have hd : (b^q-a^p)^42 ≤ 2^42*(b^q)^0 := by rw [show b^q-a^p = 2 by omega, pow_zero,mul_one]
  have := small hc pos lt he (estimate (by omega) hp lt.le)
    (estimate (by omega) hq le_rfl) hd
  omega

theorem sandwiches (h : ABCInput) :
    Set.Finite {n : ℕ | InSeq n ∧ ¬ (n - 1).Prime ∧ ¬ (n + 1).Prime} := by
  obtain ⟨C,hc⟩ := integerABC h
  refine (Set.finite_Iic (cutoff C)).subset ?_
  rintro n ⟨⟨_,hl,hr,_⟩,hn,hp⟩
  obtain ⟨a,p,ha,h1,e1⟩ := exists_prime_exponent hl hn
  obtain ⟨b,q,hb,h2,e2⟩ := exists_prime_exponent hr hp
  exact neighbors hc ha hb h1 h2 e1 e2

end GapProof

#print axioms GapProof.stewart
#print axioms GapProof.sandwiches
