/-
Rank budgets for three paired indices.
Lean 4.33.1 + Mathlib. The finite substitution is unconditional.
The asymptotic results take two external mathematical inputs as hypotheses.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

namespace ThreePairs
open Filter
noncomputable section

section Finite
variable {K : Type} [CommSemiring K]
variable {N S M L A B C D : ℕ}

def eqv (K : Type) [One K] [Zero K] {n : ℕ} (i j : Fin n) : K :=
  if i = j then 1 else 0

/-- Ordinary two-cut factorization. The two row choices are ++ and +-. -/
def Two (K : Type) [CommSemiring K] (n s a b : ℕ) : Prop :=
  ∃ (P Q : Fin a → Fin n → Fin s → K) (R T : Fin b → Fin n → Fin s → K),
    ∀ i j k l, eqv K i j * eqv K k l =
      (∑ z, P z i k * Q z j l) + (∑ z, R z i l * T z j k)

/-- Widths count products on +++, ++-, +-+, +--, in that order. -/
def Four (K : Type) [CommSemiring K] (n s a b c d : ℕ) : Prop :=
  ∃ (P Q : Fin a → Fin n → Fin n → Fin s → K)
    (R T : Fin b → Fin n → Fin n → Fin s → K)
    (U V : Fin c → Fin n → Fin n → Fin s → K)
    (W Z : Fin d → Fin n → Fin n → Fin s → K),
    ∀ i j k l e f, eqv K i j * eqv K k l * eqv K e f =
       ((∑ z, P z i k e * Q z j l f) + (∑ z, R z i k f * T z j l e)) +
       ((∑ z, U z i l e * V z j k f) + (∑ z, W z i l f * Z z j k e))

private theorem regroup {m a : ℕ} (u v : Fin m → K) (p q : Fin a → Fin m → K) :
    (∑ i, ∑ j, u i * v j * (∑ z, p z i * q z j)) =
    ∑ z, (∑ i, u i * p z i) * (∑ j, v j * q z j) := by
  conv_lhs => simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem substitutePair (h : Two K M S A B)
    (P Q : Fin M → Fin N → Fin N → K) :
    ∃ (U V : Fin A → Fin N → Fin N → Fin S → K)
      (W Z : Fin B → Fin N → Fin N → Fin S → K),
      ∀ i j k l e f, (∑ z, P z i k * Q z j l) * eqv K e f =
       (∑ z, U z i k e * V z j l f) + (∑ z, W z i k f * Z z j l e) := by
  obtain ⟨p,q,r,t,hpq⟩ := h
  refine ⟨fun z i k e => ∑ u, P u i k * p z u e,
    fun z j l f => ∑ v, Q v j l * q z v f,
    fun z i k f => ∑ u, P u i k * r z u f,
    fun z j l e => ∑ v, Q v j l * t z v e, ?_⟩
  intro i j k l e f
  calc
    _ = ∑ u, ∑ v, P u i k * Q v j l * (eqv K u v * eqv K e f) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        simp [eqv, mul_ite]
    _ = _ := by
        simp_rw [hpq, mul_add, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·)
          (regroup (fun u => P u i k) (fun v => Q v j l)
            (fun z u => p z u e) (fun z v => q z v f))
          (regroup (fun u => P u i k) (fun v => Q v j l)
            (fun z u => r z u f) (fun z v => t z v e))

/-- No extra multiplicative factor M or L appears in the four final widths. -/
theorem compose (h₀ : Two K N N M L) (h₁ : Two K M S A B)
    (h₂ : Two K L S C D) : Four K N S A B C D := by
  obtain ⟨P,Q,R,T,h⟩ := h₀
  obtain ⟨p,q,r,t,hpq⟩ := substitutePair h₁ P Q
  obtain ⟨u,v,w,z,huv⟩ := substitutePair h₂ R T
  refine ⟨p,q,r,t,u,v,w,z,?_⟩
  intro i j k l e f
  rw [h i j k l, add_mul, hpq i j k l, huv i j l k]

theorem emptyCross (K : Type) [CommSemiring K] (s : ℕ) : Two K 0 s 0 0 := by
  refine ⟨0,0,0,0,?_⟩
  intro i
  exact Fin.elim0 i

theorem directCross (K : Type) [CommSemiring K] (n s : ℕ) :
    Two K n s (n*s) 0 := by
  let e : Fin n × Fin s ≃ Fin (n*s) := finProdFinEquiv
  let P : Fin (n*s) → Fin n → Fin s → K :=
    fun z i k => eqv K (e (i,k)) z
  refine ⟨P,P,0,0,?_⟩
  intro i j k l
  by_cases hij : i = j <;> by_cases hkl : k = l <;>
    simp [P, eqv, mul_ite, hij, hkl, eq_comm]

theorem flipCross (h : Two K N S M L) : Two K N S L M := by
  obtain ⟨P,Q,R,T,h⟩ := h
  refine ⟨R,T,P,Q,?_⟩
  intro i j k l
  rw [add_comm]
  have he : eqv K k l = eqv K l k := by simp [eqv,eq_comm]
  rw [he]
  exact h i j l k
end Finite

/-- An upper exponent. Integer widths may vanish. -/
def Rate (N : ℕ → ℕ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, (N d : ℝ) ≤ (d : ℝ) ^ (p + ε)

/-- Dimensions grow with exponent p, up to subpolynomial factors. -/
def Scale (N : ℕ → ℕ) (p : ℝ) : Prop :=
  Rate N p ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ (p - ε) ≤ (N d : ℝ)

theorem emptyRate (p : ℝ) : Rate (fun _ => 0) p := by
  intro ε _
  exact Eventually.of_forall (fun d => by simpa using
    (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) d) (p + ε)))

theorem rateProduct {N M : ℕ → ℕ} {p q : ℝ} (h : Rate N p) (k : Rate M q) :
    Rate (fun i => N i * M i) (p+q) := by
  intro ε he
  filter_upwards [h (ε/2) (by linarith), k (ε/2) (by linarith),
    eventually_ge_atTop (1:ℕ)] with d h₁ h₂ hd
  have hpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [Nat.cast_mul, show p+q+ε = (p+ε/2)+(q+ε/2) by ring, Real.rpow_add hpos]
  exact mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (Real.rpow_nonneg hpos.le _)

def TwoRates (K : Type) [CommSemiring K] (N S : ℕ → ℕ) (a b : ℝ) : Prop :=
  ∃ A B : ℕ → ℕ, Rate A a ∧ Rate B b ∧ ∀ᶠ d in atTop, Two K (N d) (S d) (A d) (B d)

def FourRates (K : Type) [CommSemiring K] (N S : ℕ → ℕ) (a b c e : ℝ) : Prop :=
  ∃ A B C D : ℕ → ℕ, Rate A a ∧ Rate B b ∧ Rate C c ∧ Rate D e ∧
    ∀ᶠ d in atTop, Four K (N d) (S d) (A d) (B d) (C d) (D d)

/-- Scalar region for two simultaneous rank bounds. -/
def Arc (p q a b : ℝ) : Prop :=
  p + q ≤ a ∨ p + q ≤ b ∨ 2 * (p^2 + q^2) ≤ a^2 + b^2

/-- External input U (asymmetric two-cut theorem), with arbitrary truncations.
Only the sufficient direction is requested here. -/
def Crossing (K : Type) [CommSemiring K] : Prop :=
  ∀ (N S : ℕ → ℕ) (p q a b : ℝ), 0 < p → 0 < q → 0 ≤ a → 0 ≤ b →
    Rate N p → Rate S q → Arc p q a b → TwoRates K N S a b

/-- Capacity of the two cuts whose first two signs agree. -/
def cap (q a b : ℝ) : ℝ :=
  max (max (a-q) (b-q)) (Real.sqrt ((a^2+b^2)/2 - q^2))

theorem capNonneg (q a b : ℝ) : 0 ≤ cap q a b :=
  le_trans (Real.sqrt_nonneg _) (le_max_right _ _)

/-- At a positive input exponent x, the cap is exactly the two-cut test. -/
theorem capTest {q a b x : ℝ} (hx : 0 < x) : x ≤ cap q a b ↔ Arc x q a b := by
  unfold cap Arc
  rw [le_max_iff, le_max_iff, or_assoc]
  have heq : x ≤ Real.sqrt ((a^2 + b^2)/2 - q^2) ↔
      2*(x^2+q^2) ≤ a^2+b^2 := by
    by_cases hsq : 0 ≤ (a^2 + b^2)/2 - q^2
    · rw [Real.le_sqrt hx.le hsq]
      constructor <;> intro h <;> linarith
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hsq)]
      constructor <;> intro h <;> nlinarith [sq_nonneg x]
  rw [heq]
  simp only [le_sub_iff_add_le]

/-- The target region, expressed without any division by a dimension. -/
def Region (p q a b r : ℝ) : Prop :=
  2*p ≤ cap q a b ∨ 4*p^2 + q^2 ≤ r^2 + (cap q a b)^2

section Upper
variable {K : Type} [CommSemiring K]
variable {N S : ℕ → ℕ} {p q a b r : ℝ}

theorem attain (hcross : Crossing K) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hN : Rate N p) (hS : Rate S q) (hf : Region p q a b r) :
    FourRates K N S a b r r := by
  let h := cap q a b
  have hn : 0 ≤ h := capNonneg _ _ _
  have hNN : Rate (fun d => N d * N d) (2*p) := by
    rw [two_mul]
    exact rateProduct hN hN
  by_cases htop : 2*p ≤ h
  · obtain ⟨A,B,hA,hB,he⟩ := hcross _ _ _ _ a b (by linarith : 0 < 2*p) hq ha hb
      hNN hS ((capTest (by linarith : 0 < 2*p)).mp htop)
    refine ⟨A,B,_,_,hA,hB,emptyRate r,emptyRate r,?_⟩
    filter_upwards [he] with d hd
    exact compose (directCross K (N d) (N d)) hd (emptyCross K (S d))
  have hbudget : 4*p^2 + q^2 ≤ r^2 + h^2 := hf.resolve_left htop
  rcases hn.eq_or_lt with hz | hpos
  · have heq : h^2 = 0 := by rw [← hz]; norm_num
    obtain ⟨C,D,hC,hD,he⟩ := hcross _ _ _ _ r r (by linarith : 0 < 2*p) hq hr hr
      hNN hS (Or.inr (Or.inr (by nlinarith)))
    refine ⟨_,_,C,D,emptyRate a,emptyRate b,hC,hD,?_⟩
    filter_upwards [he] with d hd
    exact compose (flipCross (directCross K (N d) (N d))) (emptyCross K (S d)) hd
  · let y := Real.sqrt (4*p^2 - h^2)
    have hdiff : 0 < 4*p^2 - h^2 := by
      nlinarith [sq_lt_sq' (by linarith : -(2*p)<h) (lt_of_not_ge htop)]
    have hy : 0 < y := Real.sqrt_pos_of_pos hdiff
    have hy2 : y^2 = 4*p^2 - h^2 := Real.sq_sqrt hdiff.le
    obtain ⟨M,L,hM,hL,he₀⟩ := hcross N N p p h y hp hp hpos.le hy.le hN hN
      (Or.inr (Or.inr (by nlinarith)))
    obtain ⟨A,B,hA,hB,he₁⟩ := hcross M S h q a b hpos hq ha hb hM hS
      ((capTest hpos).mp le_rfl)
    obtain ⟨C,D,hC,hD,he₂⟩ := hcross L S y q r r hy hq hr hr hL hS
      (Or.inr (Or.inr (by nlinarith)))
    refine ⟨A,B,C,D,hA,hB,hC,hD,?_⟩
    filter_upwards [he₀,he₁,he₂] with d h₀ h₁ h₂
    exact compose h₀ h₁ h₂

end Upper

/-- Squared Euclidean norms, using ordinary real coordinates. -/
abbrev Vec := ℝ × ℝ × ℝ

def sqnorm (v : Vec) := v.1^2 + v.2.1^2 + v.2.2^2

/-- A strict simultaneous violation for row choices +++, ++-, +-+, +--. -/
def Witness (p q a b c e : ℝ) : Prop :=
  ∃ u v w : Vec, sqnorm u = p^2 ∧ sqnorm v = p^2 ∧ sqnorm w = q^2 ∧
    a^2 < sqnorm (u + v + w) ∧ b^2 < sqnorm (u + v - w) ∧
    c^2 < sqnorm (u - v + w) ∧ e^2 < sqnorm (u - v - w)

/-- External input L, the direction obstruction for the three-edge matching.
Directions already include the lengths p,p,q. -/
def Obstruction (K : Type) [CommSemiring K] : Prop :=
  ∀ (N S : ℕ → ℕ) (p q a b c e : ℝ), 0 < p → 0 < q →
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ e →
    Scale N p → Scale S q → Witness p q a b c e → ¬ FourRates K N S a b c e

section Lower
variable {p q a b r t : ℝ}

theorem chooseZ (ht : 0 < t) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : cap q a b < t) :
    ∃ z : ℝ, -q < z ∧ z < q ∧
      a^2 < t^2 + q^2 + 2*t*z ∧ b^2 < t^2 + q^2 - 2*t*z := by
  have hn : ¬ Arc t q a b := mt (capTest ht).mpr (not_le.mpr h)
  unfold Arc at hn
  rw [not_or, not_or, not_le, not_le, not_le] at hn
  obtain ⟨h₁,h₂,h₃⟩ := hn
  have a2 := sq_lt_sq' (by linarith : -(t+q) < a) h₁
  have b2 := sq_lt_sq' (by linarith : -(t+q) < b) h₂
  have hinterval : max (-(2*t*q)) (a^2-t^2-q^2) <
      min (2*t*q) (t^2+q^2-b^2) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [mul_pos ht hq]
  obtain ⟨y,hy,hy'⟩ := exists_between hinterval
  rw [max_lt_iff] at hy
  rw [lt_min_iff] at hy'
  have hden : 0 < 2*t := by positivity
  have he : 2*t * (y/(2*t)) = y := mul_div_cancel₀ y hden.ne'
  refine ⟨y/(2*t), ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    linarith [hy.1]
  · rw [div_lt_iff₀ hden]
    linarith [hy'.1]
  · linarith [hy.2]
  · linarith [hy'.2]

theorem witness_of_outside (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ¬ Region p q a b r) : Witness p q a b r r := by
  unfold Region at h
  rw [not_or, not_le, not_le] at h
  have hn := capNonneg q a b
  have hi : cap q a b < Real.sqrt (4*p^2 + q^2 - r^2) := by
    apply (Real.lt_sqrt hn).mpr
    linarith [h.2]
  obtain ⟨t,ht,hmax⟩ := exists_between (lt_min h.1 hi)
  have ht0 := hn.trans_lt ht
  have ht2 := (lt_min_iff.mp hmax).1
  have ht3 := (Real.lt_sqrt ht0.le).mp (lt_min_iff.mp hmax).2
  obtain ⟨z,hz₁,hz₂,hza,hzb⟩ := chooseZ ht0 hq ha hb ht
  let y := Real.sqrt (p^2 - (t/2)^2)
  let l := Real.sqrt (q^2 - z^2)
  have hy : y^2 = p^2 - (t/2)^2 := Real.sq_sqrt (by
    nlinarith [sq_lt_sq' (by linarith : -p < t/2) (by linarith : t/2 < p)])
  have hl : l^2 = q^2 - z^2 := Real.sq_sqrt (by linarith [sq_lt_sq' hz₁ hz₂])
  refine ⟨(t/2,y,0), (t/2,-y,0), (z,0,l), ?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [sqnorm, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;>
    linarith
end Lower

/-- The sharp criterion for the actual four indexed factorizations, conditional on
the quoted asymptotic crossing theorem and the geometric direction obstruction. -/
theorem sharp {K : Type} [CommSemiring K] (hU : Crossing K) (hL : Obstruction K)
    {N S : ℕ → ℕ} {p q a b r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hN : Scale N p) (hS : Scale S q) :
    FourRates K N S a b r r ↔ Region p q a b r := by
  refine ⟨fun hf => ?_, attain hU hp hq ha hb hr hN.1 hS.1⟩
  by_contra hout
  exact hL N S p q a b r r hp hq ha hb hr hr hN hS
    (witness_of_outside hp hq ha hb hout) hf

/-- Actual omission of +++ is stronger than an exponent-zero bound. -/
def ThreeRates (K : Type) [CommSemiring K] (N S : ℕ → ℕ) (b r : ℝ) : Prop :=
  ∃ B C D : ℕ → ℕ, Rate B b ∧ Rate C r ∧ Rate D r ∧
    ∀ᶠ d in atTop, Four K (N d) (S d) 0 (B d) (C d) (D d)

theorem rateMono {N : ℕ → ℕ} {p q : ℝ} (h : Rate N p) (hp : p ≤ q) : Rate N q := by
  intro ε he
  filter_upwards [h ε he, eventually_ge_atTop (1:ℕ)] with d hd hpos
  exact hd.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hpos) (by linarith))

theorem capZero {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) :
    cap q 0 b = max 0 (b-q) := by
  apply le_antisymm
  · unfold cap
    apply max_le
    · exact max_le (by linarith [le_max_left (0:ℝ) (b-q)]) (le_max_right _ _)
    · refine Real.sqrt_le_iff.mpr ⟨le_max_left _ _, ?_⟩
      by_cases h : b ≤ q
      · rw [max_eq_left (by linarith : b-q ≤ 0)]
        nlinarith
      · rw [max_eq_right (by linarith : 0 ≤ b-q)]
        nlinarith [sq_nonneg (b-2*q)]
  · exact max_le (capNonneg _ _ _) (le_trans (le_max_right _ _) (le_max_left _ _))

/-- The curve with the +++ cut absent, including both endpoints. -/
theorem sharpThree {K : Type} [CommSemiring K] (hU : Crossing K) (hL : Obstruction K)
    {N S : ℕ → ℕ} {p q b r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hN : Scale N p) (hS : Scale S q) :
    ThreeRates K N S b r ↔
    2*p+q ≤ b ∨ 4*p^2+q^2 ≤ r^2+(max 0 (b-q))^2 := by
  constructor
  · rintro ⟨B,C,D,hB,hC,hD,he⟩
    have h4 : FourRates K N S 0 b r r := ⟨_,B,C,D,emptyRate 0,hB,hC,hD,he⟩
    have t := (sharp hU hL hp hq le_rfl hb hr hN hS).mp h4
    unfold Region at t
    rw [capZero hq hb, le_max_iff] at t
    rcases t with (h|h)|h
    · linarith
    · exact Or.inl (by linarith)
    · exact Or.inr h
  · intro hf
    have hNN : Rate (fun d => N d * N d) (2*p) := by
      rw [two_mul]
      exact rateProduct hN.1 hN.1
    by_cases ht : 2*p+q ≤ b
    · refine ⟨_,_,_,rateMono (rateProduct hNN hS.1) ht,emptyRate r,emptyRate r,?_⟩
      exact Eventually.of_forall fun d => compose (directCross K (N d) (N d))
        (flipCross (directCross K (N d * N d) (S d))) (emptyCross K (S d))
    have h := hf.resolve_left ht
    by_cases hz : b ≤ q
    · rw [max_eq_left (by linarith : b-q ≤ 0)] at h
      obtain ⟨C,D,hC,hD,he⟩ := hU _ _ _ _ r r (by linarith : 0 < 2*p) hq hr hr
        hNN hS.1 (Or.inr (Or.inr (by nlinarith)))
      refine ⟨_,C,D,emptyRate b,hC,hD,?_⟩
      filter_upwards [he] with d hd
      exact compose (flipCross (directCross K (N d) (N d))) (emptyCross K (S d)) hd
    · have hx : 0 < b-q := by linarith
      rw [max_eq_right hx.le] at h
      let y := Real.sqrt (4*p^2 - (b-q)^2)
      have hdiff : 0 < 4*p^2 - (b-q)^2 := by
        nlinarith [sq_lt_sq' (by linarith : -(2*p)<b-q) (by linarith : b-q<2*p)]
      have hy : 0 < y := Real.sqrt_pos_of_pos hdiff
      have hy2 : y^2 = 4*p^2 - (b-q)^2 := Real.sq_sqrt hdiff.le
      obtain ⟨M,L,hM,hL,h₀⟩ := hU N N p p (b-q) y hp hp hx.le hy.le hN.1 hN.1
        (Or.inr (Or.inr (by nlinarith)))
      obtain ⟨C,D,hC,hD,h₂⟩ := hU L S y q r r hy hq hr hr hL hS.1
        (Or.inr (Or.inr (by nlinarith)))
      refine ⟨_,C,D,rateMono (rateProduct hM hS.1) (by linarith),hC,hD,?_⟩
      filter_upwards [h₀,h₂] with d hd hcd
      exact compose hd (flipCross (directCross K (M d) (S d))) hcd

/-- Unit weights. All three component widths have the same exponent. -/
theorem exponentTwo {K : Type} [CommSemiring K] (hU : Crossing K) (hL : Obstruction K)
    {N : ℕ → ℕ} {r : ℝ} (hr : 0 ≤ r) (hN : Scale N 1) :
    ThreeRates K N N r r ↔ 2 ≤ r := by
  rw [sharpThree hU hL (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1) hr hr hN hN]
  by_cases h : r ≤ 1
  · rw [max_eq_left (by linarith : r-1 ≤ 0)]
    constructor
    · rintro (hh|hh) <;> nlinarith
    · intro hh
      linarith
  · rw [max_eq_right (by linarith : 0 ≤ r-1)]
    constructor
    · rintro (hh|hh)
      · linarith
      · by_contra hg
        nlinarith [mul_pos (show 0 < 2-r by linarith) (show 0 < r+1 by linarith)]
    · intro hh
      exact Or.inr (by nlinarith [mul_nonneg (show 0 ≤ r-2 by linarith) (show 0 ≤ r+1 by linarith)])

theorem unitScale : Scale (fun d => d) 1 := by
  constructor
  · intro ε hε
    filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
    simpa using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hd : (1:ℝ) ≤ d) (show (1:ℝ) ≤ 1+ε by linarith)
  · intro ε hε
    filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
    simpa using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hd : (1:ℝ) ≤ d) (show 1-ε ≤ (1:ℝ) by linarith)

theorem main {K : Type} [CommSemiring K] (hU : Crossing K) (hL : Obstruction K)
    {r : ℝ} (hr : 0 ≤ r) :
    ThreeRates K (fun d => d) (fun d => d) r r ↔ 2 ≤ r :=
  exponentTwo hU hL hr unitScale

/-- One exceptional budget and three equal budgets on unit pairs.
At s = 3, the single cut by itself suffices. -/
theorem exceptionalRegion {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    Region 1 1 s r r ↔ 3 ≤ s ∨ 12 ≤ s^2 + 3*r^2 := by
  unfold Region
  constructor
  · intro h
    by_contra hn
    rw [not_or, not_le, not_le] at hn
    have hs2 : s^2 < 9 := by nlinarith [mul_pos (by linarith : 0 < 3-s) (by linarith : 0 < 3+s)]
    have hr2 : r < 2 := by nlinarith [sq_nonneg s]
    rcases h with h | h
    · have hc := (capTest (by norm_num : (0:ℝ)<2*1)).mp h
      unfold Arc at hc
      rcases hc with hc | hc | hc <;> nlinarith
    · let x := Real.sqrt (5-r^2)
      have hx2 : x^2 = 5-r^2 := Real.sq_sqrt (by nlinarith [sq_nonneg s])
      have hx0 : 0 ≤ x := Real.sqrt_nonneg _
      have hx : 1 < x := by nlinarith [sq_nonneg s]
      have hxc : x ≤ cap 1 s r := by
        nlinarith [capNonneg 1 s r]
      have hc := (capTest (by linarith : 0 < x)).mp hxc
      unfold Arc at hc
      rcases hc with hc | hc | hc
      · nlinarith [mul_nonneg hs (show 0 ≤ 3-s by linarith),
          mul_nonneg (show 0 ≤ s-1-x by linarith) (show 0 ≤ s-1+x by linarith)]
      · linarith
      · nlinarith
  · rintro (h|h)
    · exact Or.inl ((capTest (by norm_num : (0:ℝ)<2*1)).mpr (Or.inl (by linarith)))
    · right
      have ht : (s^2+r^2)/2 - 1^2 ≤ (cap 1 s r)^2 := by
        have he : Real.sqrt ((s^2+r^2)/2 - 1^2) ≤ cap 1 s r := le_max_right _ _
        exact (Real.sqrt_le_iff.mp he).2
      nlinarith

theorem oneExceptional {K : Type} [CommSemiring K] (hU : Crossing K) (hL : Obstruction K)
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    FourRates K (fun d => d) (fun d => d) s r r r ↔
      3 ≤ s ∨ 12 ≤ s^2 + 3*r^2 :=
  (sharp hU hL (by norm_num) (by norm_num) hs hr hr unitScale unitScale).trans
    (exceptionalRegion hs hr)

end
end ThreePairs

#print axioms ThreePairs.compose
#print axioms ThreePairs.sharp
#print axioms ThreePairs.sharpThree
#print axioms ThreePairs.exponentTwo
#print axioms ThreePairs.main
#print axioms ThreePairs.oneExceptional
