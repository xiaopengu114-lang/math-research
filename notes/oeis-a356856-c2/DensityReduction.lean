import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/- Locally copied definitions from the corrected upstream statement,
   without its unproved declaration. -/
namespace OMA.S_oeis_a356856_c2

open Filter

def qualifies (p : ℕ) : Prop :=
  ∃ g : ℕ, IsLeast {h : ℕ | 0 < h ∧ orderOf (h : ZMod p) = p - 1} g ∧ g ∣ p - 1

open Classical in
noncomputable def proportion (x : ℕ) : ℝ :=
  let primes := (Finset.range (x + 1)).filter Nat.Prime
  ((primes.filter qualifies).card : ℝ) / (primes.card : ℝ)

end OMA.S_oeis_a356856_c2

namespace A356856Audit

open Filter Topology OMA.S_oeis_a356856_c2
open scoped Classical

def generator (p h : ℕ) : Prop := 0 < h ∧ orderOf (h : ZMod p) = p - 1

theorem generator_iff_prime_tests {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    generator p a ↔ (a : ZMod p) ≠ 0 ∧
      ∀ q : ℕ, q.Prime → q ∣ p-1 → (a : ZMod p)^((p-1)/q) ≠ 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p-1 := by have := hp.two_le; omega
  constructor
  · rintro ⟨_, ho⟩
    refine ⟨?_, ?_⟩
    · intro hz
      rw [hz, orderOf_zero] at ho
      omega
    · intro q hq hqd heq
      have hd := orderOf_dvd_of_pow_eq_one heq
      rw [ho] at hd
      have hqle := Nat.le_of_dvd hpos hqd
      exact (Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.div_pos hqle hq.pos) hd))
        (Nat.div_lt_self hpos hq.one_lt)
  · rintro ⟨hne, htests⟩
    exact ⟨ha, orderOf_eq_of_pow_and_pow_div_prime hpos (ZMod.pow_card_sub_one_eq_one hne) htests⟩

theorem generator_of_power {p b k : ℕ} (hp : p.Prime) (hb : 0 < b) (hk : 0 < k)
    (h : generator p (b^k)) : generator p b := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hne : (b : ZMod p) ≠ 0 := by
    intro hz
    have ho := h.2
    rw [Nat.cast_pow, hz, zero_pow hk.ne', orderOf_zero] at ho
    omega
  have hdiv : p-1 ∣ orderOf (b : ZMod p) := by
    have ho := h.2
    rw [Nat.cast_pow] at ho
    simpa only [ho] using (orderOf_pow_dvd (x := (b : ZMod p)) k)
  exact ⟨hb, Nat.dvd_antisymm (ZMod.orderOf_dvd_card_sub_one hne) hdiv⟩

theorem least_generator_not_power {p b k : ℕ} (hp : p.Prime) (hb : 1 < b) (hk : 1 < k) :
    ¬ IsLeast {h : ℕ | generator p h} (b^k) := by
  intro hl
  have hgen := generator_of_power hp (by omega : 0 < b) (by omega : 0 < k) hl.1
  have hle := hl.2 hgen
  have hlt : b < b^k := by
    calc
      b < b^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hb (by omega : 0 < b)
      _ ≤ b^k := Nat.pow_le_pow_right (by omega) (by omega)
  exact (not_lt_of_ge hle) hlt

def smallQual (n p : ℕ) : Prop :=
  ∃ g ≤ n, IsLeast {h : ℕ | generator p h} g ∧ g ∣ p - 1

def noSmall (n p : ℕ) : Prop := ¬ ∃ g ≤ n, generator p g

noncomputable def primeProportion (P : ℕ → Prop) (x : ℕ) : ℝ :=
  let primes := (Finset.range (x + 1)).filter Nat.Prime
  ((primes.filter P).card : ℝ) / (primes.card : ℝ)

noncomputable def smallProp (n : ℕ) := primeProportion (smallQual n)
noncomputable def tailProp (n : ℕ) := primeProportion (noSmall n)
noncomputable def restrictedTailProp (n : ℕ) :=
  primeProportion (fun p => noSmall n p ∧ p % 8 ≠ 1)

theorem primeProportion_mono {P Q : ℕ → Prop}
    (h : ∀ p, p.Prime → P p → Q p) (x : ℕ) :
    primeProportion P x ≤ primeProportion Q x := by
  unfold primeProportion
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun p hp => by
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, h p hp.1.2 hp.2⟩)

theorem primeProportion_le_one (P : ℕ → Prop) (x : ℕ) :
    primeProportion P x ≤ 1 := by
  unfold primeProportion
  let s := (Finset.range (x + 1)).filter Nat.Prime
  change ((s.filter P).card : ℝ) / (s.card : ℝ) ≤ 1
  by_cases h : s.card = 0
  · simp [h]
  · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).2
    exact_mod_cast Finset.card_filter_le s P

theorem qualifies_of_smallQual {n p : ℕ} (h : smallQual n p) : qualifies p := by
  obtain ⟨g, _, hg, hd⟩ := h
  exact ⟨g, hg, hd⟩

theorem qualifies_small_or_tail {n p : ℕ} (h : qualifies p) :
    smallQual n p ∨ noSmall n p := by
  obtain ⟨g, hg, hd⟩ := h
  by_cases hgn : g ≤ n
  · exact Or.inl ⟨g, hgn, hg, hd⟩
  · refine Or.inr (fun ⟨a, han, ha⟩ => hgn ?_)
    exact (hg.2 ha).trans han

theorem primeProportion_union_le (P Q : ℕ → Prop) (x : ℕ) :
    primeProportion (fun p => P p ∨ Q p) x ≤
      primeProportion P x + primeProportion Q x := by
  unfold primeProportion
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add, Nat.cast_le]
  apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
  tauto

theorem smallProp_le (n x : ℕ) : smallProp n x ≤ proportion x := by
  exact primeProportion_mono (fun _ _ h => qualifies_of_smallQual h) x

theorem proportion_le_small_add_tail (n x : ℕ) :
    proportion x ≤ smallProp n x + tailProp n x := by
  exact (primeProportion_mono (fun _ _ h => qualifies_small_or_tail h) x).trans
    (primeProportion_union_le _ _ x)

theorem smallProp_monotone (x : ℕ) : Monotone (fun n => smallProp n x) := by
  intro m n hmn
  exact primeProportion_mono (fun _ _ ⟨g, hgm, hg, hd⟩ => ⟨g, hgm.trans hmn, hg, hd⟩) x

theorem divisor_square_mod_eight_one {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1)
    (n : ℕ) (hn : n ∣ p - 1) : IsSquare (n : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h4 : p % 4 = 1 := by omega
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq =>
    by_cases h2 : q = 2
    · subst q
      exact (ZMod.exists_sq_eq_two_iff (by omega)).2 (Or.inl h8)
    · let _ : Fact q.Prime := ⟨hq⟩
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 h2).2
      have hh : q ∣ p - 1 := hn
      have hmod : (p : ZMod q) = 1 := by
        have hcast : ((p-1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hh
        rw [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at hcast
        exact hcast
      rw [hmod]
      exact ⟨1, by simp⟩
  | mul a b ha hb =>
    rw [Nat.cast_mul]
    exact (ha (dvd_trans (dvd_mul_right a b) hn)).mul
      (hb (dvd_trans (dvd_mul_left b a) hn))

theorem not_qualifies_mod_eight_one {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1) :
    ¬ qualifies p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  rintro ⟨g, hg, hd⟩
  have ho : orderOf (g : ZMod p) = p - 1 := hg.1.2
  obtain ⟨a, ha⟩ := divisor_square_mod_eight_one hp h8 g hd
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at ha
    rw [ha, orderOf_zero] at ho
    omega
  have hpow : (g : ZMod p) ^ ((p-1)/2) = 1 := by
    rw [ha, ← pow_two, ← pow_mul]
    have he : 2 * ((p-1)/2) = p-1 := by omega
    rw [he]
    exact ZMod.pow_card_sub_one_eq_one ha0
  have hdvd := orderOf_dvd_of_pow_eq_one hpow
  rw [ho] at hdvd
  have hle := Nat.le_of_dvd (show 0 < (p-1)/2 by omega) hdvd
  omega

theorem proportion_le_small_add_restricted_tail (n x : ℕ) :
    proportion x ≤ smallProp n x + restrictedTailProp n x := by
  apply (primeProportion_mono (P := qualifies) (Q := fun p => smallQual n p ∨
    (noSmall n p ∧ p % 8 ≠ 1)) _ x).trans (primeProportion_union_le _ _ x)
  intro p hp h
  rcases qualifies_small_or_tail (n := n) h with hs | ht
  · exact Or.inl hs
  · exact Or.inr ⟨ht, fun h8 => not_qualifies_mod_eight_one hp h8 h⟩

/-- Transfer a limit from finite tests to the full test when the error can be
made arbitrarily small by fixing a sufficiently large finite test first. -/
theorem tendsto_of_finite_approximations (f : ℕ → ℝ) (approx : ℕ → ℕ → ℝ)
    (limits : ℕ → ℝ) (l : ℝ)
    (ha : ∀ n, Tendsto (approx n) atTop (𝓝 (limits n)))
    (hl : Tendsto limits atTop (𝓝 l))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ x in atTop, |f x - approx n x| < ε) :
    Tendsto f atTop (𝓝 l) := by
  rw [Metric.tendsto_nhds] at hl ⊢
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨n, hn, herr⟩ := ((hl (ε/3) hε3).and (he (ε/3) hε3)).exists
  filter_upwards [(Metric.tendsto_nhds.1 (ha n)) (ε/3) hε3, herr] with x hx he'
  have hd : dist (f x) (approx n x) < ε/3 := by simpa [Real.dist_eq] using he'
  calc
    dist (f x) l ≤ dist (f x) (approx n x) + dist (approx n x) l := dist_triangle ..
    _ ≤ dist (f x) (approx n x) + (dist (approx n x) (limits n) + dist (limits n) l) :=
      add_le_add_right (dist_triangle ..) _
    _ < ε := by linarith

/- The analytic hypotheses represent genuine unfinished obligations.
   The conclusion has the corrected source's exact density target. -/
theorem density_exists_of_truncations (d t : ℕ → ℝ)
    (hd : ∀ n, Tendsto (smallProp n) atTop (𝓝 (d n)))
    (ht : ∀ n, Tendsto (tailProp n) atTop (𝓝 (t n)))
    (ht0 : Tendsto t atTop (𝓝 0)) :
    ∃ δ : ℝ, Tendsto proportion atTop (𝓝 δ) := by
  have hm : Monotone d := by
    intro m n hmn
    exact le_of_tendsto_of_tendsto (hd m) (hd n) (Eventually.of_forall fun x => smallProp_monotone x hmn)
  have hb : BddAbove (Set.range d) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact le_of_tendsto (hd n) (Eventually.of_forall fun x => primeProportion_le_one _ x)
  let δ := ⨆ n, d n
  have hdδ : Tendsto d atTop (𝓝 δ) := tendsto_atTop_ciSup hm hb
  have hdtδ : Tendsto (fun n => d n + t n) atTop (𝓝 δ) := by
    simpa using hdδ.add ht0
  refine ⟨δ, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro l hl
    obtain ⟨n, hn⟩ := (tendsto_order.1 hdδ).1 l hl |>.exists
    filter_upwards [(tendsto_order.1 (hd n)).1 l hn] with x hx
    exact hx.trans_le (smallProp_le n x)
  · intro u hu
    obtain ⟨n, hn⟩ := (tendsto_order.1 hdtδ).2 u hu |>.exists
    filter_upwards [(tendsto_order.1 ((hd n).add (ht n))).2 u hn] with x hx
    exact (proportion_le_small_add_tail n x).trans_lt hx

theorem exact_target_of_truncations (d t : ℕ → ℝ) (e : ℝ)
    (hd : ∀ n, Tendsto (smallProp n) atTop (𝓝 (d n)))
    (ht : ∀ n, Tendsto (tailProp n) atTop (𝓝 (t n)))
    (ht0 : Tendsto t atTop (𝓝 0))
    (he : Tendsto (restrictedTailProp 22) atTop (𝓝 e))
    (hlo : 0.543 < d 22) (hhi : d 22 + e < 0.553) :
    ∃ δ : ℝ, |δ - 0.548| < 0.005 ∧ Tendsto proportion atTop (𝓝 δ) := by
  obtain ⟨δ, hδ⟩ := density_exists_of_truncations d t hd ht ht0
  have h₁ := le_of_tendsto_of_tendsto (hd 22) hδ
    (Eventually.of_forall (smallProp_le 22))
  have h₂ := le_of_tendsto_of_tendsto hδ ((hd 22).add he)
    (Eventually.of_forall (proportion_le_small_add_restricted_tail 22))
  exact ⟨δ, abs_lt.mpr ⟨by linarith, by linarith⟩, hδ⟩

theorem exact_target_of_short_certificate (d t : ℕ → ℝ) (e B E : ℝ)
    (hd : ∀ n, Tendsto (smallProp n) atTop (𝓝 (d n)))
    (ht : ∀ n, Tendsto (tailProp n) atTop (𝓝 (t n)))
    (ht0 : Tendsto t atTop (𝓝 0))
    (he : Tendsto (restrictedTailProp 22) atTop (𝓝 e))
    (hbottom : B - 1/4000 ≤ d 22)
    (htop : d 22 + e ≤ B + E + 1/4000)
    (hB : 0.54753886 < B - 1/4000)
    (hBE : B + E + 1/4000 < 0.55238942) :
    ∃ δ : ℝ, |δ - 0.548| < 0.005 ∧ Tendsto proportion atTop (𝓝 δ) := by
  exact exact_target_of_truncations d t e hd ht ht0 he (by linarith) (by linarith)

#print axioms divisor_square_mod_eight_one
#print axioms not_qualifies_mod_eight_one
#print axioms generator_iff_prime_tests
#print axioms least_generator_not_power
#print axioms density_exists_of_truncations
#print axioms exact_target_of_truncations
#print axioms tendsto_of_finite_approximations
#print axioms exact_target_of_short_certificate

end A356856Audit
