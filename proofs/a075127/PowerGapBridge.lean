import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- @xiaopengu114-lang with OpenAI Codex.
Conditional reductions only. SafeBound and GapBound are hypotheses.
H3 and H4 follow @lastguru-net, open-math-agents PR 290376.
GapLeaf follows @anywheredoor, PR 169270. -/
namespace PowerGapBridge
open Finset

def SafeBound : Prop :=
  ∀ m y p q : ℕ, 3 ≤ m → Odd m → 5 ≤ p → 3 ≤ q → m ^ p ≠ 2 * y ^ q + 1

def GapBound : Prop :=
  ∀ m y p q : ℕ, 3 ≤ m → Odd m → Odd y → 5 ≤ p → 3 ≤ q →
    m ^ p + 2 ≠ y ^ q ∧ y ^ q + 2 ≠ m ^ p

def H3 : Prop :=
  ∀ p q m a b : ℕ, p.Prime → Odd p → q.Prime → Odd q → p ≠ q → 5 ≤ p →
    1 ≤ a → 2 ≤ b → Nat.Coprime p a → Nat.Coprime a b →
    (∀ l : ℕ, l.Prime → l ∣ b → p ∣ l-1) →
    m = 2*a^q+1 → (∑ i ∈ range p, m^i) ≠ b^q

def H4 : Prop :=
  ∀ p q m a b : ℕ, p.Prime → Odd p → q.Prime → Odd q → p ≠ q → 5 ≤ p →
    1 ≤ a → 2 ≤ b → Nat.Coprime p b → Nat.Coprime a b →
    (∀ l : ℕ, l.Prime → l ∣ b → p ∣ l-1) →
    m = 2*(p^(q-1)*a^q)+1 → (∑ i ∈ range p, m^i) ≠ p*b^q

def GapLeaf : Prop :=
  ∀ a b p q : ℕ, Odd a → Odd b → Nat.Coprime a b →
    p.Prime → q.Prime → 3 ≤ p → 3 ≤ q → p ≠ q →
    27 ≤ a ^ p → a ^ p + 2 ≠ b ^ q

private theorem geom (t p : ℕ) :
    (2*t+1)^p = 2*t*(∑ i ∈ range p, (2*t+1)^i)+1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith only [ih]

theorem safeUntwisted (h : SafeBound) : H3 := by
  intro p q m a b _ _ hq oq _ hp ha _ _ _ _ hm he
  have hq' : 3 ≤ q := by obtain ⟨k,hk⟩ := oq; have := hq.two_le; omega
  have hm' : 3 ≤ m := by have : 0 < a^q := by positivity
                         omega
  apply h m (a*b) p q hm' ⟨a^q,hm⟩ hp hq'
  subst m
  rw [geom, he, mul_pow]
  ring

theorem safeTwisted (h : SafeBound) : H4 := by
  intro p q m a b _ _ hq oq _ hp ha _ _ _ _ hm he
  have hq' : 3 ≤ q := by obtain ⟨k,hk⟩ := oq; have := hq.two_le; omega
  have hpos : 0 < p^(q-1)*a^q := by positivity
  apply h m (p*a*b) p q (by omega) ⟨p^(q-1)*a^q,hm⟩ hp hq'
  subst m
  have e : p^(q-1)*p = p^q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [geom, he, mul_pow, mul_pow, ← e]
  ring

private theorem odd_base {a p : ℕ} (o : Odd a) (h : 27 ≤ a^p) : 3 ≤ a := by
  by_contra! hlt
  obtain ⟨k,hk⟩ := o
  have ha : a = 1 := by omega
  simp [ha] at h

theorem gapTwo (h : GapBound) : GapLeaf := by
  intro a b p q oa ob _ pp pq hp hq hn ha e
  by_cases h5 : 5 ≤ p
  · exact (h a b p q (odd_base oa ha) oa ob h5 hq).1 e
  · have h4 : ¬ Nat.Prime 4 := by decide
    have h5' : 5 ≤ q := by
      have : p ≠ 4 := fun he => h4 (he ▸ pp)
      have : q ≠ 4 := fun he => h4 (he ▸ pq)
      omega
    exact (h b a q p (odd_base ob (by omega : 27 ≤ b^q)) ob oa h5' hp).2 e

end PowerGapBridge
