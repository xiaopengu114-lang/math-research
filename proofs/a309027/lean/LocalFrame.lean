import Frame
import OddLocal

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
open Shape

noncomputable section
namespace A309027
variable {x : ℤ} {Y p n l : ℕ} [Fact l.Prime]

def gain (p n : ℕ) (P : Nat.Primes) : ℝ :=
  if P.val=2 then -19/8 else if P.val=3 then -3/8 else
    if P.val=p then (3/10)*n else 0

namespace Frame
variable (f : Frame (PadicAlgCl l) x Y)

theorem oddIntegral (hl : l ≠ 2) :
    JBound (f.t^2) 0 0 ∧ JBound (f.u^2) 0 0 := by
  have js := sJet f.hs hl
  have jd := (twoUnit hl).mul js
  norm_num at jd
  have hu := ((JBound.intCast (p:=l) x).add js.bound).div jd
  have hv := ((JBound.intCast (p:=l) x).neg.add js.bound).div jd
  rw [← f.t_sq] at hu
  rw [← f.u_sq] at hv
  norm_num at hu hv
  exact ⟨hu,hv⟩

theorem oddProduct (hp : p.Prime) (hY : Y=p^n) (hl : l≠2) :
    JExact (f.t^2*f.u^2)
      ((if l=3 then 1 else 0)+(n:ℝ)*(if l=p then 1 else 0))
      ((if l=3 then 1 else 0)+(n:ℝ)*(if l=p then 1 else 0)-1) := by
  have h3 := primeJet (l:=l) Nat.prime_three
  have hn := (primeJet (l:=l) hp).pow_loss n
  have hprod := h3.mul_loss hn
  have hb := (show JExact (2 : PadicAlgCl l) 0 (0-0) by simpa using twoUnit hl).pow_loss 5
  norm_num at hb
  have hb' : JExact (32 : PadicAlgCl l) 0 (0-1) := hb.mono (by norm_num)
  have h := hprod.div_loss hb'
  rw [sub_zero] at h
  rw [f.mul_sq,hY,Nat.cast_pow]
  exact h

theorem padOdd (hY : 0<Y) (hl : l≠2) (i : Fin 4) :
    square.padMin (f.aFamily i) (f.bFamily i) = 0 := by
  have jd := (twoUnit hl).mul (sJet f.hs hl)
  norm_num at jd
  have hb : VExact l f.b 0 := by
    have h : VExact l (f.b^2) 0 := by rw [f.hb]; exact jd.val
    have v := sqrtVal h
    norm_num at v
    exact v
  have : ∀ (a : PadicAlgCl l), a^2=(x:PadicAlgCl l)+f.s ∨ a^2= -(x:PadicAlgCl l)+f.s →
       a ≠ 0 → square.padMin a f.b=0 := by
    intro a ha hn
    have hs := sJet f.hs hl
    have ha' : JBound (a^2) 0 0 := by
      rcases ha with h|h
      · rw [h]; exact (JBound.intCast x).add hs.bound
      · rw [h]; exact (JBound.intCast x).neg.add hs.bound
    obtain ⟨A,v⟩ := VExact.exists (p:=l) hn
    have v2 := v.pow 2
    have hA := v2.bound_iff.mp ha'.val
    exact padMin_zero v hb (min_eq_right (by norm_num at hA; linarith))
  have ht := (f.good hY).1.1
  have hu := (f.good hY).2.1
  have ha : f.a ≠ 0 := by intro h; simp [Frame.t,h] at ht
  have hc : f.c ≠ 0 := by intro h; simp [Frame.u,h] at hu
  fin_cases i <;> simp [aFamily,bFamily]
  · exact this f.a (.inl f.ha) ha
  · exact this (-f.a) (.inl (by simpa using f.ha)) (neg_ne_zero.mpr ha)
  · exact this f.c (.inr f.hc) hc
  · exact this (-f.c) (.inr (by simpa using f.hc)) (neg_ne_zero.mpr hc)

theorem atOdd (hp : p.Prime) (hp2 : p≠2) (hp3 : p≠3) (hn : 11≤n)
    (hY : Y=p^n) (hl : l≠2) :
    ∃ d0 d1 d2 d3, loc l f.t d0 ∧ loc l (-f.t) d1 ∧
      loc l f.u d2 ∧ loc l (-f.u) d3 ∧ 4 * gain p n ⟨l,Fact.out⟩ ≤ d0+d1+d2+d3 := by
  have bounds := f.oddIntegral hl
  have product := f.oddProduct hp hY hl
  by_cases h3 : l=3
  · have hnp : l≠p := by omega
    simp [h3,hnp,hp3.symm] at product
    have prod' : JExact (f.t^2*f.u^2) 1 (1-1) := by simpa using product
    rcases jetSplit bounds.1 bounds.2 f.add_sq prod' with ⟨t,u⟩|⟨u,t⟩
    · have tt := rootLoss hl t
      have uu := rootZero hl u
      refine ⟨-3/4,-3/4,0,0,inactiveHalf hl tt,inactiveHalf hl tt.neg,
        inactiveZero hl uu,inactiveZero hl uu.neg,?_⟩
      norm_num [gain,hl,h3]
    · have tt := rootZero hl t
      have uu := rootLoss hl u
      refine ⟨0,0,-3/4,-3/4,inactiveZero hl tt,inactiveZero hl tt.neg,
        inactiveHalf hl uu,inactiveHalf hl uu.neg,?_⟩
      norm_num [gain,hl,h3]
  · by_cases he : l=p
    · have hm : (11:ℝ)≤n := by exact_mod_cast hn
      simp [he,hp3] at product
      rcases jetSplit bounds.1 bounds.2 f.add_sq product with ⟨t,u⟩|⟨u,t⟩
      · have tt := rootLoss hl t
        have close : JExact (f.u^2-1) n ((n:ℝ)-1) := by
          rw [show f.u^2-1= -(f.t^2) by linear_combination f.add_sq]
          exact t.neg
        obtain ⟨d,e,h1,h2,hs⟩ := nearPair hl hm close
        refine ⟨0,0,d,e,inactiveSmall hl tt (by linarith),inactiveSmall hl tt.neg (by linarith),
          h1,h2,?_⟩
        simp [gain,hp2,hp3,he]
        linarith
      · have uu := rootLoss hl u
        have close : JExact (f.t^2-1) n ((n:ℝ)-1) := by
          rw [show f.t^2-1= -(f.u^2) by linear_combination f.add_sq]
          exact u.neg
        obtain ⟨d,e,h1,h2,hs⟩ := nearPair hl hm close
        refine ⟨d,e,0,0,h1,h2,inactiveSmall hl uu (by linarith),inactiveSmall hl uu.neg (by linarith),?_⟩
        simp [gain,hp2,hp3,he]
        linarith
    · simp [h3,he] at product
      obtain ⟨t,u⟩ := jetSplitZero bounds.1 bounds.2 product.val
      have tt := rootZero hl t
      have uu := rootZero hl u
      refine ⟨0,0,0,0,inactiveZero hl tt,inactiveZero hl tt.neg,
        inactiveZero hl uu,inactiveZero hl uu.neg,?_⟩
      simp [gain,hl,h3,he]

end Frame
end A309027
