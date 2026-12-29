import LocalFrame
import Arch
import Spectral

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
open Shape

noncomputable section
namespace A309027

theorem gain_sum {p n : ℕ} (hp : p.Prime) (hp2 : p≠2) (hp3 : p≠3) :
    HasPrimeSum (gain p n) ((3/10)*n*log p - (19/8)*log 2 - (3/8)*log 3) := by
  have h1 := HasPrimeSum.single hp ((3/10)*(n:ℝ))
  have h2 := HasPrimeSum.single Nat.prime_two (-19/8)
  have h3 := HasPrimeSum.single Nat.prime_three (-3/8)
  have h := (h1.add h2).add h3
  convert h.congr (g:=gain p n) ?_ using 1
  · ring
  · intro P
    by_cases h2 : P.val=2
    · have hnp : P.val≠p := by omega
      simp [gain,h2,hp2.symm]
    · by_cases h3 : P.val=3
      · have hnp : P.val≠p := by omega
        simp [gain,h3,hp3.symm]
      · simp [gain,h2,h3]

namespace Frame
theorem map_aFamily {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    {x : ℤ} {Y : ℕ} (f : Frame K x Y) (σ : K →+* L) (i : Fin 4) :
    (f.map σ).aFamily i = σ (f.aFamily i) := by
  fin_cases i <;> simp [Frame.map,Frame.aFamily]

theorem map_bFamily {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    {x : ℤ} {Y : ℕ} (f : Frame K x Y) (σ : K →+* L) (i : Fin 4) :
    (f.map σ).bFamily i = σ (f.bFamily i) := rfl

variable {x : ℤ} {Y p n l : ℕ} [Fact l.Prime] (f : Frame (PadicAlgCl l) x Y)

theorem at_all (hp : p.Prime) (hp2 : p≠2) (hp3 : p≠3) (hn : 11≤n)
    (hY : Y=p^n) (hx : Odd x) :
    ∃ d : Fin 4 → ℝ,
      (∀ i, loc l (f.aFamily i/f.bFamily i) (d i) ∧ square.padMin (f.aFamily i) (f.bFamily i) ≤ 0) ∧
      (4:ℝ)*gain p n ⟨l,Fact.out⟩ ≤ ∑ i, (d i+square.padMin (f.aFamily i) (f.bFamily i)) := by
  by_cases he : l=2
  · have h1 := atTwo hx he f.hs f.ha f.hb
    have h2 := atTwo hx he f.hs (a:= -f.a) (by simpa using f.ha) f.hb
    have h3 := atTwo (x:= -x) hx.neg he f.hs (by simpa using f.hc) f.hb
    have h4 := atTwo (x:= -x) hx.neg he f.hs (a:= -f.c) (by simpa using f.hc) f.hb
    have h (i : Fin 4) : loc l (f.aFamily i/f.bFamily i) (-19/8) ∧
        square.padMin (f.aFamily i) (f.bFamily i)=0 := by
      fin_cases i <;> simpa [aFamily,bFamily] using (by first | exact h1 | exact h2 | exact h3 | exact h4)
    refine ⟨fun _ => -19/8,fun i => ⟨(h i).1,(h i).2.le⟩,?_⟩
    simp [fun i => (h i).2,gain,he]
  · have hy0 : 0<Y := by rw [hY]; exact pow_pos hp.pos _
    obtain ⟨d0,d1,d2,d3,h0,h1,h2,h3,hs⟩ := f.atOdd hp hp2 hp3 hn hY he
    let d : Fin 4 → ℝ := ![d0,d1,d2,d3]
    have hpad := f.padOdd hy0 he
    refine ⟨d,fun i => ⟨?_,(hpad i).le⟩,?_⟩
    · fin_cases i
      · simpa [d,aFamily,bFamily,t] using h0
      · simpa [d,aFamily,bFamily,t,neg_div] using h1
      · simpa [d,aFamily,bFamily,u] using h2
      · simpa [d,aFamily,bFamily,u,neg_div] using h3
    · simp only [hpad,add_zero,Fin.sum_univ_succ,d,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero]
      linarith

end Frame

/-- Explicit height bound for the prime-power equation, using the proved cyclic inequality. -/
theorem heightBound (x : ℤ) (p n : ℕ) (hp : p.Prime) (hp2 : p≠2) (hp3 : p≠3)
    (hn : 11≤n) (hx : Odd x) (he : x^2+8=3*(p:ℤ)^n) :
    log ((p:ℝ)^n) < 100 := by
  classical
  let Y := p^n
  have hY : 0<Y := pow_pos hp.pos _
  have he' : x^2+8=3*(Y:ℤ) := by simpa [Y] using he
  obtain ⟨f⟩ := Frame.exists_frame x Y he'
  obtain ⟨w,hw⟩ := square.exists_root Qbar
  by_contra! h
  have hH : 100≤log Y := by simpa [Y] using h
  have hg := gain_sum (n:=n) hp hp2 hp3
  have hcap := HasPrimeSum.zero
  have H := spectral square w f.ratioSet f.aFamily f.bFamily (12/5) (log Y/4+1/2)
    (gain p n) (fun _=>0) hw
    (fun z hz σ => ⟨fun _ => f.stable σ z hz,fun _ => f.inv_mem (f.stable σ z hz)⟩)
    (f.all_good hY) f.ratio_mem (by norm_num) hg.fin hcap.fin ?_ ?_ ?_
  · rw [hg.eq] at H
    have hl : log Y=(n:ℝ)*log p := by simp [Y,Real.log_pow]
    have hR : (f.ratioSet.card:ℝ) ≤ 8 := by exact_mod_cast f.card_le
    have h0 : (0:ℝ) < f.ratioSet.card := by exact_mod_cast f.ratio_nonempty
    have hr := Real.log_le_log h0 hR
    have h2 : log (2:ℝ) < 0.7 := by beal_num
    have h3 : log (3:ℝ) < 1.2 := by beal_num
    have h8 : log (8:ℝ) < 2.1 := by beal_num
    have hb : budget (12/5) < -0.5 := by unfold budget; beal_num
    have hmax : max 0 (log (f.ratioSet.card:ℝ)+budget (12/5)) ≤ 1.6 :=
      max_le (by norm_num) (by linarith)
    simp only [Shape.delta,Shape.e,Shape.n,Nat.cast_ofNat,Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at H
    rw [show √(4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)],show (2:ℝ)*(f.ratioSet.card:ℝ)/2=(f.ratioSet.card:ℝ) by ring] at H
    nlinarith only [H,hl,h2,h3,hmax,hH]
  · intro i σ
    simpa only [Frame.map_aFamily,Frame.map_bFamily] using (f.map σ).archBound hY hH i
  · intro P σ
    rcases P with ⟨l,hl⟩
    letI : Fact l.Prime := ⟨hl⟩
    have hh := (f.map σ).at_all hp hp2 hp3 hn rfl hx
    obtain ⟨d,hd,hs⟩ := hh
    refine ⟨d,?_,?_⟩
    · intro i
      simpa only [Frame.map_aFamily,Frame.map_bFamily,loc] using hd i
    · simpa only [Frame.map_aFamily,Frame.map_bFamily,Fintype.card_fin,Nat.cast_ofNat] using hs
  · rw [hcap.eq]
    linarith

#print axioms heightBound

end A309027
