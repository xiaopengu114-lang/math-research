/- Supplementary audit of (10). Place beside Tradeoff.lean after compiling it.
   Only the definitions Vec, sqnorm and Witness are used. -/
import Tradeoff
namespace MatchingAudit
open ThreePairs

theorem cone {s r : ℝ} (hs : 0 ≤ s) (hs3 : s < 3) (he : s^2+3*r^2 < 12) :
    Witness 1 1 s r r r := by
  have hm : s < Real.sqrt (12-3*r^2) := (Real.lt_sqrt hs).mpr (by linarith)
  obtain ⟨t,hst,ht⟩ := exists_between (lt_min hs3 hm)
  obtain ⟨ht3,hte⟩ := lt_min_iff.mp ht
  have ht0 := hs.trans_lt hst
  have ht2 := (Real.lt_sqrt ht0.le).mp hte
  have hts : s^2 < t^2 := by nlinarith
  let z := t/3
  have hz : 0 < 1-z^2 := by
    dsimp [z]
    nlinarith [sq_lt_sq' (by linarith : -3 < t) ht3]
  let x := Real.sqrt (1-z^2)
  let y := Real.sqrt (3*(1-z^2)/4)
  have hx : x^2 = 1-z^2 := Real.sq_sqrt hz.le
  have hy : y^2 = 3*(1-z^2)/4 := Real.sq_sqrt (by positivity)
  have hz2 : 9*z^2=t^2 := by dsimp [z]; ring
  refine ⟨(x,0,z),(-x/2,y,z),(-x/2,-y,z),?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [sqnorm,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;>
    linarith only [hx,hy,hz2,hts,ht2]

theorem witnessCriterion {s r : ℝ} (hs : 0 ≤ s) :
    Witness 1 1 s r r r ↔ s < 3 ∧ s^2+3*r^2 < 12 := by
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,ha,hb,hc,hd⟩
    have nonneg (d : Vec) : 0 ≤ sqnorm d := by unfold sqnorm; positivity
    have id1 : sqnorm (u+v+w) + sqnorm (u-v) + sqnorm (u-w) + sqnorm (v-w)
        = 3*(sqnorm u+sqnorm v+sqnorm w) := by
      simp only [sqnorm,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
      ring
    have id2 : sqnorm (u+v+w) + sqnorm (u+v-w) + sqnorm (u-v+w) + sqnorm (u-v-w)
        = 4*(sqnorm u+sqnorm v+sqnorm w) := by
      simp only [sqnorm,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
      ring
    constructor
    · have h : s^2 < 9 := by
        linarith only [ha,hu,hv,hw,id1,nonneg (u-v),nonneg (u-w),nonneg (v-w)]
      nlinarith only [h,hs]
    · linarith only [ha,hb,hc,hd,id2,hu,hv,hw]
  · exact fun h => cone hs h.1 h.2

theorem threshold {r : ℝ} (hr : 0 ≤ r) :
    Witness 1 1 0 r r r ↔ r < 2 := by
  rw [witnessCriterion le_rfl]
  constructor
  · intro h
    nlinarith [h.2]
  · intro h
    constructor <;> nlinarith

#print axioms cone
#print axioms witnessCriterion
#print axioms threshold
end MatchingAudit
