import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

namespace A309027

structure Mask where
  r : ℕ
  bits : ℕ
  deriving DecidableEq

def Mask.Valid (w : Mask) : Prop :=
  0 < w.r ∧ ∀ i : Fin w.r, w.bits.testBit ((i.val^2+8)%w.r) = true

instance (w : Mask) : Decidable w.Valid := by unfold Mask.Valid; infer_instance

def rejects (q y : ℕ) (w : Mask) : Prop :=
  w.bits.testBit ((3*y^q)%w.r) = false

instance (q y : ℕ) (w : Mask) : Decidable (rejects q y w) := by
  unfold rejects; infer_instance

theorem maskSound (w : Mask) (hw : w.Valid) (x : ℤ) (y q : ℕ)
    (h : x^2+8=3*(y:ℤ)^q) : ¬ rejects q y w := by
  letI : NeZero w.r := ⟨hw.1.ne'⟩
  let a := (x : ZMod w.r).val
  have ha : a < w.r := ZMod.val_lt _
  have hv := hw.2 ⟨a,ha⟩
  have he := congrArg (Int.cast : ℤ → ZMod w.r) h
  push_cast at he
  have hm : (a^2+8)%w.r = (3*y^q)%w.r := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    push_cast
    rw [show (a:ZMod w.r) = (x:ZMod w.r) from ZMod.natCast_zmod_val _]
    exact he
  change w.bits.testBit ((a^2+8)%w.r)=true at hv
  rw [hm] at hv
  unfold rejects
  rw [hv]
  decide

theorem sieveSound (q j : ℕ) (ws : List Mask) (hws : ∀ w ∈ ws, w.Valid)
    (hcert : ∀ i : Fin j, 0 < i.val → (8*i.val+3)%3 ≠ 0 →
      ∃ w ∈ ws, rejects q (8*i.val+3) w)
    (x : ℤ) (y : ℕ) (hy : y%8=3) (hy3 : y%3≠0) (hy11 : 11≤y) (hsmall : y<8*j) :
    x^2+8 ≠ 3*(y:ℤ)^q := by
  intro he
  let i := y/8
  have hi : i<j := by omega
  have hi0 : 0 < i := by omega
  have hval : y=8*i+3 := by omega
  have himod : (8*i+3)%3≠0 := by rwa [← hval]
  obtain ⟨w,hw,hr⟩ := hcert ⟨i,hi⟩ hi0 himod
  apply maskSound w (hws w hw) x y q he
  simpa only [hval] using hr

def ws11 : List Mask := [⟨397,309083784797242968008788363597776994114406482987975543905327334069371015963100839964974208918374142636107702833468283824⟩,⟨283,1274023920223597733993844775130611261845279006962910972185268282762779000263767151465⟩,⟨293,12405339775515611491033985723787179316183103726583776537674899855330914233184206295815060⟩,⟨41,1660894525401⟩,⟨359,55766994875422494476517497265155584563285834570923014449307534995939608537245155505962338067400328791162626⟩,⟨31,491239204⟩,⟨257,155421798586045835159321752655573167813607273075308468508870810918730888583121⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem valid11 : ∀ w ∈ ws11, w.Valid := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem cert11 : ∀ i : Fin 2048, 0 < i.val → (8*i.val+3)%3 ≠ 0 →
    ∃ w ∈ ws11, rejects 11 (8*i.val+3) w := by decide +kernel

def ws13 : List Mask := [⟨79,53138041054353991612198⟩,⟨73,5363913953028298989557⟩,⟨181,2287549829033061906155722100861355109024403044108483512⟩,⟨101,1403805658254025069857014444956⟩,⟨17,71633⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem valid13 : ∀ w ∈ ws13, w.Valid := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem cert13 : ∀ i : Fin 512, 0 < i.val → (8*i.val+3)%3 ≠ 0 →
    ∃ w ∈ ws13, rejects 13 (8*i.val+3) w := by decide +kernel

def ws17 : List Mask := [⟨307,28893235037786550401382085578215226279364341863542230972458164797891164575524521389872567145⟩,⟨53,8286138732041110⟩,⟨19,193377⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem valid17 : ∀ w ∈ ws17, w.Valid := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem cert17 : ∀ i : Fin 64, 0 < i.val → (8*i.val+3)%3 ≠ 0 →
    ∃ w ∈ ws17, rejects 17 (8*i.val+3) w := by decide +kernel

def ws19 : List Mask := [⟨89,546099231351688208476747737⟩,⟨107,1815622982004630844151858862927⟩,⟨5,28⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem valid19 : ∀ w ∈ ws19, w.Valid := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem cert19 : ∀ i : Fin 32, 0 < i.val → (8*i.val+3)%3 ≠ 0 →
    ∃ w ∈ ws19, rejects 19 (8*i.val+3) w := by decide +kernel

def ws23 : List Mask := [⟨227,12496002524891711288882452676907752969583838987847680609692973701965⟩,⟨11,839⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem valid23 : ∀ w ∈ ws23, w.Valid := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem cert23 : ∀ i : Fin 16, 0 < i.val → (8*i.val+3)%3 ≠ 0 →
    ∃ w ∈ ws23, rejects 23 (8*i.val+3) w := by decide +kernel

def ws29 : List Mask := [⟨31,491239204⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem valid29 : ∀ w ∈ ws29, w.Valid := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem cert29 : ∀ i : Fin 4, 0 < i.val → (8*i.val+3)%3 ≠ 0 →
    ∃ w ∈ ws29, rejects 29 (8*i.val+3) w := by decide +kernel

def ws31 : List Mask := [⟨29,287503262⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem valid31 : ∀ w ∈ ws31, w.Valid := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem cert31 : ∀ i : Fin 4, 0 < i.val → (8*i.val+3)%3 ≠ 0 →
    ∃ w ∈ ws31, rejects 31 (8*i.val+3) w := by decide +kernel

def ws37 : List Mask := [⟨17,71633⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem valid37 : ∀ w ∈ ws37, w.Valid := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem cert37 : ∀ i : Fin 2, 0 < i.val → (8*i.val+3)%3 ≠ 0 →
    ∃ w ∈ ws37, rejects 37 (8*i.val+3) w := by decide +kernel

def ws41 : List Mask := [⟨7,46⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem valid41 : ∀ w ∈ ws41, w.Valid := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem cert41 : ∀ i : Fin 2, 0 < i.val → (8*i.val+3)%3 ≠ 0 →
    ∃ w ∈ ws41, rejects 41 (8*i.val+3) w := by decide +kernel

end A309027

