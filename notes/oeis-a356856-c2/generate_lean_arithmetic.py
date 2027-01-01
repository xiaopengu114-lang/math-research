"""Emit a fixed-point arithmetic certificate for the short grouped data.

The group coefficients are independently computed by Python. Their connection
to the finite model remains a separate combinatorial formalization obligation.
"""
import json
from pathlib import Path

root = Path(__file__).parent
data = json.loads((root/'short_groups.json').read_text(encoding='utf-8'))
scale = 10**30
outer = data['outer']
groups = data['groups']


def floor_product(p):
    value = scale
    for q in outer:
        f = sum(c*q**i for i,c in enumerate(p))
        num = (q-2)*q**8+f
        den = (q-1)*q**8
        assert 0 <= num <= den
        value = value*num//den
    return value


header = f'''import Lean

namespace A356856Certificate

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def outerPrimes : List Int := [{', '.join(map(str,outer))}]
def scale : Int := {scale}
def localDen : Int := {data['local_den']}

def evalPoly (p : List Int) (q : Int) : Int :=
  p.foldr (fun c x => c + q * x) 0

def outerFloor (p : List Int) : Int :=
  outerPrimes.foldl (fun n q =>
    (n * ((q - 2) * q^8 + evalPoly p q)) / ((q - 1) * q^8)) scale

structure Row where
  poly : List Int
  b : Int
  e : Int
  floor : Int

def Row.Checked (r : Row) : Prop := outerFloor r.poly = r.floor
instance (r : Row) : Decidable r.Checked := inferInstanceAs (Decidable (_ = _))
'''

definitions = []
theorems = []
for i,(p,b,e) in enumerate(groups):
    v = floor_product(p)
    definitions.append(f'def row{i} : Row := ⟨[{", ".join(map(str,p))}], {b}, {e}, {v}⟩')
    theorems.append(f'theorem row{i}_checked : row{i}.Checked := by decide +kernel')

names = ', '.join(f'row{i}' for i in range(len(groups)))
proofs = '\n'.join(f'  apply AllChecked.cons row{i}_checked' for i in range(len(groups)))
footer = f'''
def rows : List Row := [{names}]

inductive AllChecked : List Row → Prop
  | nil : AllChecked []
  | cons {{r : Row}} {{rs : List Row}} : r.Checked → AllChecked rs → AllChecked (r :: rs)

theorem rows_checked : AllChecked rows := by
  unfold rows
{proofs}
  exact AllChecked.nil

def bNum : Int := rows.foldl (fun n r => n + r.b*r.floor) 0
def eNum : Int := rows.foldl (fun n r => n + r.e*r.floor) 0
def err : Int := (outerPrimes.length : Int) * rows.foldl (fun n r =>
  n + (Int.natAbs r.b : Int) + (Int.natAbs r.e : Int)) 0
def denominator : Int := scale * localDen

-- Each rounded product has error <= length(outerPrimes)/scale if the
-- local factors are in [0,1]. err charges this for the signed coefficients.
theorem checked_integer_bounds :
    0 < denominator ∧ 0 ≤ err ∧
    54753886 * denominator * 4000 < ((bNum - err) * 4000 - denominator) * 100000000 ∧
    (4000 * (bNum + eNum + err) + denominator) * 100000000 <
      55238942 * denominator * 4000 := by
  decide +kernel

#print axioms rows_checked
#print axioms checked_integer_bounds

end A356856Certificate
'''
(root/'FiniteArithmetic.lean').write_text(header+'\n'+'\n'.join(definitions)+'\n'+'\n'.join(theorems)+'\n'+footer,encoding='utf-8')
