"""Produce the exact positive record indices as decimal files with LF endings.
Reparse each one and verify it by integer equality. No leading zeros.
The first negative index has the opposite sign and smaller absolute value,
by exactly 2*d. It is recoverable without another long integer computation.
"""
import sys, hashlib, json, os
from pathlib import Path
from gmpy2 import mpz
from res420 import stamp
from large_pi import slow_priority

def main(prefix,output):
    d=json.loads(Path(prefix+'cert.json').read_text(encoding='ascii'))['d']
    if d not in [55,823116029]:raise ValueError('unknown offset')
    r=5 if d==55 else 6
    out=Path(output)
    out.mkdir(exist_ok=True,parents=True)
    report={}
    for side in ['X','Y']:
        raw=Path(prefix+side+'.bin').read_bytes()
        k=mpz.from_bytes(raw,'big')
        entry={'bits':k.bit_length(),'binary_sha256':hashlib.sha256(raw).hexdigest()}
        del raw
        stamp('converting',side,'bits',entry['bits'])
        text=k.digits(10)
        if text[:1] in ['0','-'] or not text.isdigit():
            raise ArithmeticError('bad decimal conversion')
        tail=60
        entry.update(digits=len(text),first=text[:tail],last=text[-tail:],
            negative_distance_tail=str((k-2*d)%10**tail).zfill(min(tail,len(text))))
        f=out/('R'+str(r)+'-'+side+'.txt')
        with f.open('wb') as stream:
            stream.write(text.encode('ascii'))
            stream.write(b'\n')
        del text
        stamp('wrote',f,entry['digits'],'digits, checking round trip')
        check=f.read_bytes()
        entry.update(file_sha256=hashlib.sha256(check).hexdigest())
        if not (len(check)==entry['digits']+1 and check.endswith(b'\n') and mpz(check,10)==k):
            raise ArithmeticError('decimal reparse error')
        del check
        report[side]=entry
        print(json.dumps(entry),flush=True)
        stamp('round-trip passed',side)
    (out/'digits.json').write_text(json.dumps(report,indent=2)+'\n',encoding='ascii')
if __name__=='__main__':
    slow_priority()
    main(sys.argv[1],sys.argv[2])
