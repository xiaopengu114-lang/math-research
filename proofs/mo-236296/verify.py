"""Convenience entry point. The proof scripts in certificate/ also run independently.
Default: verify SHA-256 checksums, then run both exact proof checks in a fresh process.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DATA = HERE / 'certificate'

def check_files():
    expected = {}
    for line in (HERE/'SHA256SUMS.txt').read_text('utf-8').splitlines():
        digest, name = line.split('  ', 1)
        path = (HERE / name).resolve()
        if HERE not in path.parents or path in expected:
            raise ValueError('Malformed manifest entry: '+name)
        actual = sha256(path.read_bytes()).hexdigest()
        if actual != digest:
            raise ValueError('SHA-256 mismatch: '+name)
        expected[path] = digest
    required = {'verify_rational.py','verify_low_exact.py'}
    required.update('band%d.%s' % (i,ext) for i in range(5) for ext in ('json','npz'))
    if not all((DATA/t).resolve() in expected for t in required):
        raise ValueError('Incomplete proof data manifest')
    print('SHA-256 OK:',len(expected),'files', flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--hashes-only', action='store_true')
    opt = parser.parse_args()
    if opt.workers < 1:
        parser.error('workers must be positive')
    if not __debug__ or sys.version_info < (3,10):
        parser.error('Use Python 3.10+ without -O')
    check_files()
    if opt.hashes_only:
        return
    for name, extra in [('verify_low_exact.py', []),
                        ('verify_rational.py', ['--workers',str(opt.workers)])]:
        subprocess.run([sys.executable,'-B','-u',str(DATA/name),*extra],
                       cwd=DATA, check=True)
    print('Both exact finite verifications passed.')

if __name__ == '__main__':
    main()
