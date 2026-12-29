"""Check the source manifest. With --lean, build and audit in a prepared Lean environment."""
from pathlib import Path
import argparse
import hashlib
import os
import subprocess
import tempfile

root = Path(__file__).resolve().parent
modules = 'Spectral Local OddLocal Frame Arch LocalFrame Height Small Cube Sieve Main'.split()


def inventory():
    seen = set()
    for line in (root/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        digest, name = line.split('  ', 1)
        path = (root/name).resolve()
        if root not in path.parents or name in seen or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError('Invalid source or digest: ' + name)
        seen.add(name)
    if not all(name + '.lean' in seen for name in modules + ['Audit','CheckTarget']):
        raise ValueError('Incomplete Lean inventory')
    print('Checked', len(seen), 'source and evidence files.', flush=True)


def build(lean):
    version = subprocess.check_output([lean, '--version'], encoding='utf-8')
    print(version.strip(), flush=True)
    if 'version 4.34.1,' not in version:
        raise ValueError('Lean 4.34.1 required')
    with tempfile.TemporaryDirectory(prefix='a309027-') as dest:
        env = os.environ.copy()
        env['LEAN_PATH'] = os.pathsep.join(filter(None, [dest, env.get('LEAN_PATH')]))
        for name in modules + ['CheckTarget']:
            print('Checking', name, flush=True)
            subprocess.run([lean, '-j2', '-s65536', '--root=.', name+'.lean',
                            '-o', str(Path(dest)/(name+'.olean'))], check=True, env=env, cwd=root)
        subprocess.run([lean, '-j1', '-s65536', '--run', 'Audit.lean', 'Main', 'OMA.solution'],
                       check=True, env=env, cwd=root)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', help='Lean 4.34.1 executable, with OAI and Mathlib already on LEAN_PATH')
    args = parser.parse_args()
    inventory()
    if args.lean:
        build(args.lean)
