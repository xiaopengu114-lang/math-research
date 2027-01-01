"""Reconstruct the exact verified Lean sources from pinned dependencies."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import shutil
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
TARIOLLE_COMMIT = '6522ae7557925a0ee732793bb2fca1a327e5e451'


def canonical(data):
    return data.replace(b'\r\n', b'\n')


def digest(data):
    return sha256(canonical(data)).hexdigest()


def checked(data, expected, name):
    if digest(data) != expected:
        raise RuntimeError(f'SHA-256 mismatch: {name}')
    return canonical(data)


def materialize(tariolle, out):
    tariolle, out = tariolle.resolve(), out.resolve()
    commit = subprocess.check_output(['git', '-C', str(tariolle), 'rev-parse', 'HEAD'], text=True).strip()
    if commit != TARIOLLE_COMMIT:
        raise RuntimeError(f'Tariolle checkout at {commit}; expected {TARIOLLE_COMMIT}')
    manifest = json.loads((HERE/'source-hashes.json').read_text(encoding='utf8'))
    patches = json.loads((HERE/'dependency-deltas.json').read_text(encoding='utf8'))
    out.mkdir(parents=True, exist_ok=True)

    for name, patch in patches.items():
        old = checked((tariolle/'lean'/patch['source']).read_bytes(), patch['before'], patch['source'])
        lines = old.decode('utf8').splitlines(keepends=True)
        for first, last, changed in reversed(patch['edits']):
            lines[first:last] = changed
        data = checked(''.join(lines).encode('utf8'), patch['after'], name)
        (out/name).write_bytes(data)

    for path in sorted((HERE/'lean').glob('*.lean')):
        (out/path.name).write_bytes(checked(path.read_bytes(), manifest[path.name], path.name))

    with zipfile.ZipFile(HERE/'oai-source.zip') as archive:
        expected = {name for name in manifest if name.startswith('OAI/')}
        if set(archive.namelist()) != expected:
            raise RuntimeError('OAI archive contents do not match the pinned manifest')
        for name in sorted(expected):
            relative = Path(name)
            if relative.is_absolute() or '..' in relative.parts:
                raise RuntimeError(f'Unsafe archive entry: {name}')
            dest = out/relative
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(checked(archive.read(name), manifest[name], name))

    subprocess.run([sys.executable, str(out/'make_certificate.py')], cwd=out, check=True)
    for name, expected in manifest.items():
        checked((out/name).read_bytes(), expected, name)
    print(f'PASS: {len(manifest)} exact Lean/source file hashes checked (LF line endings)')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tariolle', type=Path, required=True)
    parser.add_argument('--out', type=Path, default=HERE/'.replay')
    args = parser.parse_args()
    materialize(args.tariolle, args.out)
