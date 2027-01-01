"""Rebuild the complete MO450771 proof against its pinned Lean and Mathlib."""
import argparse
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

from materialize import materialize, HERE

LEAN_COMMIT = '5045d0056413266e57c625dcd7c365b10e377c52'
MATHLIB_COMMIT = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
IMPORT = re.compile(r'^(?:(?:public|private|meta) )*import (?:all )?([A-Za-z0-9_.]+)', re.M)


def order(root, target):
    seen, ordered = set(), []

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        source = root.joinpath(*module.split('.')).with_suffix('.lean')
        if not source.exists():
            if module.startswith(('OAI.', 'Triangle', 'LowJets', 'HeightBridge')):
                raise RuntimeError(f'Missing source module {module}')
            return
        for imported in IMPORT.findall(source.read_text(encoding='utf8')):
            visit(imported)
        ordered.append(module)

    visit(target)
    return ordered


def replay(args):
    source, mathlib = args.out.resolve(), args.mathlib.resolve()
    lean = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    version = subprocess.check_output([lean, '--version'], text=True)
    if LEAN_COMMIT not in version or '4.34.1' not in version:
        raise RuntimeError(f'Wrong Lean: {version}')
    actual = subprocess.check_output(['git', '-C', str(mathlib), 'rev-parse', 'HEAD'], text=True).strip()
    if actual != MATHLIB_COMMIT:
        raise RuntimeError(f'Wrong Mathlib commit: {actual}')

    materialize(args.tariolle, source)
    libs = [source, mathlib/'.lake/build/lib/lean']
    libs += [p/'.lake/build/lib/lean' for p in (mathlib/'.lake/packages').iterdir() if p.is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)))

    if args.reuse_oai:
        shutil.copytree(args.reuse_oai.resolve(), source/'OAI', dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns('*.lean'))

    modules = order(source, 'TriangleMain')
    print(version.strip(), flush=True)
    print(f'{len(modules)} source modules in the import graph', flush=True)
    logs = source/'logs'
    logs.mkdir(exist_ok=True)
    for i, module in enumerate(modules, 1):
        path = Path(*module.split('.')).with_suffix('.lean')
        output = path.with_suffix('.olean')
        if args.reuse_oai and module.startswith('OAI.') and (source/output).exists():
            print(f'{i}/{len(modules)} REUSE {module}', flush=True)
            continue
        with (logs/(module+'.log')).open('wb') as log:
            run = subprocess.run([lean, '-j1', '-s65536', '--root=.', str(path), '-o', str(output)],
                                 cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT)
        diagnostic = (logs/(module+'.log')).read_text(encoding='utf8', errors='replace')
        if diagnostic:
            print(diagnostic, flush=True)
        if run.returncode:
            raise RuntimeError(f'Lean failed to compile {module}')
        print(f'{i}/{len(modules)} OK {module}', flush=True)

    if not args.skip_audit:
        with (logs/'kernel-audit.log').open('wb') as log:
            run = subprocess.run([lean, '-j1', '-s65536', '--run', 'Audit.lean'],
                                 cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT)
        result = (logs/'kernel-audit.log').read_text(encoding='utf8', errors='replace')
        print(result)
        if run.returncode or 'Fresh kernel accepted OMA.solution' not in result:
            raise RuntimeError('Fresh dependency-closure kernel replay failed')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tariolle', type=Path, required=True)
    parser.add_argument('--mathlib', type=Path, required=True)
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--out', type=Path, default=HERE/'.replay')
    parser.add_argument('--reuse-oai', type=Path, help='existing compiled OAI directory; always replay kernel afterward')
    parser.add_argument('--skip-audit', action='store_true', help='omit the additional empty-kernel replay')
    args = parser.parse_args()
    if args.reuse_oai and args.skip_audit:
        parser.error('reuse of OAI compiled files requires the final independent kernel audit')
    replay(args)
