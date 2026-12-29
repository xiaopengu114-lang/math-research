#!/usr/bin/env python3
"""Rebuild the A245046 proof in an existing OpenAI/math Lean environment.
Run from a prepared checkout of the pinned OpenAI/math repository:
    cd lean
    lake build OAI.NumberTheory.Vojta.Main OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Algebra
    lake env python /path/to/reproduce.py
No proof of an OAI comparator challenge is used as an input.
"""
from pathlib import Path
import sys, json, os, subprocess, tempfile, hashlib, re
src = Path(__file__).resolve().parent
revision = '0364b3e06d1c3b91010358658966a9ae79491f15'
pin = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
def capture(*args):
    return subprocess.check_output(args, encoding='utf8').strip()
if capture('git','rev-parse','HEAD') != revision:
    raise SystemExit('Unexpected OpenAI/math revision')
if not (Path('OAI')/'NumberTheory/Vojta/Main.lean').is_file():
    raise SystemExit('Please run from the lean directory of the pinned checkout')
if '4.34.1' not in capture('lean','--version'):
    raise SystemExit('Expected Lean 4.34.1')
if next(p['rev'] for p in json.loads(Path('lake-manifest.json').read_text())['packages'] if p['name']=='mathlib') != pin:
    raise SystemExit('Unexpected Mathlib pin')
def check_pins():
    lines=(src/'evidence/oai-source-pins.tsv').read_text(encoding='utf-8-sig').splitlines()[1:]
    for line in lines:
        name, blob=line.split('\t')
        file=Path(*name.split('.')).with_suffix('.lean')
        data=file.read_bytes().replace(b'\r\n', b'\n')
        actual=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\x00'+data).hexdigest()
        if actual!=blob:
            raise SystemExit(f'Unexpected source content for {name}')
    print(f'Checked {len(lines)} OAI source files',flush=True)
check_pins()
modules = 'A245046 Descent HeightTransfer Specialize Counting Squarefree Concrete DoubleCount Golden CurveGeometry SurfaceGeometry Bridge Archimedean NormBound Exceptional Orbit Ambient Rational Charts ChartSmooth Integral Avoid Fixed Contact ModelChart ExplicitCurve ExplicitSurface Coordinates Jacobian Sections Systems External BaseLine IntegralModel Divisors CurveCrossing ConcreteModels LineSections PointRep Adjunction BundleProduct EquationClass GeometricReduction CanonicalLine SurfaceCharts CurveSection SurfaceSection LocalBoundary BoundaryChart ChartCoords QuarticAxes PlaneCrossing SurfaceCoords NativeCurve NativeSurface Solution'.split()
if '--reduction-only' in sys.argv:
    modules = modules[:modules.index('Sections')]
# Compare the full predicate with the pinned upstream text, without importing it.
official=(src/'evidence'/'statement.txt').read_text(encoding='utf-8-sig')
body=(src/'Bridge.lean').read_text(encoding='utf-8-sig')
goal=official.split('def solutions',1)[1].split('theorem main',1)[0].strip()
actual=body.split('def catalogue',1)[1].split('example (n',1)[0].strip()
assert goal == actual, 'Different catalogue predicate'
target=official.split('theorem main : ',1)[1].split(' := by',1)[0].replace('solutions','catalogue')
assert ('theorem solution : '+target+' :=') in (src/'Solution.lean').read_text(encoding='utf-8-sig')
print('Catalogue predicate and theorem statement match',flush=True)
available = set()
for name in modules + ['Replay']:
    body=(src/(name+'.lean')).read_text(encoding='utf-8-sig')
    for dep in re.findall(r'^import\s+([\w.]+)', body, re.M):
        if dep.startswith(('Lean.', 'Mathlib.', 'OAI.')):
            continue
        if dep not in available:
            raise SystemExit(f'Unexpected import order: {name} needs {dep}')
    available.add(name)
if '--check-only' in sys.argv:
    print(f'Source and import-order checks passed for {len(available)} files. No elaboration or replay requested.')
    sys.exit(0)
with tempfile.TemporaryDirectory(prefix='a245046-') as tmp:
    env = dict(os.environ)
    env['LEAN_PATH'] = tmp + os.pathsep + env.get('LEAN_PATH','')
    def run(*args):
        subprocess.run(['lean','-j1','-s65536',*map(str,args)],env=env,check=True)
    for mod in modules:
        print('Building',mod,flush=True)
        run('--root='+str(src),src/(mod+'.lean'),'-o',Path(tmp)/(mod+'.olean'))
    if 'External' in modules:
        run('--run',src/'Replay.lean','Solution','OMA.solution')
    else:
        run('--run',src/'Replay.lean','ExplicitSurface','A245046.explicit_reduction')
