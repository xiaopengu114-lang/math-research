"""Build MO 311485 with the pinned OAI library or with MIT's two checked exports.

Run under a matching Lake environment, or supply --mathlib and --bin.
No network operations. Use a new scratch directory for each run.
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLS = ROOT / "replay"
SOURCES = "MO311485 Quadratic Poles Twist Regular Bilateral Consequences Classes Converse Discriminant Orientations Relative DegreeTowers Radicals Signs SignedArray".split()
PIN = "5045d0056413266e57c625dcd7c365b10e377c52"
EXPORTS = [
    ("Schanuel", "OAI.NumberTheory.Transcendence.schanuel",
     "b79c97f7d5e9717965b87f8d491e9661642ddad8f9949be8b7815ecffeb54556", "S"),
    ("SchanuelDiscrepancies", "OAI.NumberTheory.Transcendence.Schanuel.exists_derivation_discrepancy_eq",
     "20719a7cfe5f267dfc5856f0c91e33168684784f7f94d06031997bb006ee3b54", "D"),
]

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", required=True, type=Path, help="New, empty build directory")
    p.add_argument("--exports", type=Path, help="Directory containing both MIT .ndjson.zst files")
    p.add_argument("--bin", type=Path, help="Matching Lean toolchain bin directory")
    p.add_argument("--mathlib", type=Path, help="Local checkout of the pinned and built Mathlib")
    p.add_argument("--overlay", type=Path, help="Optional additional compiled Mathlib root")
    args = p.parse_args()
    build = args.build.resolve()
    if build.exists() and any(build.iterdir()):
        raise SystemExit("Use an empty build directory to avoid reusing unverified artifacts.")
    build.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env.update(LEAN_NUM_THREADS="2", PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    if not __debug__:
        raise SystemExit("Use normal Python with assertions enabled.")
    if args.bin:
        b = args.bin.resolve()
        env["PATH"] = str(b) + os.pathsep + env.get("PATH", "")
        env["LEAN_SYSROOT"] = str(b.parent)
    lean = shutil.which("lean", path=env.get("PATH"))
    if not lean:
        raise SystemExit("Lean executable missing")
    if args.mathlib:
        m = args.mathlib.resolve()
        libs = [m / ".lake/build/lib/lean"] + [
            x / ".lake/build/lib/lean" for x in (m / ".lake/packages").iterdir() if x.is_dir()]
        env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
    env["LEAN_PATH"] = str(build) + os.pathsep + env.get("LEAN_PATH", "")
    artifacts = {}
    if args.overlay:
        overlay = args.overlay.resolve()
        for f in overlay.rglob("*.olean"):
            if not f.is_relative_to(overlay / "Mathlib"):
                raise SystemExit("Only supplemental Mathlib files may be used in this overlay")
            stem = str(f.with_suffix(""))
            suffixes = [[".olean", ".olean.server", ".olean.private"], [".ir.sig", ".ir"]]
            artifacts[".".join(f.relative_to(overlay).with_suffix("").parts)] = [
                [stem + x for x in xs if Path(stem + x).is_file()] for xs in suffixes]
    print("Additional Mathlib modules:", len(artifacts), flush=True)
    def setup(name):
        data = dict(name=name, isModule=False, dynlibs=[], plugins=[], options={}, importArts=artifacts)
        f = build / (name + ".json")
        f.write_text(json.dumps(data), encoding="utf8")
        return f
    def run(label, *cmd, expect=None):
        t0 = time.monotonic()
        print("START", label, flush=True)
        r = subprocess.run(list(map(str, cmd)), cwd=build, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        text = r.stdout.decode("utf8", "replace")
        (build / (label + ".log")).write_text(text, encoding="utf8")
        if text:
            print(text.strip(), flush=True)
        if r.returncode or "PANIC" in text or "sorryAx" in text or "declaration uses 'sorry'" in text:
            raise SystemExit(f"Failed check {label}, exit {r.returncode}")
        if expect and not Path(expect).is_file():
            raise SystemExit(f"Missing build file after {label}")
        print(f"OK {label} [{time.monotonic()-t0:.1f}s]", flush=True)
        return text
    version = run("toolchain", lean, "--version")
    if "version 4.34.1," not in version or PIN not in version:
        raise SystemExit("Use the official Lean v4.34.1 toolchain.")
    def compile_lean(name, extra_source=None, emit=True):
        path = build / (name + ".lean")
        if extra_source is None:
            shutil.copyfile(ROOT / path.name, path)
        else:
            path.write_text(extra_source, encoding="utf8")
        print(path.name, hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)
        body = path.read_text(encoding="utf8")
        if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", body):
            raise SystemExit(f"Unexpected token in {name}")
        dst = path.with_suffix(".olean")
        return run(name, lean, "-j2", "-s65536", "-DwarningAsError=true", "--root=.",
                   "--setup=" + str(setup(name)), path.name,
                   *(["-o", dst.name] if emit else []), expect=dst if emit else None)
    if args.exports:
        print("Mode: pinned proof exports, incremental kernel replay", flush=True)
        roots = []
        for n in SOURCES:
            for k in re.findall(r"^import (Mathlib\.[\w.]+)", (ROOT/(n+".lean")).read_text(encoding="utf8"), re.M):
                if k not in roots:
                    roots.append(k)
        imports = build/"mathlib-imports.txt"
        imports.write_text("\n".join(roots)+"\n", encoding="utf8")
        dump = "\n".join("import "+n for n in roots)+"""
open Lean in
run_cmd do
  let h ← IO.FS.Handle.mk "known.txt" .write
  (← getEnv).constants.forM fun n _ => h.putStrLn (n.toString false)
"""
        compile_lean("BaseNames", dump, False)
        known = build / "known.txt"
        exe = build / ("Recheck.exe" if os.name == "nt" else "Recheck")
        code = build / "Recheck.c"
        shutil.copyfile(TOOLS / "Recheck.lean", build / "Recheck.lean")
        run("compile_reader", lean, "-j2", "-DwarningAsError=true", "-c", code, "Recheck.lean", expect=code)
        leanc = shutil.which("leanc", path=env["PATH"])
        if not leanc:
            raise SystemExit("leanc missing")
        run("link_reader", leanc, "-O2", "-leanshared", "-o", exe, code, expect=exe)
        last = []
        for short, target, digest, family in EXPORTS:
            src = args.exports.resolve() / (short+".solution.ndjson.zst")
            idx, parts = build / ("index"+family), build / ("parts"+family)
            run("index_"+family, sys.executable, "-X", "utf8", TOOLS/"index_export.py",
                src, digest, idx, expect=idx/"indexed")
            run("slice_"+family, sys.executable, "-X", "utf8", TOOLS/"pack.py", idx, known,
                target, 2650000, parts, expect=parts/"count")
            order = (parts/"order.txt").read_text(encoding="utf8").splitlines()
            if not order or order[-1].split(" ", 1)[-1] != target:
                raise SystemExit("Failed to select the pinned theorem")
            count = int((parts/"count").read_text())
            prefix = "Checked" + family
            name = prefix + f"{count:03d}"
            checks = run("replay_"+family, sys.executable, "-X", "utf8", TOOLS/"rebuild.py",
                "--exe", exe, "--base", imports, "--parts", parts, "--prefix", prefix,
                "--dest", build, "--setup", setup("Recheck"), expect=build/(name+".olean"))
            if sum(map(int, re.findall(r"(\d+) declarations checked,", checks))) != len(order):
                raise SystemExit("Kernel declaration count mismatch")
            last.append(name)
            imports = build / ("after"+family+".txt")
            imports.write_text(name+"\n", encoding="utf8")
            with known.open("a", encoding="utf8") as handle:
                for line in order:
                    handle.write(line.split(" ", 1)[1]+"\n")
        inputs = "".join("import "+n+"\n" for n in last)
        print("Replayed import list:\n"+inputs, flush=True)
        compile_lean("ProofInputs", inputs)
    else:
        print("Mode: prebuilt upstream OpenAI solution library on LEAN_PATH", flush=True)
        compile_lean("ProofInputs")
    for name in SOURCES+["Results"]:
        compile_lean(name)
    text = compile_lean("Audit", emit=False)
    ax = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    expected = re.findall(r"^#print axioms (\S+)", (ROOT/"Audit.lean").read_text(encoding="utf8"), re.M)
    if not expected or sorted(n for n,_ in ax) != sorted(expected):
        raise SystemExit("Missing axiom reports")
    for n, s in ax:
        if {x.strip() for x in s.split(",")} != {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit("Unexpected axioms for "+n)
    print("PASS", len(expected), "declarations passed the three-axiom audit.", flush=True)

if __name__ == "__main__":
    main()
