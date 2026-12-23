#!/usr/bin/env python3
"""Check this repository's proof against the statement in formal-conjectures.

Usage: python3 scripts/check_upstream.py <formal-conjectures checkout> [--only N]

The checkout must be at the commit named in upstream-check.json, with the upstream module
listed there already built (`lake exe cache get && lake build <module>`). The proof modules
listed in "modules" are compiled in order inside the checkout, with this repository's copy of
the definitions (`Erdos216G5Lean.Defs`) replaced by an import of the upstream file and the
imports in "drop_imports" (lemmas copied from upstream) removed, into a
temporary olean directory; the last module also gets the lines in "append": one
`example : type_of% @<upstream> := @<ours>` per statement and `#print axioms`. No tracked file
of the checkout is modified; the temporary directory inside it is removed afterwards.
`--only N` compiles only the first N modules (for a quick check).
"""
import json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, cwd, env=None, timeout=7200):
    return subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)


def main():
    args = sys.argv[1:]
    only = None
    if "--only" in args:
        i = args.index("--only")
        only = int(args[i + 1])
        del args[i:i + 2]
    if len(args) != 1:
        print(__doc__)
        return 2
    fc = Path(args[0]).resolve()
    cfg = json.loads((ROOT / "upstream-check.json").read_text(encoding="utf-8"))
    head = run(["git", "-C", str(fc), "rev-parse", "HEAD"], cwd=fc).stdout.strip()
    if head != cfg["commit"]:
        print(f"FAIL: formal-conjectures checkout is at {head or '?'}, expected {cfg['commit']}")
        return 1
    dirty = run(["git", "-C", str(fc), "status", "--porcelain", "--untracked-files=no"],
                cwd=fc).stdout.strip()
    if dirty:
        print("FAIL: tracked files in the formal-conjectures checkout are modified")
        return 1
    print(f"formal-conjectures {head}: clean")
    lib = cfg["lib"]
    defs_line = f"public import {cfg['defs_module']}\n"
    upstream_line = f"public import {cfg['upstream_module']}\n"
    lean_path = run(["lake", "env", "printenv", "LEAN_PATH"], cwd=fc).stdout.strip()
    if not lean_path:
        print("FAIL: `lake env printenv LEAN_PATH` gave nothing in the checkout")
        return 1
    modules = cfg["modules"] if only is None else cfg["modules"][:only]
    last = cfg["modules"][-1]
    # Lean requires a module's source file to lie inside the package root, so the temporary
    # directory is created (untracked) inside the checkout and removed afterwards.
    td = Path(tempfile.mkdtemp(prefix=".upstream-check-", dir=fc))
    try:
        libdir = td / "lib" / lib
        srcdir = td / "src" / lib
        libdir.mkdir(parents=True)
        srcdir.mkdir(parents=True)
        env = dict(os.environ, LEAN_PATH=f"{td / 'lib'}:{lean_path}")
        for m in modules:
            src = (ROOT / lib / f"{m}.lean").read_text(encoding="utf-8")
            if defs_line in src:
                src = src.replace(defs_line, upstream_line)
            for d in cfg.get("drop_imports", []):  # lemmas copied from upstream: use upstream's
                src = src.replace(f"public import {d}\n", "")
            if m == last:
                src = src.rstrip() + "\n\n" + "\n".join(cfg["append"]) + "\n"
            f = srcdir / f"{m}.lean"
            f.write_text(src, encoding="utf-8")
            # same memory-saving settings as the lakefile (Layers342o needs ~33 GB otherwise)
            r = run(["lean", "--threads=1", "-DElab.async=false",
                     "-o", str(libdir / f"{m}.olean"), "-i", str(libdir / f"{m}.ilean"),
                     str(f)], cwd=fc, env=env)
            out = r.stdout + r.stderr
            errors = [l for l in out.splitlines() if ": error" in l or l.startswith("error")]
            sorry = "declaration uses 'sorry'" in out or "declaration uses `sorry`" in out
            ok = r.returncode == 0 and not errors and not sorry
            if m == last:
                axioms = re.findall(r"^'(.+)' depends on axioms: \[([^\]]*)\]", out, re.M)
                axioms += [(d, "") for d in
                           re.findall(r"^'(.+)' does not depend on any axioms", out, re.M)]
                bad_ax = [(d, a) for d, a in axioms
                          if not {x.strip() for x in a.split(",") if x.strip()} <= ALLOWED]
                no_ax = [d for d in cfg["axioms_of"] if d not in {x for x, _ in axioms}]
                ok = ok and not bad_ax and not no_ax
            print(f"{'PASS' if ok else 'FAIL'} {lib}/{m}.lean: rc={r.returncode}")
            if m == last:
                for d, a in axioms:
                    print(f"  #print axioms {d}: [{a}]")
                for e in cfg["append"]:
                    if e.startswith("example"):
                        print(f"  checked: {e}")
            if not ok:
                print("\n".join(errors[:20]) or out[-3000:])
                print("UPSTREAM CHECK FAIL")
                return 1
    finally:
        shutil.rmtree(td, ignore_errors=True)
    if only is not None and only < len(cfg["modules"]):
        print(f"(only the first {only} of {len(cfg['modules'])} modules were compiled)")
        return 0
    print("UPSTREAM CHECK PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
