#!/usr/bin/env python3
"""Textual check that every declaration in the definitions module and the statement in
Challenge.lean are verbatim copies of formal-conjectures at the pinned commit.

Usage: python3 scripts/check_defs_text.py <formal-conjectures checkout>

This is a cheap complement to scripts/check_upstream.py (which compiles the proof against the
checkout). It reads upstream-check.json: "defs_module" names the definitions module,
"defs_upstream_files" the upstream files its declarations were copied from, and "statement" the
name of the theorem and the upstream file it is stated in. The definitions module and
Challenge.lean are split, after their "## Definitions" comment, into top-level declaration blocks
(docstring + declaration); each declaration must occur, character for character, in one of the
upstream files. The statement in
Challenge.lean (from `theorem <name>` up to and including the line with `:=`) must occur, character
for character, in its upstream file.
"""
import json, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|protected\s+|scoped\[[^\]]*\]\s+)*"
                  r"(def|theorem|lemma|instance|notation|abbrev)\b")


def blocks(text):
    """Top-level blocks after the header: docstring + declaration, or a one-liner."""
    out, cur = [], []
    for ln in text.split("\n"):
        if ln and not ln[0].isspace() and cur and not cur[-1].startswith("/--") \
                and not (cur and "".join(cur).lstrip().startswith("/--") and "-/" not in "".join(cur)):
            out.append("\n".join(cur).strip("\n"))
            cur = []
        cur.append(ln)
    if cur:
        out.append("\n".join(cur).strip("\n"))
    return [b for b in out if b.strip()]


def statement(text, name):
    lines = text.split("\n")
    start = next(i for i, l in enumerate(lines) if l.startswith(f"theorem {name}"))
    end = next(i for i in range(start, len(lines)) if ":=" in lines[i])
    return "\n".join(lines[start:end + 1])


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    fc = Path(sys.argv[1]).resolve()
    cfg = json.loads((ROOT / "upstream-check.json").read_text(encoding="utf-8"))
    commit = subprocess.run(["git", "-C", str(fc), "rev-parse", "HEAD"], capture_output=True,
                            text=True).stdout.strip()
    if commit != cfg["commit"]:
        print(f"FAIL: formal-conjectures checkout is at {commit or '?'}, expected {cfg['commit']}")
        return 1
    upstream = "\n".join((fc / f).read_text(encoding="utf-8") for f in cfg["defs_upstream_files"])
    name, ufile = cfg["statement"]["name"], cfg["statement"]["file"]
    failed, checked = 0, 0
    for rel in [cfg["defs_module"].replace(".", "/") + ".lean", "Challenge.lean"]:
        text = (ROOT / rel).read_text(encoding="utf-8")
        body = text.split("/-! ## Definitions", 1)[1].split("-/", 1)[1]
        for b in blocks(body):
            first = next((l for l in b.split("\n") if l.strip() and not l.startswith(("/--", "--"))
                          and not l.startswith(" ")), "")
            if not DECL.match(first) or first.startswith(f"theorem {name}"):
                continue  # namespace/open/variable/end lines, comments; the statement is below
            decl_text = b[b.index(first):]
            checked += 1
            ok = decl_text in upstream
            print(f"{'OK  ' if ok else 'FAIL'} {rel}: {first.strip()[:60]}")
            failed += 0 if ok else 1
    stmt = statement((ROOT / "Challenge.lean").read_text(encoding="utf-8"), name)
    ok = stmt in (fc / ufile).read_text(encoding="utf-8")
    print(f"{'OK  ' if ok else 'FAIL'} {stmt.split(chr(10))[0][:70]}")
    failed += 0 if ok else 1
    print(f"formal-conjectures {commit}: {checked + 1} declarations compared, {failed} differ")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
