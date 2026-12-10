"""Check that every Lean declaration named in `docs/VERIFICATION.md` still exists.

The claim-to-proof map is written by hand, so names can drift when a module is renamed. This
script parses the formal-claims table and looks each declaration up in the module the table
points at. It does not type-check (that needs `lake build`); it catches exactly the failure mode
that a rename produces -- a name that is no longer declared anywhere.

    python3 experiments/check_claim_map.py
"""

import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
MAP = os.path.join(ROOT, "docs", "VERIFICATION.md")
QML = os.path.join(ROOT, "RequestProject", "QML")
MANUSCRIPT = os.path.join(ROOT, "manuscript", "main.tex")

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive)\s+([A-Za-z0-9_'.]+)")


def declarations(path):
    names = set()
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            m = DECL.match(line)
            if m:
                names.add(m.group(2).split(".")[-1])
    return names


def main():
    text = open(MAP, encoding="utf-8").read()
    rows = [l for l in text.splitlines() if l.startswith("|") and "`" in l]
    problems = 0
    checked = 0
    cache = {}
    for row in rows:
        cells = [c.strip() for c in row.strip().strip("|").split("|")]
        if len(cells) < 3:
            continue
        claims = cells[1]
        modules = cells[2]
        names = re.findall(r"`([A-Za-z0-9_.]+)`", claims)
        if not names:
            continue
        mods = re.findall(r"`([A-Za-z0-9_]+\.lean)`", modules)
        if not mods:
            print(f"  ? no module listed for {names[0]}")
            problems += 1
            continue
        available = set()
        for m in mods:
            path = os.path.join(QML, m)
            if path not in cache:
                cache[path] = declarations(path) if os.path.exists(path) else None
            if cache[path] is None:
                print(f"  MISSING MODULE {m}")
                problems += 1
            else:
                available |= cache[path]
        for full in names:
            checked += 1
            base = full.split(".")[-1]
            if base not in available:
                print(f"  MISSING DECL {full} in {', '.join(mods)}")
                problems += 1

    # every Lean name quoted in the manuscript (appendix table and text) must exist too
    if os.path.exists(MANUSCRIPT):
        global_names = set()
        for fn in os.listdir(QML):
            if fn.endswith(".lean"):
                global_names |= declarations(os.path.join(QML, fn))
        tex = open(MANUSCRIPT, encoding="utf-8").read()
        for name in sorted(set(re.findall(r"\\lean\{([^}]*)\}", tex))):
            name = name.replace("\\_", "_")
            checked += 1
            if name.split(".")[-1] not in global_names:
                print(f"  MISSING DECL {name} (quoted in manuscript)")
                problems += 1

    print(f"checked {checked} declarations, {problems} problem(s)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
