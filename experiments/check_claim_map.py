"""Check that every Lean declaration named in `docs/VERIFICATION.md` still exists.

The claim-to-proof map is written by hand, so names can drift when a module is renamed. This
script parses the formal-claims table and looks each declaration up in the module the table
points at. Matching is namespace-aware: a claimed name must be a dot-boundary suffix of the
fully qualified declaration name in that module (e.g. `DP.isDP_shotMechanism` must match
`QML.DP.isDP_shotMechanism` declared inside `namespace QML` / `namespace DP`). A bare name
that matches several namespaces in the same module is reported as ambiguous. It does not
type-check (that needs `lake build`); it catches exactly the failure modes a rename produces
-- a name that is no longer declared, declared in the wrong namespace, or no longer unique.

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

NS_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.']+)")
SEC_RE = re.compile(r"^section(?:\s+([A-Za-z0-9_.']+))?\s*$")
END_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.']+))?\s*$")


def declarations(path):
    """Return {fully_qualified_name: kind} for one module, tracking namespaces.

    `section` blocks push a marker that contributes nothing to the name; a named
    `end` pops up to and including the matching marker, a bare `end` pops the top.
    """
    names = {}
    stack = []  # list of (kind, name); kind in {"ns", "sec"}
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            s = line.strip()
            m = NS_RE.match(s)
            if m:
                for part in m.group(1).split("."):
                    if part:
                        stack.append(("ns", part))
                continue
            m = SEC_RE.match(s)
            if m:
                stack.append(("sec", m.group(1) or ""))
                continue
            m = END_RE.match(s)
            if m:
                target = m.group(1)
                if target is None:
                    if stack:
                        stack.pop()
                else:
                    # pop until the marker with this (last) component is removed
                    last = target.split(".")[-1]
                    for i in range(len(stack) - 1, -1, -1):
                        if stack[i][1] == last:
                            del stack[i:]
                            break
                continue
            m = DECL.match(line)
            if m:
                kind, raw = m.group(1), m.group(2)
                prefix = ".".join(n for k, n in stack if k == "ns")
                full = (prefix + "." + raw) if prefix else raw
                names[full] = kind
    return names


def suffix_matches(claimed, full_names):
    """Fully qualified names in `full_names` ending with `claimed` on a dot boundary."""
    out = []
    for full in full_names:
        if full == claimed or full.endswith("." + claimed):
            out.append(full)
    return sorted(out)


def resolve(claimed, full_names):
    """Return (status, matches): status in {ok, missing, ambiguous}."""
    matches = suffix_matches(claimed, full_names)
    if not matches:
        return "missing", matches
    if len(matches) == 1:
        return "ok", matches
    # several namespaces share the base name: the map must qualify the name.
    return "ambiguous", matches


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
        available = {}
        for mod in mods:
            path = os.path.join(QML, mod)
            if path not in cache:
                cache[path] = declarations(path) if os.path.exists(path) else None
            if cache[path] is None:
                print(f"  MISSING MODULE {mod}")
                problems += 1
            else:
                available.update(cache[path])
        for full in names:
            checked += 1
            status, matches = resolve(full, available)
            if status == "missing":
                print(f"  MISSING DECL {full} in {', '.join(mods)}")
                problems += 1
            elif status == "ambiguous":
                print(f"  AMBIGUOUS DECL {full} in {', '.join(mods)}: {matches}")
                problems += 1

    # every Lean name quoted in the manuscript (appendix table and text) must exist too,
    # with the same namespace-aware suffix rule, over all modules.
    if os.path.exists(MANUSCRIPT):
        global_names = {}
        for fn in os.listdir(QML):
            if fn.endswith(".lean"):
                global_names.update(declarations(os.path.join(QML, fn)))
        tex = open(MANUSCRIPT, encoding="utf-8").read()
        for name in sorted(set(re.findall(r"\\lean\{([^}]*)\}", tex))):
            name = name.replace("\\_", "_")
            checked += 1
            status, matches = resolve(name, global_names)
            if status != "ok":
                print(f"  {status.upper()} DECL {name} (quoted in manuscript): {matches}")
                problems += 1

    print(f"checked {checked} declarations, {problems} problem(s)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
