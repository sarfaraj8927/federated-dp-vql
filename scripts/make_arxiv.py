"""Assemble the arXiv submission bundle from the manuscript sources.

    python scripts/make_arxiv.py            # writes manuscript/arxiv_submission.zip
    python scripts/make_arxiv.py --check    # also compiles the extracted bundle

The bundle contains exactly what arXiv needs to rebuild the paper: main.tex,
refs.bib, the generated main.bbl, the quantumarticle class and the figures that
main.tex includes.  Run a tectonic compile of main.tex first so that main.bbl is
current: the .bbl is committed into the bundle because arXiv's bibtex run is not
guaranteed to use the same bibliography tooling.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
MS = os.path.join(ROOT, "manuscript")
FIGS = os.path.join(ROOT, "experiments", "figures")
OUT = os.path.join(MS, "arxiv_submission.zip")


def included_figures():
    """Names of the figures main.tex includes, in order, without duplicates."""
    text = open(os.path.join(MS, "main.tex"), encoding="utf-8").read()
    names = []
    for name in re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", text):
        if name not in names:
            names.append(name)
    return names


def build():
    files = []
    for name in ("main.tex", "refs.bib", "main.bbl", "quantumarticle.cls"):
        path = os.path.join(MS, name)
        if not os.path.exists(path):
            sys.exit("missing %s -- run a tectonic compile of main.tex first" % path)
        files.append((path, name))
    for fig in included_figures():
        path = os.path.join(FIGS, fig + ".pdf")
        if not os.path.exists(path):
            sys.exit("missing figure %s -- run experiments/make_figures.py" % path)
        files.append((path, fig + ".pdf"))
    with zipfile.ZipFile(OUT, "w", zipfile.ZIP_DEFLATED) as z:
        for path, arc in files:
            z.write(path, arc)
    print("written: %s (%d files, %.0f kB)"
          % (OUT, len(files), os.path.getsize(OUT) / 1024))
    return [arc for _, arc in files]


def check(tectonic):
    if not (tectonic or shutil.which("tectonic")):
        sys.exit("--check needs tectonic (pass --tectonic PATH)")
    exe = tectonic or shutil.which("tectonic")
    with tempfile.TemporaryDirectory() as tmp:
        with zipfile.ZipFile(OUT) as z:
            z.extractall(tmp)
        # the graphicspath points outside the bundle; a flat copy must still work
        proc = subprocess.run([exe, "-X", "compile", "main.tex"], cwd=tmp,
                              capture_output=True, text=True)
        errors = [l for l in (proc.stdout + proc.stderr).splitlines()
                  if re.search(r"^error|^! ", l)]
        pdf = os.path.join(tmp, "main.pdf")
        if errors or not os.path.exists(pdf):
            print(proc.stdout[-3000:])
            sys.exit("bundle does not compile")
        print("bundle compiles on its own: main.pdf (%.0f kB)"
              % (os.path.getsize(pdf) / 1024))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="compile the extracted bundle")
    ap.add_argument("--tectonic", default=None, help="path to the tectonic executable")
    args = ap.parse_args()
    build()
    if args.check:
        check(args.tectonic)


if __name__ == "__main__":
    main()
