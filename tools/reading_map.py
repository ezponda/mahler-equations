"""Check the article guides. Use --write after reviewing changes to the anchors."""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
links = json.loads((ROOT / "tools/anchors.json").read_text())
theorems = json.loads((ROOT / "lean/theorems.json").read_text())


def locate(path, symbol):
    """line of the declaration `symbol` in a Lean file"""
    text = path.read_text()
    match, = re.finditer(r"^(?:theorem|def|structure|alias) (?:[\w.]+\.)?" + re.escape(symbol) + r"(?=[\s.:({\[])", text, re.M)
    return text.count('\n', 0, match.start()) + 1


seen = set()
for art in ("I", "II"):
    folder = ROOT / "papers" / art
    rows = [t for t in theorems if t['article'] == art and t['file'].endswith('/Main.lean')]
    rows.sort(key=lambda t: locate(ROOT / 'lean' / t['file'], t['name'].split('.')[-1]))
    head = links[art]
    guide = [
        f"# Article {art} · {head['title']}", "",
        f"[Read the paper](../{head['pdf']}) · [TeX source](main.tex) · [Verification status](../../VERIFICATION.md) · [Full Lean index](../../lean/INDEX.md)", "",
        re.sub(r"\]\(lean:([\w.]+)\)", lambda m: "](../../lean/{}#L{})".format(
            *next((t['file'], locate(ROOT / 'lean' / t['file'], t['name'].split('.')[-1])) for t in theorems if t['name'] == m[1])), head['summary']), "",
        "## From the paper to Lean", "",
        f"These {len(rows)} entries are the statements of `Main.lean`, in the order of that file. The paper link opens the relevant TeX passage. The next two links lead to the formal statement and its proof in the development. Several entries can describe one printed result. The [full index](../../lean/INDEX.md) has every numbered statement.", "",
        head['note'], "",
        "| Paper | Lean statement | Proof | Input |", "|---|---|---|---|"]
    for row in rows:
        full = row['name']
        if full in seen:
            raise ValueError(full)
        seen.add(full)
        name = full.split('.')[-1]
        entry = links['entries'][full]
        tex = folder / entry['file']
        if tex.read_text().splitlines()[entry['line'] - 1].strip() != entry['anchor']:
            raise ValueError(f"Check the manuscript anchor for {full}")
        main, proof = ROOT / 'lean' / row['file'], ROOT / 'lean' / row['proof']
        m, p = locate(main, name), locate(proof, row['source'].split('.')[-1])
        block = main.read_text().splitlines()
        end = next((i for i in range(m, len(block)) if block[i].startswith(('/--', 'theorem ', 'end '))), len(block))
        if row['source'].split('.')[-1] not in '\n'.join(block[m - 1:end]):
            raise ValueError(f"Check the proof target for {full}")
        title = row['title'] or 'Theorem A.1, logarithmic bound'
        guide.append(f"| [{title}]({tex.name}#L{entry['line']}) | [`{name}`](../../{main.relative_to(ROOT)}#L{m}) | [proof](../../{proof.relative_to(ROOT)}#L{p}) | {row['uses']} |")
    guide += ["", "## Reproduce", "", "From the repository root, build this paper with pdfLaTeX and check its Lean entry point independently.", "", "```sh",
              "(cd papers/" + art + " && for pass in 1 2 3; do pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex || exit 1; done)",
              "cd lean", "lake exe cache get", "LEAN_NUM_THREADS=2 lake build MahlerEquations.Article" + art, "```", "",
              "See the [build guide](../../lean/BUILD.md) for prerequisites and the audits. The [source map check](../../tools/reading_map.py) detects moved anchors and declarations. It cannot certify mathematical equivalence."]
    dest = folder / 'README.md'
    result = '\n'.join(guide) + '\n'
    if sys.argv[1:] == ['--write']:
        dest.write_text(result)
    elif dest.read_text() != result:
        raise ValueError(f"Stale guide: {dest}")
    print(f"Article {art}: {len(rows)} links from paper to statement and proof")
if seen != set(links['entries']):
    raise ValueError("The declaration list and anchors differ")
