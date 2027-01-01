"""Check the article guides. Use --write after reviewing changes to the anchors."""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
links = json.loads((ROOT / "tools/anchors.json").read_text())
theorems = json.loads((ROOT / "lean/theorems.json").read_text())
seen = set()
for art in ("I", "II"):
    folder = ROOT / "papers" / art
    rows = [t for t in theorems if t['article'] == art and t['file'].endswith('/Main.lean')]
    guide = [
        f"# Article {art} · {links[art]['title']}", "",
        f"[Read the paper](../{links[art]['pdf']}) · [TeX source](main.tex) · [Verification status](../../VERIFICATION.md) · [Full Lean index](../../lean/INDEX.md)", "",
        links[art]['summary'], "",
        "## From the paper to Lean", "",
        f"These {len(rows)} entries follow the principal statements in `Main.lean`. The paper link opens the relevant TeX passage. The next two links lead to the formal statement and its proof in the development. Several entries can describe one printed result.", "",
        links[art]['note'], "",
        "| Paper | Lean statement | Proof | Input |", "|---|---|---|---|"]
    for row in rows:
        full = row['name']
        if full in seen:
            raise ValueError(full)
        seen.add(full)
        name = full.split('.')[-1]
        entry = links['entries'][full]
        tex = folder / entry['file']
        line = entry['line']
        if tex.read_text().splitlines()[line-1].strip() != entry['anchor']:
            raise ValueError(f"Check the manuscript anchor for {full}")
        main = ROOT / 'lean' / row['file']
        source = row['source'].split('.')
        proof = ROOT / 'lean/development/extensions' / Path(*source[:-1]).with_suffix('.lean')
        def locate(path, symbol):
            text = path.read_text()
            match, = re.finditer(r"^theorem " + re.escape(symbol) + r"(?=[\s.:])",text,re.M)
            return text.count('\n',0,match.start())+1
        m = locate(main,name)
        p = locate(proof,source[-1])
        block = main.read_text().splitlines()
        start = max(i for i,s in enumerate(block[:m-1]) if s.startswith('/--'))
        end = next((i for i in range(m,len(block)) if block[i].startswith(('/--','theorem ','end '))),len(block))
        if row['source'] not in '\n'.join(block[m-1:end]):
            raise ValueError(f"Check the proof target for {full}")
        uses = [s[5:].replace(' -/','').strip().rstrip('.') for s in block[start:m-1] if s.startswith('Uses:')]
        title = row['title'] or 'Theorem A.1, logarithmic bound'
        if len(uses)>1:
            raise ValueError(full)
        u = uses[0].replace('; ', ', ') if uses else '—'
        guide.append(f"| [{title}]({tex.name}#L{line}) | [`{name}`](../../{main.relative_to(ROOT)}#L{m}) | [proof](../../{proof.relative_to(ROOT)}#L{p}) | {u} |")
    guide += ["", "## Reproduce", "", "From the repository root, build this paper with pdfLaTeX and check its Lean entry point independently.", "", "```sh", "(cd papers/"+art+" && for pass in 1 2 3; do pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex || exit 1; done)", "cd lean", "lake exe cache get", "LEAN_NUM_THREADS=2 lake build MahlerEquations.Article"+art, "```", "", "See the [build guide](../../lean/BUILD.md) for prerequisites and the combined audit. The [source map check](../../tools/reading_map.py) detects moved anchors and declarations. It cannot certify mathematical equivalence.", ""]
    dest = folder / 'README.md'
    result = '\n'.join(guide)
    if sys.argv[1:] == ['--write']:
        dest.write_text(result)
    elif dest.read_text() != result:
        raise ValueError(f"Stale guide: {dest}")
    print(f"Article {art}: {len(rows)} links from paper to statement and proof")
if seen != set(links['entries']):
    raise ValueError("The declaration list and anchors differ")
