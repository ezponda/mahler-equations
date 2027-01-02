#!/usr/bin/env python3
"""check_coverage.py: the tables of coverage/ and the documents against the lists of verification/ (no Lean needed). scripts/verify.sh compares those lists with the compiled project.

For each article:
1. the declarations of the column lean_decls are those that the audit examined, in the modules of the column lean_modules;
2. the column `uses` of a row is the union of what its declarations use. A row with a full status has declarations, and no missing part;
3. the totals in COVERAGE.md are those of the table;
4. INDEX.md names every public theorem and no other, and each of its links leads to the line of the declaration that it names."""
import collections, re, sys
from pathlib import Path
root = Path(__file__).resolve().parents[1]; read = lambda p: (root / p).read_text(encoding='utf-8'); bad = []; split = lambda s: [x for x in re.split(r';\s*', s) if x]; say = []
FULL = {'EXACT', 'STRONGER', 'EQUIVALENT_WITH_PROVED_BRIDGE'}; WHAT = ('(a)', '(b)', 'OpenAI library'); index = read('INDEX.md'); links = re.findall(r'\[`?([^`\]]+)`?\]\(([^)#]+\.lean)#L(\d+)\)', index); lines = {}
audits = [a for a in ('I', 'II') if (root / f'verification/Article{a}.txt').exists()]; facts, public = {}, set()
for a in audits:
    for l in read(f'verification/Article{a}.txt').splitlines():
        if l.startswith('TOTAL'): continue
        f = l.split(' | '); w, n = f[0].split(); facts[a, w, n] = (f[2] if w == 'COVERED' else None, {x for x in WHAT[:2] if x in f[-2]} | ({f[-1] + ' library'} - {'none library'}))
        if w == 'PUBLIC': public.add(n)
covered = {n: v for (a, w, n), v in facts.items() if w == 'COVERED'}
for a in audits:
    L = [l.split('\t') for l in read(f'coverage/{a}.tsv').splitlines()]; rows = [dict(zip(L[0], l)) for l in L[1:]]; bad += [f'{a}, row {l[0]}: {len(l)} cells' for l in L if len(l) != len(L[0])]
    cited = {d for r in rows for d in split(r['lean_decls'])}; here = {n for (b, w, n) in facts if b == a and w == 'COVERED'}
    bad += [f'{d}: cited and not audited' for d in cited - set(covered)] + [f'{d}: audited and not cited' for d in here - cited if a == 'II' or len(audits) < 2]
    for r in rows:
        ds = [d for d in split(r['lean_decls']) if d in covered]; u = set().union(*(covered[d][1] for d in ds)) if ds else set(); want = ' and '.join(x for x in WHAT if x in u) or ('none' if ds else '')
        if r['uses'] != want: bad.append(f"{r['key']}: uses is {r['uses']!r}, and the audit gives {want!r}")
        if r['status'] in FULL and (not ds or r['missing']): bad.append(f"{r['key']}: {r['status']} without a declaration or with a missing part")
        if set(split(r['lean_modules'])) != {covered[d][0] for d in ds}: bad.append(f"{r['key']}: lean_modules is {r['lean_modules']!r}")
    c = collections.Counter(r['status'] for r in rows if r['row_type'] == 'statement'); full = sum(c[s] for s in FULL); total = f'**{full} of {sum(c.values())}** proved, {c["PARTIAL"]} in part, {c["NOT_APPLICABLE"]} not provable'
    if total not in read('COVERAGE.md'): bad.append(f'COVERAGE.md does not say of Article {a}: {total}')
    say.append(f'Article {a}: {len(rows)} rows, {len(cited)} declarations, {full} of {sum(c.values())} statements proved')
named = set()
for n, p, k in links:
    if p not in lines: lines[p] = read(p).split('\n')
    l = lines[p][int(k) - 1] if int(k) <= len(lines[p]) else ''; s = n.split('.')[-1]
    if not re.search(r'(?:^|[\s.])' + re.escape(s) + r'(?=$|[\s({\[:.])', l): bad.append(f'INDEX.md: {p}#L{k} is not {n}: {l[:80]!r}')
    m = re.match(r'MahlerEquations/(Article\w+)/(?:Main|Results|PublishedInputs|OldNames)\.lean$', p)
    if m: named.add(f'MahlerEquations.{m.group(1)}.{s}')
second = {f'MahlerEquations.{m.group(1)}.{n}' for m in re.finditer(r'\]\(MahlerEquations/(Article\w+)/[^)]*\)((?: = `\w+`)+)', index) for n in re.findall(r'`(\w+)`', m.group(2))}
bad += [f'{n}: public and not in INDEX.md' for n in public - named - second] + [f'{n}: in INDEX.md and not public' for n in (named | second) - public]
print('; '.join(say) + f'; {len(public)} public names, {len(links)} links, {len(bad)} problems'); print('\n'.join(bad[:50]), end='\n' if bad else ''); sys.exit(bool(bad))
