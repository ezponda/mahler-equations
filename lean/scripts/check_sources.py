#!/usr/bin/env python3
"""check_sources.py: textual checks of the sources of this project (no Lean needed).

1. No source outside comments and strings contains sorry, admit, native_decide, unsafe, implemented_by or a declared axiom.
2. The modules reached from MahlerEquations.ArticleII are none of Article I, of the subspace theorem or of Matveev's bound, and
   those reached from MahlerEquations.ArticleI are none of Article II.
3. No source contains an absolute path of a personal computer."""
import re, sys, tomllib
from pathlib import Path
root = Path(__file__).resolve().parents[1]; cfg = tomllib.loads((root / 'lakefile.toml').read_text(encoding='utf-8'))
where = {m: (l['name'], (root / l.get('srcDir', '.') / Path(*m.split('.'))).with_suffix('.lean')) for l in cfg['lean_lib'] for m in l['roots']}
def strip(t):
    out, i, depth = [], 0, 0
    while i < len(t):
        two = t[i:i + 2]
        if two == '/-': depth += 1; i += 2
        elif two == '-/' and depth: depth -= 1; i += 2
        elif depth: out.append('\n' if t[i] == '\n' else ''); i += 1
        elif two == '--':
            j = t.find('\n', i); i = len(t) if j < 0 else j
        elif t[i] == '"':
            j = i + 1
            while j < len(t) and t[j] != '"': j += 2 if t[j] == '\\' else 1
            i = j + 1
        else: out.append(t[i]); i += 1
    return ''.join(out)
bad, imports = [], {}
for m, (lib, p) in where.items():
    t = p.read_text(encoding='utf-8'); s = strip(t)
    imports[m] = re.findall(r'^(?:public |private |meta )*import (?:all )?(\S+)', s, re.M)
    for k, l in enumerate(s.split('\n'), 1):
        if re.search(r'\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^\s*axiom\b', l): bad.append(f'{p.relative_to(root)}:{k}: {l.strip()[:100]}')
    for k, l in enumerate(t.split('\n'), 1):
        if re.search(r'/Users/|/home/[a-z]|[A-Z]:\\\\', l): bad.append(f'{p.relative_to(root)}:{k}: path: {l.strip()[:100]}')
def closure(e):
    seen, todo = set(), [e]
    while todo:
        m = todo.pop()
        if m in where and m not in seen: seen.add(m); todo += imports[m]
    return seen
SIDE = {'I': ('StableI', 'ArticleOne', 'ArticleI', 'ArticleIFrozen', 'P', 'Q', 'Statements', 'Matveev'), 'II': ('StableII', 'Core', 'ArticleII', 'AppendixA', 'MahlerII', 'OAI')}
def side(m):
    top = m.split('.')[0]
    return 'I' if top == 'CandidateI' or m.startswith('MahlerEquations.ArticleI.') else 'II' if top == 'CandidateII' or m.startswith('MahlerEquations.ArticleII.') else next((a for a, ls in SIDE.items() if where[m][0] in ls), None)
for a, other in (('I', 'II'), ('II', 'I')):
    e = f'MahlerEquations.Article{a}'
    if e not in where: continue
    c = closure(e); wrong = sorted(m for m in c if side(m) == other)
    print(f'{e}: {len(c)} modules of this project, {len(wrong)} of Article {other}'); bad += [f'{e} reaches {m}' for m in wrong]
print(f'{len(where)} sources read, {len(bad)} problems'); print('\n'.join(bad[:50])); sys.exit(bool(bad))
