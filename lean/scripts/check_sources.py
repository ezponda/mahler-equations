#!/usr/bin/env python3
"""check_sources.py: textual checks of the sources of this project (no Lean needed).

1. No source outside comments and strings contains sorry, admit, native_decide, unsafe, implemented_by or a declared axiom.
2. The Lake file requires only Mathlib. Every Lean file belongs to one of its libraries (the audits of verification/ excepted), every import is a module of this project or of
   Mathlib and the packages that it requires, and every module is reached from a public entry.
3. Article I imports nothing of third_party/ or of Article II. Article II imports nothing of Article I, and of third_party/ only the OpenAI library. Only
   MahlerEquations/ArticleI/Supplement.lean imports the other two libraries.
4. No file contains an absolute path of a personal computer."""
import re, sys, tomllib
from pathlib import Path
LIBRARY = {'Mathlib', 'Lean', 'Init', 'Std', 'Batteries', 'Aesop', 'Qq', 'Plausible', 'ProofWidgets', 'ImportGraph', 'LeanSearchClient'}
root = Path(__file__).resolve().parents[1]; cfg = tomllib.loads((root / 'lakefile.toml').read_text(encoding='utf-8')); where = {}
for l in cfg['lean_lib']:                     # as Lake does: the modules of a library are those whose name begins with one of its roots
    d = root / l.get('srcDir', '.')
    for r in l['roots']:
        f = d / Path(*r.split('.'))
        for p in ([f.with_suffix('.lean')] if f.with_suffix('.lean').exists() else []) + list(f.rglob('*.lean')): where['.'.join(p.relative_to(d).with_suffix('').parts)] = p
def strip(t):
    """the text without comments and strings; the lines stay"""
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
bad = [f'the Lake file requires {r["name"]}' for r in cfg['require'] if r['name'] != 'mathlib']
of = {p.resolve(): m for m, p in where.items()}; files = [p for p in root.rglob('*.lean') if '.lake' not in p.relative_to(root).parts]; imports = {}
for p in files:
    t = p.read_text(encoding='utf-8'); s = strip(t); f = p.relative_to(root); m = of.get(p.resolve())
    if m is None and f.parts[0] != 'verification': bad.append(f'{f}: in no library of the Lake file')
    ms = re.findall(r'^(?:public |private |meta )*import (?:all )?(\S+)', s, re.M); imports[m or str(f)] = ms
    bad += [f'{f}: imports the unknown module {x}' for x in ms if x not in where and x.split('.')[0] not in LIBRARY]
    for k, l in enumerate(s.split('\n'), 1):
        if re.search(r'\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^\s*axiom\b', l): bad.append(f'{f}:{k}: {l.strip()[:100]}')
def closure(*entries):
    seen, todo = set(), [e for e in entries if e in where]
    while todo:
        m = todo.pop()
        if m not in seen: seen.add(m); todo += [x for x in imports[m] if x in where]
    return seen
third = lambda m, *names: where[m].relative_to(root).parts[0] == 'third_party' and where[m].relative_to(root).parts[1] in names
one, two = closure('MahlerEquations.ArticleI'), closure('MahlerEquations.ArticleII'); sup = closure('MahlerEquations.ArticleI.Supplement'); both = {m for m in one & two if m.split('.')[0] != 'Common'}
SUP = 'MahlerEquations.ArticleI.Supplement'
bad += [f'{m} imports {x}, of a library that only the supplement uses' for m, ms in imports.items() if m in where and m != SUP and not third(m, 'subspace', 'matveev') for x in ms if x in where and third(x, 'subspace', 'matveev')]
bad += [f'Article I reaches {m}, of a library by other authors' for m in one if third(m, 'subspace', 'matveev', 'openai')]
bad += [f'Article II reaches {m}, of a library that only the supplement of Article I uses' for m in two if third(m, 'subspace', 'matveev')]
bad += [f'both articles reach {m}' for m in both]
bad += [f'{m} imports the supplement' for m, ms in imports.items() if SUP in ms and not m.startswith('verification')]
kept = {'MixedRows', 'MixedPoles', 'Lambert'}                         # files of Article II that no public theorem uses
bad += [f'{m} is reached from no public entry' for m in set(where) - one - two - sup - closure('MahlerEquations') - kept]
for p in root.rglob('*'):
    if p.is_file() and '.lake' not in p.relative_to(root).parts and p.suffix in ('.lean', '.md', '.py', '.sh', '.toml', '.tsv', '.txt', '.json') and p.name != 'check_sources.py':
        for k, l in enumerate(p.read_text(encoding='utf-8').split('\n'), 1):
            if re.search(r'/Users/|/home/[a-z]|/private/tmp|[A-Z]:\\\\', l): bad.append(f'{p.relative_to(root)}:{k}: path: {l.strip()[:100]}')
say = [f'{len(files)} Lean files read', f'Article I: {len(one)} modules'] + ([f'Article II: {len(two)}'] if two else []) + ([f'supplement: {len(sup - one)} more'] if sup else [])
print(', '.join(say) + f', {len(bad)} problems'); print('\n'.join(bad[:50]), end='\n' if bad else ''); sys.exit(bool(bad))
