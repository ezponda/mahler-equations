# How to build and check

## Requirements

* macOS or Linux, 16 GB of free memory, about 45 GB of disk, Mathlib included.
* [elan](https://github.com/leanprover/elan). It installs the version of Lean named in `lean-toolchain` (4.34.1).
* Python 3.11 or later for the scripts (standard library only).

## Build

```sh
lake exe cache get                                                # compiled Mathlib for the pinned revision
LEAN_NUM_THREADS=2 lake build                                     # both articles
LEAN_NUM_THREADS=2 lake build MahlerEquations.ArticleI            # Article I only
LEAN_NUM_THREADS=2 lake build MahlerEquations.ArticleII           # Article II only
LEAN_NUM_THREADS=2 lake build MahlerEquations.ArticleI.Supplement # the proofs of the two published inputs of Article I
```

| Target | Modules of this project | Time | Peak memory |
|---|---|---|---|
| `lake build` | 2509 | 1 h 13 min | 13.5 GB |
| `lake build MahlerEquations.ArticleI.Supplement`, after it | 2876 more | 1 h 29 min | 13.1 GB |

Measured on an Apple laptop with 36 GB of memory, with `LEAN_NUM_THREADS=2`, Mathlib already compiled and no compiled file of this project at the start.
`LEAN_NUM_THREADS` bounds the number of modules compiled at a time. One process can need 6 GB or more. If `cache get` finds no files for
the revision, Lake compiles Mathlib, which takes several hours.

The build prints no errors. It prints linter warnings (1,032, and 853 more in the libraries that only the supplement uses). None is in the files of `MahlerEquations/` or `development/extensions/`, and none is about `sorry`.

Lake writes a list of paths before each call of Lean, `.lake/build/ir/**/*.setup.json`, several MB each. They are neither sources nor results, and they take most
of the disk. They can be deleted:

```sh
find .lake/build/ir -name '*.setup.json' -delete
```

## Checks

```sh
bash scripts/verify.sh                # every check, 2 min after the build
bash scripts/verify.sh --supplement   # the same and the supplement
```

The steps, in this order. The script stops at the first failure.

1. The files are those of `MANIFEST.sha256`.
2. `scripts/check_sources.py`, on the source text: no `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, no axiom; no library is required except Mathlib; every file belongs to
   the Lake project; neither article imports the other, Article I imports nothing of `third_party/`, Article II only the OpenAI library, and only `Supplement.lean` the other two.
3. `lake build`.
4. `verification/ArticleI.lean` and `verification/ArticleII.lean`, on the compiled project: for every public theorem and every declaration cited in `coverage/`, the axioms, the published inputs and the
   libraries by other authors that it reaches. They fail if an axiom other than `propext`, `Classical.choice`, `Quot.sound` is reached, if a theorem uses an input that its statement does not
   show, or if a library is loaded that the article does not use. The lines are compared with the `.txt` files next to them.
5. `scripts/check_coverage.py`: the tables of `coverage/`, `COVERAGE.md` and `INDEX.md` agree with those lists, and each link of `INDEX.md` leads to the declaration that it names.
6. With `--supplement`: the build of `Supplement.lean` and the audit `verification/Supplement.lean`, which shows that its theorems have no input left as an argument and which libraries they use.

To see the axioms of one theorem, add `#print axioms <name>` in a file that imports it.
