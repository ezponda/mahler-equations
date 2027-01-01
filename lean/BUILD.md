# How to build and check

## Requirements

* macOS or Linux; 24 GB of memory or more is comfortable (peak about 17 GB with two processes); about
  40 GB of disk for both articles, 10 GB for Article II alone, Mathlib included.
* [elan](https://github.com/leanprover/elan). It installs the version of Lean named in `lean-toolchain`
  (4.34.1).
* Python 3.11 or later for the scripts (standard library only).

## Build

```sh
lake exe cache get                         # compiled Mathlib for the pinned revision
LEAN_NUM_THREADS=2 lake build              # both articles
LEAN_NUM_THREADS=2 lake build MahlerEquations.ArticleII    # Article II only
LEAN_NUM_THREADS=2 lake build MahlerEquations.ArticleI     # Article I only
```

`LEAN_NUM_THREADS` bounds the number of modules compiled at a time. Raise it if there is memory: some
modules need 6 to 8 GB.

The build of Article II does not compile any module of Article I, and conversely. If `cache get` finds no files for
the revision, Lake compiles Mathlib, which takes several hours.

## Checks beyond the build

Run `bash scripts/verify.sh` from this folder. It checks hashes, scans the sources and import boundaries, builds the project and runs the two Lean audits. Each audit rejects unexpected axioms and reports transitive use of the bundled libraries. Both summaries must be present. The public audit covers the names listed in `theorems.json`. The second audit covers the historical comparison tables.

Reference transcripts for this snapshot are pending. When available, they are compared line by line. Without them the script reports live results only. Review of the correspondence with the printed claims is a separate task.
