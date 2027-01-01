# How to build and check

## Requirements

* Use a Unix-like system with Git, Bash and `shasum`. Run the commands below from `lean/`.
* Earlier joint builds reached about 17 GB of memory with two workers. Allow additional memory for the system. The estimated disk space is 40 GB for both articles or 10 GB for Article II alone, including Mathlib. These are planning estimates for this snapshot.
* [elan](https://github.com/leanprover/elan). It installs the version of Lean named in `lean-toolchain`
  (4.34.1).
* Python 3.11 or later for the scripts (standard library only).

## Build

Check the pinned revisions before fetching packages. After the cache step, choose one of the three targets.

```sh
lake exe cache get                         # compiled Mathlib for the pinned revision
LEAN_NUM_THREADS=2 lake build              # both articles
LEAN_NUM_THREADS=2 lake build MahlerEquations.ArticleII    # Article II only
LEAN_NUM_THREADS=2 lake build MahlerEquations.ArticleI     # Article I only
```

Use `LEAN_NUM_THREADS` to limit worker threads. This does not impose a memory limit. Some
modules need 6 to 8 GB.

The build of Article II does not compile any module of Article I, and conversely. If `cache get` finds no files for
the revision, Lake compiles Mathlib, which takes several hours.

## Checks beyond the build

Run `bash scripts/verify.sh` from this folder. It checks hashes, scans the sources and import boundaries, builds the project and runs the two Lean audits. Each audit rejects unexpected axioms and reports transitive use of the bundled libraries. Both summaries must be present. The public audit uses its own [list of names](verification/PublicAudit.lean). The second audit checks the [declarations selected for the historical comparison](verification/CoverageAudit.lean).

This distribution includes no reference transcripts. The script reports live results and checks the audit summaries. It only compares output line by line if reference transcripts are present. Review of the correspondence with the printed claims is a separate task.
