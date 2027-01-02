#!/bin/bash
# verify.sh [--supplement] : every check of this project, from its root folder. It stops at the first failure.
# With --supplement also those of MahlerEquations/ArticleI/Supplement.lean, in the exports that have it.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
step() { printf '\n== %s\n' "$*"; }
# audit NAME : run verification/NAME.lean and compare its lines with verification/NAME.txt
audit() {
  local out; out="$(mktemp "${TMPDIR:-/tmp}/audit.XXXXXX")"
  lake env lean "verification/$1.lean" > "$out" || { grep -vE '^(PUBLIC|COVERED|TOTAL) ' "$out" >&2; echo "the audit $1 failed" >&2; exit 1; }
  grep -E '^(PUBLIC|COVERED|TOTAL) ' "$out" | diff "verification/$1.txt" - || { echo "the audit differs from verification/$1.txt" >&2; exit 1; }
  tail -1 "verification/$1.txt"
}
step "files"
shasum -a 256 -c --quiet MANIFEST.sha256; echo "$(wc -l < MANIFEST.sha256 | tr -d ' ') files as listed"
step "sources: forbidden words and imports"
python3 -B scripts/check_sources.py
step "build"
lake build
for a in ArticleI ArticleII; do
  if [ -e "verification/$a.lean" ]; then step "axioms, published inputs and libraries: $a"; audit "$a"; fi
done
step "tables and documents"
python3 -B scripts/check_coverage.py
if [ "${1:-}" = --supplement ]; then
  step "build of the supplement"
  lake build MahlerEquations.ArticleI.Supplement
  step "axioms and libraries: supplement"; audit Supplement
  step "the consequence of the imported subspace theorem that TRUST.md states"
  lake env lean verification/WeakAbc.lean; echo "checked"
fi
printf '\nall checks passed\n'
