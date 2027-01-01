#!/bin/bash
# verify.sh: every check of this project, from its root folder. Stops at the first failure.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
step() { printf '\n== %s\n' "$*"; }
step "files"
shasum -a 256 -c --quiet MANIFEST.sha256; echo "$(wc -l < MANIFEST.sha256 | tr -d ' ') files as listed"
step "sources: forbidden words and import isolation"
python3 -B scripts/check_sources.py
step "build"
lake build
# audit FILE PREFIX EXPECTED: run an audit file and compare its lines with the expected ones
audit() {
  local out; out="$(mktemp "${TMPDIR:-/tmp}/audit.XXXXXX")"
  lake env lean "verification/$1" > "$out"
  grep -q "^$2 audit:" "$out" || { echo "missing audit summary" >&2; exit 1; }
  if test -f "verification/$3"; then
    grep "^$2" "$out" | diff "verification/$3" -
  else
    printf '%s\n' "No reference transcript $3 yet. Reporting live audit only." >&2
  fi
  grep "^$2 " "$out"
}
step "axioms and third-party proofs of each public theorem"
audit PublicAudit.lean PUBLIC expected.txt
step "the same for every declaration cited in the coverage tables"
audit CoverageAudit.lean COVERED expected-coverage.txt
printf '\nlive checks passed\n'
