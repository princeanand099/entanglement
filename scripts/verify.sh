#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. STATIC HYGIENE CHECK ==="
if grep -rnE '\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|unsafeCast|implemented_by|extern|partial|skipKernelTC|local instance)\b' \
  Entanglement.lean Entanglement/ comparator/ChallengeDefs.lean comparator/Solution.lean \
  | grep -vE '^[^:]+:[0-9]+:[[:space:]]*(--|/[-!]|/-)' \
  | grep -vE 'AuditAxioms\.lean'; then
  echo "HYGIENE_CHECK_FAILED"
  exit 1
else
  echo "HYGIENE_CHECK_PASSED"
fi

echo "=== 2. LAKE BUILD ==="
lake exe cache get || true
lake build Entanglement Solution

echo "=== 3. AXIOM AUDIT ==="
lake env lean Entanglement/AuditAxioms.lean

echo "=== 4. LAKE COMPARATOR ==="
lake comparator --paranoid
