#!/usr/bin/env bash
# Build the library and the tests. Any warning, such as an unfinished proof, is
# an error. LakatosTest/Audit.lean checks the acceptance list and its axioms.
set -euo pipefail
cd "$(dirname "$0")"
# Download the compiled Mathlib files imported here instead of building them.
sed -n 's/^import \(Mathlib[^ ]*\).*/\1/p' Lakatos/*.lean LakatosTest/*.lean |
  sort -u | xargs lake exe cache get
lake build --wfail
lake build --wfail LakatosTest
echo "All checks passed."
