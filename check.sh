#!/usr/bin/env bash
# Build the library and the tests. Any warning, such as an unfinished proof, is
# an error. LakatosTest/Audit.lean checks the acceptance list and its axioms.
# Then run both examples on the local host.
set -euo pipefail
cd "$(dirname "$0")"
# Download the compiled Mathlib files imported here instead of building them.
find Lakatos LakatosTest -name '*.lean' -exec sed -n 's/^import \(Mathlib[^ ]*\).*/\1/p' {} + |
  sort -u | xargs lake exe cache get
# `import Lakatos` leaves out the optional modules, so name every module here.
find Lakatos -name '*.lean' | sed 's|/|.|g; s|\.lean$||' | sort |
  xargs lake build --wfail Lakatos
lake build --wfail LakatosTest
lake env lean -DwarningAsError=true --run Demo.lean check
echo "All checks passed."
