#!/usr/bin/env bash
# Check every proof, then audit the acceptance list in Audit.lean. Needs only Lean.
# Set LEAN_BIN to use a particular lean executable.
set -euo pipefail
cd "$(dirname "$0")"
lean=${LEAN_BIN:-lean}
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir -p "$build/Lakatos/"{Methods,Examples}
export LEAN_PATH="$build"

# An unfinished proof (`sorry`) is only a warning by default.
for module in Certificate Methods/Histories Methods/Interaction \
    Methods/PairedComparison Examples/FivePairs Examples/Interactive Examples/PairedComparison; do
  "$lean" -DwarningAsError=true -o "$build/Lakatos/$module.olean" "Lakatos/$module.lean"
done
echo "--- Acceptance audit"
"$lean" -DwarningAsError=true Audit.lean
echo "All checks passed."
