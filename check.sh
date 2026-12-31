#!/usr/bin/env bash
# Check every proof, then audit the acceptance list in
# LakatosTest/Audit.lean. Needs only Lean.
# Set LEAN_BIN to use a particular lean executable.
set -euo pipefail
cd "$(dirname "$0")"
lean=${LEAN_BIN:-lean}
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir -p "$build/Lakatos/Interaction" "$build/LakatosTest"
export LEAN_PATH="$build"

# An unfinished proof (`sorry`) is only a warning by default.
for module in Lakatos/{Core,Interaction/Defs,Interaction/Basic} Lakatos \
    LakatosTest/{FairCoin,CoinGame,SignTest,FivePairs,Interactive,Budget}; do
  "$lean" -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
done
echo "--- Acceptance audit"
"$lean" -DwarningAsError=true LakatosTest/Audit.lean
echo "All checks passed."
