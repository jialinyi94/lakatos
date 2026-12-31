#!/usr/bin/env bash
# Check every proof and print the axioms it uses. Needs only Lean.
# Set LEAN_BIN to use a particular lean executable.
set -euo pipefail
cd "$(dirname "$0")"
lean=${LEAN_BIN:-lean}
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir "$build/Lakatos"
export LEAN_PATH="$build"

for module in Certificate Interactive; do
  # An unfinished proof (`sorry`) is only a warning by default.
  "$lean" -DwarningAsError=true -o "$build/Lakatos/$module.olean" "Lakatos/$module.lean"
done | tee "$build/audit.txt"

# Accept only Lean's standard axioms.
others=$(tr '\n' ' ' < "$build/audit.txt" | grep -o 'depends on axioms: \[[^]]*\]' |
  sed 's/.*\[//; s/\]//' | tr -d ' ' | tr ',' '\n' | sort -u |
  grep -vxE 'propext|Quot\.sound|Classical\.choice' || true)
if [[ -n "$others" ]]; then
  printf 'Unexpected axioms:\n%s\n' "$others" >&2
  exit 1
fi
echo "All checks passed."
