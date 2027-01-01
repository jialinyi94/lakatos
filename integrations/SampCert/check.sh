#!/usr/bin/env bash
# Run after the main check. Read the pinned sources from a local SampCert clone.
set -euo pipefail
upstream=$(git -C "${1:?Pass a local SampCert checkout}" rev-parse --show-toplevel)
rev=e85bd645ac21fd2a533bc77ce53d8962fece851a
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
git -C "$upstream" archive "$rev" SampCert | tar -xf - -C "$work"
lake build --wfail Lakatos.Privacy.ByteSampler
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
# Compile only the two transitive dependency sets with the Lakatos toolchain.
# No upstream FFI, documentation tools or additional Mathlib version are needed.
for module in SLang Util/Util Foundations/{Monad,Auto,While,Until,UniformByte,UniformP2,Basic} \
    Samplers/Uniform/{Code,Properties,Basic} Samplers/{Bernoulli,Geometric}/{Code,Properties}
do
  file="$work/SampCert/$module"
  lean --root="$work" -o "$file.olean" "$file.lean"
done
lean -DwarningAsError=true integrations/SampCert/Bridge.lean
echo "SampCert agreement checked."
