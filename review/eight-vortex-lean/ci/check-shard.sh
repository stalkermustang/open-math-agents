#!/usr/bin/env bash
set -euo pipefail
shard="$1"
[[ "$shard" =~ ^[0-7]$ ]]
export PATH="$HOME/.cache/eight-vortex-lean-4.33.1/bin:$PATH"
output_dir=".lake/build/lib/lean/EightVortex"
mkdir -p "$output_dir" "proof-objects"
for ((group=shard; group<61; group+=8)); do
  printf -v module 'AxialData%02d' "$group"
  echo "::group::Checking $module"
  lake env lean -j 1 -M 7000 --root=. -o "$output_dir/$module.olean" "EightVortex/$module.lean"
  cp "$output_dir/$module.olean" proof-objects/
  echo "::endgroup::"
done
