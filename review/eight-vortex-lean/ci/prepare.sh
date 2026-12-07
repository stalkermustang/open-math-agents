#!/usr/bin/env bash
set -euo pipefail

install_dir="$HOME/.cache/eight-vortex-lean-4.33.1"
if [[ ! -x "$install_dir/bin/lean" ]]; then
  mkdir -p "$install_dir"
  archive="$RUNNER_TEMP/lean-4.33.1-linux.tar.zst"
  curl --fail --location --retry 4 -o "$archive" \
    https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
  echo "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  $archive" | sha256sum -c -
  tar --zstd -xf "$archive" -C "$install_dir" --strip-components=1
  rm "$archive"
fi
export PATH="$install_dir/bin:$PATH"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lean --version
mapfile -t dependencies < <(sed -n 's/^import \(Mathlib\.[A-Za-z0-9._]*\)$/\1/p' EightVortex/*.lean | LC_ALL=C sort -u)
[[ "${#dependencies[@]}" -gt 0 ]]
lake exe cache get "${dependencies[@]}"
lake build +EightVortex.AxialCount EightVortex
lake env lean Audit.lean
