#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.cache/eight-vortex-lean-4.33.1/bin:$PATH"
output_dir=".lake/build/lib/lean/EightVortex"
for i in $(seq 0 60); do
  printf -v file 'AxialData%02d.olean' "$i"
  test -s "proof-objects/$file"
  cp "proof-objects/$file" "$output_dir/$file"
done
lake env lean -j 1 -M 9500 --root=. -o "$output_dir/AxialAll.olean" EightVortex/AxialAll.lean
lake env lean ci/AxialAudit.lean | tee proof-audit.txt
python3 - <<'PY'
from pathlib import Path
import re
text = Path('proof-audit.txt').read_text()
found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
assert len(found) == 1 and found[0][0] == 'EightVortex.Axial.axial_exclusions', text
assert set(s.strip() for s in found[0][1].split(',')) <= {'propext', 'Classical.choice', 'Quot.sound'}, text
PY
lake env leanchecker -v EightVortex.AxialAll | tee -a proof-audit.txt
