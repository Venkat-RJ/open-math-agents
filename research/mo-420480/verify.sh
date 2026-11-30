#!/usr/bin/env bash
# Run from a checkout of this fork. Pass the pinned formal-conjectures checkout
# after installing its toolchain and Mathlib cache.
set -euo pipefail
fc=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
stage=$(mktemp -d)
git clone --quiet https://github.com/32805433/Adian-Rabin.git "$stage/prior"
git -C "$stage/prior" checkout --quiet fb4a401e8fbdba36e7b35c11fde2baa15592e185
mkdir -p "$stage/modules/OMAStatements"
cp "$root/statements/mo-420480.lean" "$stage/modules/OMAStatements/S_mo_420480.lean"
cd "$fc"
export LEAN_PATH="$stage/modules:$(lake env printenv LEAN_PATH)"
lean_bin=$(lake env which lean)
"$lean_bin" --version
python3 - "$stage" "$lean_bin" <<'PY'
from pathlib import Path
import re
import subprocess
import sys

stage = Path(sys.argv[1])
lean = sys.argv[2]
source = stage / "prior"
output = stage / "modules"
modules = {".".join(p.relative_to(source).with_suffix("").parts): p for p in source.rglob("*.lean")}
done = set()

def build(name):
    if name in done:
        return
    path = modules[name]
    for dep in re.findall(r"(?m)^(?:public\s+)?import\s+(\w+(?:\.\w+)*)", path.read_text()):
        if dep in modules:
            build(dep)
    dest = (output / path.relative_to(source)).with_suffix(".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run([lean, "-j1", "-R", str(source), "-o", str(dest), str(path)], check=True)
    done.add(name)

build("GroupUndecidability")
PY
"$lean_bin" -j1 -R "$stage/modules" -o "$stage/modules/OMAStatements/S_mo_420480.olean" \
  "$stage/modules/OMAStatements/S_mo_420480.lean"
"$lean_bin" -j1 "$here/Disproof.lean"
