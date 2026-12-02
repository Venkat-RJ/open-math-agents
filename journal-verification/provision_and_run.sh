#!/usr/bin/env bash
set -euo pipefail

# A single standard public runner; no uploaded artifacts or saved caches.
VERIFY_PAYLOAD_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
VERIFY_RUNTIME_DIR="${RUNNER_TEMP:?RUNNER_TEMP must name temporary runner storage}/three-paper-lean"
mkdir -p "$VERIFY_RUNTIME_DIR/toolchain"
python3 "$VERIFY_PAYLOAD_DIR/run_checks.py" --preflight-only

VERIFY_TOOLCHAIN_URL='https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst'
printf 'TOOLCHAIN_RELEASE_URL=%s\n' "$VERIFY_TOOLCHAIN_URL"
curl --fail --location --silent --show-error --retry 2 --connect-timeout 30 --max-time 240 \
  "$VERIFY_TOOLCHAIN_URL" -o "$VERIFY_RUNTIME_DIR/toolchain.tar.zst"
sha256sum "$VERIFY_RUNTIME_DIR/toolchain.tar.zst"
tar --zstd -xf "$VERIFY_RUNTIME_DIR/toolchain.tar.zst" -C "$VERIFY_RUNTIME_DIR/toolchain"
export PATH="$VERIFY_RUNTIME_DIR/toolchain/lean-4.33.1-linux/bin:$PATH"
lean --version
lake --version
python3 "$VERIFY_PAYLOAD_DIR/run_checks.py" --work-dir "$VERIFY_RUNTIME_DIR/project"
