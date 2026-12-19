#!/usr/bin/env bash
set -euo pipefail
example_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
example_tmp="$(mktemp -d)"
trap 'rm -rf -- "$example_tmp"' EXIT
"${VERUS_BIN:-verus}" --no-cheating --compile "$example_dir/main.rs" -o "$example_tmp/example"
"$example_tmp/example"
