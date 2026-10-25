#!/usr/bin/env bash
set -euo pipefail
example_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
exec "${VERUS_BIN:-verus}" --crate-type=lib --no-cheating --triggers-mode silent "$example_dir/lib.rs" "$@"
