#!/usr/bin/env bash
# Run exact decoded conformance, not byte-codec verification or a Verus proof.
# Usage: compare.sh [--native captured-native.txt] [--port captured-port.txt]
#                   [--out directory] [--adversarial] [-- reference.sh/cargo-run arguments]
# Example: CMAKE=/usr/bin/cmake CXXFLAGS='-include cstdint' \
#          ./compare.sh -- --offline
# VERUS selects the port compiler; all native CMAKE/CXXFLAGS/CARGO_TARGET_DIR,
# TIKV_CHECKOUT etc. environment variables pass through to reference.sh.
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
verus=${VERUS:-verus}
out="$here/out/compare"
native=''
port=''
suite=classic
run_args=()
usage() {
    printf '%s\n' 'Usage: compare.sh [--native FILE] [--port FILE] [--out DIR] [--adversarial] [-- reference.sh/cargo-run arguments]'
}
while (($#)); do
    case "$1" in
        --native|--port|--out)
            if (($# < 2)); then usage >&2; exit 2; fi
            case "$1" in
                --native) native=$2 ;;
                --port) port=$2 ;;
                --out) out=$2 ;;
            esac
            shift 2 ;;
        --adversarial) suite=adversarial; run_args=(--adversarial); shift ;;
        --) shift; break ;;
        --help|-h) usage; exit 0 ;;
        *) printf 'Unknown option: %s\n' "$1" >&2; usage >&2; exit 2 ;;
    esac
done
mkdir -p -- "$out"
if [[ -z "$native" ]]; then
    native="$out/native.txt"
    if [[ $suite == adversarial ]]; then
        bash "$here/reference.sh" "$@" -- "${run_args[@]}" > "$native"
    else
        bash "$here/reference.sh" "$@" > "$native"
    fi
elif (($#)); then
    echo 'Native output supplied: trailing reference arguments would be ignored; refusing.' >&2
    exit 2
fi
if [[ -z "$port" ]]; then
    port="$out/port.txt"
    "$verus" "$here/port.rs" --edition=2021 --compile --no-verify -C opt-level=2 -o "$out/port"
    "$out/port" "${run_args[@]}" > "$port"
fi
python3 "$here/compare.py" "$native" "$port" --decoded-dir "$out" --suite "$suite"
