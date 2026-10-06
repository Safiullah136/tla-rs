#!/usr/bin/env bash
# Execute with bash reference.sh [cargo-run arguments, e.g. --offline].
# No dependency substitutions, checkout resets, or manifest/lockfile edits.
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
checkout=${TIKV_CHECKOUT:-"$here/../../../third_party/tikv"}
checkout=$(CDPATH= cd -- "$checkout" && pwd)
pin=a1fdd6a59bb9c8a282c15677e1894501a52425cf
[[ $(git -C "$checkout" rev-parse HEAD) == "$pin" ]] || {
    echo "reference: checkout HEAD is not $pin" >&2; exit 1;
}
git -C "$checkout" cat-file -e "$pin^{commit}"
# Compare compiled protocol, engine/codec closure, and resolution/build inputs
# against the pinned Git object, not merely against the current index.
git -C "$checkout" diff --quiet "$pin" -- src components Cargo.toml Cargo.lock \
    build.rs rust-toolchain.toml .cargo || {
    echo 'reference: pinned source/build inputs differ; refusing native-reference claim' >&2
    exit 1
}
# Reject untracked Rust or build inputs that could change module resolution.
# The runner's own example is created only AFTER this audit.
python3 - "$checkout" <<'PY'
import pathlib, subprocess, sys, tomllib
root = pathlib.Path(sys.argv[1])
manifest = tomllib.loads((root / 'Cargo.toml').read_text())
package = manifest['package']
if package['name'] != 'tikv' or package.get('autoexamples', True) is not True:
    raise SystemExit('reference: root package must enable Cargo autoexamples; no manifest edits made')
paths = subprocess.check_output(['git', '-C', str(root), 'ls-files', '--others', '--exclude-standard', '-z'])
for raw in paths.split(b'\0'):
    if not raw:
        continue
    p = pathlib.PurePosixPath(raw.decode())
    if p.parts[0] in ('src', 'components', '.cargo') and (p.suffix in ('.rs', '.toml') or p.name == 'build.rs'):
        raise SystemExit(f'reference: untracked source/build input: {p}')
PY
# Cargo's edition-2021 default auto-discovers examples/*.rs. mktemp reserves a
# collision-free filename; trap removes that file only, never user examples.
mkdir -p -- "$checkout/examples"
example_file=$(mktemp "$checkout/examples/tikv_2pc_reference_XXXXXXXX.rs")
trap 'rm -f -- "$example_file"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
example=$(basename -- "$example_file" .rs)
python3 - "$here/reference.rs" "$example_file" <<'PY'
import json, pathlib, sys
source = str(pathlib.Path(sys.argv[1]).resolve())
pathlib.Path(sys.argv[2]).write_text('include!(' + json.dumps(source) + ');\n')
PY
cd -- "$checkout"
# FEATURES accumulates e.g. failpoints for compaction-filter fixtures; the
# earlier captures ran with default features only.
cargo +nightly-2026-01-30 run --locked ${FEATURES:+--features "$FEATURES"} \
    -p tikv --example "$example" "$@"
