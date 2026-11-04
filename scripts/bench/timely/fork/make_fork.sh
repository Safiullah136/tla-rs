#!/usr/bin/env bash
# [D5] Generate the timely fork whose `progress` and `order` modules are the verified port
# (port-audit.md §6.4): OUT/timely is a copy of third_party/timely with the port and its spec as
# modules of the timely crate, the runtime shims mapped to timely's own (fork_shims.py), the serde
# derives the seed dropped restored (fork_derives.py), imports of ghost items guarded for a plain
# `cargo build` (fork_ghost_imports.py), and the original's `()` / `Duration` timestamp impls
# (fork_impls.rs). Usage: make_fork.sh [OUT=../out/fork]
set -euo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$G/../../../.." && pwd)"; OUT="${1:-$G/../out/fork}"
rm -rf "$OUT"; mkdir -p "$OUT"
cp -r "$ROOT/third_party/timely" "$OUT/timely"; rm -rf "$OUT/timely/target"
T="$OUT/timely/timely"; mkdir -p "$T/src/ports" "$T/src/protocol"
cp -r "$ROOT/src/ports/timely" "$T/src/ports/timely"; cp -r "$ROOT/src/protocol/Timely" "$T/src/protocol/Timely"
# [perf 2026-11-02] the common ghost-log library the instance has used since R2 (ghost only, erased by rustc)
cp "$ROOT"/src/protocol/ghost_log_*.rs "$T/src/protocol/"
python3 "$G/fork_layout.py" "$T"
cp "$G/fork_impls.rs" "$T/src/fork_impls.rs"
python3 "$G/fork_shims.py" "$ROOT/src/ports/timely/shims.rs" "$T/src/ports/timely/shims.rs"
python3 - "$T/src/ports/timely/shims.rs" <<'PY'
import re, sys
p = sys.argv[1]; t = open(p).read()
m = re.search(r"^pub mod dataflow \{\n", t, re.M); i = m.start(); j = m.end(); d = 1
while d:
    c = t[j]; d += (c == '{') - (c == '}'); j += 1
t = t[:i] + "// [D5 fork] the dataflow construction stubs are not needed (the port's dataflow copy is out)" + t[j:]
open(p, "w").write(t)
PY
python3 "$G/fork_derives.py" "$ROOT/third_party/timely/timely/src" "$T/src/ports/timely"
python3 "$G/fork_ghost_imports.py" "$T/src/ports/timely" "$T/src/protocol"
# `#[verifier::...]` written outside `verus!` is Verus's only: under rustc it is a cfg_attr
grep -rl '^#\[verifier::external\]$' "$T/src/ports/timely" | xargs -r sed -i 's/^#\[verifier::external\]$/#[cfg_attr(verus_keep_ghost, verifier::external)]/'
echo "fork ready: $T"
# the original's unit tests carried in the port's files call `update_iter` with an `IntoIterator`;
# the port takes an `Iterator` (T3: callers add `.into_iter()`), so the test calls get it too
sed -i -E 's/\.update_iter\((Some\(\([^()]*\)\))\)/.update_iter(\1.into_iter())/g' "$T/src/ports/timely/progress/frontier.rs"
