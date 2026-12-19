# Audit witnesses, 2026-09-30

These programs check runtime facts used in the
[audit report](../../../../docs/ghost-log/raftrs/audit-2026-09-30.md).
They do not verify a complete host execution or establish that every ghost precondition holds.
Neither the implementation nor upstream is changed.

- `upstream.rs`: run against the pinned upstream crate.
- `port.rs`: the same witnesses against the erased port, using the existing benchmark module wiring.
- `read-output-mutation.patch`: deliberate incorrect local read output; apply only to a temporary source copy.

The three runtime witnesses establish:

1. Removing and re-adding an existing learner inside a joint change recreates its progress, contradicting the trusted wrapper's characterization of `last_map_change == Add`.
2. A persistence completion can generate a LightReady message with a commit index newer than the Ready's certificate. This witness starts from one voter and one learner through the ordinary constructor; it is a path witness, not a verified gated bootstrap.
3. The ordinary constructor accepts `batch_append=true`, while the port's trusted postcondition promises a `wf` containing `!batch_append`.

## Run the upstream witnesses

From the repository root, generate a temporary manifest (no repository Cargo files need to change):

```bash
python3 - <<'PY'
from pathlib import Path
repo = Path.cwd()
out = Path('/tmp/ghost-log-audit-repro')
out.mkdir(exist_ok=True)
(out / 'Cargo.toml').write_text(f'''[package]
name = "ghost-log-audit-repro"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "witness"
path = "{repo}/scripts/bench/raftrs/audit_20260930/upstream.rs"
[dependencies]
raft = {{ path = "{repo}/third_party/raft-rs" }}
slog = "2"
''')
PY
CARGO_TARGET_DIR="$PWD/scripts/bench/raftrs/origbench/target" cargo run --manifest-path /tmp/ghost-log-audit-repro/Cargo.toml --release --bin witness
```

## Run the port witnesses

With a working Verus launcher (the audit used `~/.local/verus-shim/verus`):

```bash
verus scripts/bench/raftrs/audit_20260930/port.rs --compile --no-verify -C opt-level=3 -o /tmp/ghost-log-port-audit
/tmp/ghost-log-port-audit
```

Both programs should complete with:

```text
old tracked id=2; joint change count=2
CONFIRMED: existing learner is re-added with fresh progress; enter_joint_gated's !old_tr.contains(id) equivalence is false
Ready certificate commit=0; LightReady commit=Some(1), messages=0
Second Ready certificate commit=1; LightReady commit=Some(2), messages=1
Unchecked RawNode::new accepts batch_append=true, incompatible with gate_base in its promised wf
```

The upstream field is private, so the upstream program checks constructor success; the port additionally asserts the actual returned field. The joint witness checks progress changes from matched=5 to matched=0, without relying on access to the private upstream MapChangeType enum.

## Reproduce the proof-coverage mutation

From the repository root, using a fresh temporary directory:

```bash
audit_tmp=$(mktemp -d /tmp/ghost-log-read-mutation.XXXXXX)
cp -a src "$audit_tmp/src"
patch -d "$audit_tmp" -p1 < scripts/bench/raftrs/audit_20260930/read-output-mutation.patch
verus "$audit_tmp/src/lib.rs" --crate-type=dylib --verify-only-module ports::raftrs::raft --verify-function handle_ready_read_index --num-threads 2
```

At the audited revision, pinned Verus `0.2026.08.02.b677dd5` reported
`1 verified, 0 errors (partial verification with --verify-*)` for the deliberately wrong output.
This is a missing functional-output contract, not a claim that the current executable returns zero.
After fixing that contract, the desired result is that this mutation fails verification.
