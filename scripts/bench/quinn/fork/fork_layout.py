"""[Q6 fork] Layout: quinn-proto's stream core becomes the verified port. The seven core files (and the coupling,
`streams/couple.rs`) are copied over the originals; the spec they refine (src/protocol/Quic) and the ghost-log
library it uses go in as `qspec`; paths into the port are re-rooted at the crate and the shims mapped back to the
real crates (`bytes`, `rustc_hash`); `tracing` imports come back (QT1 reversed); the `Display`/`Error` impls the
port writes out (QT2, errors_fmt.rs) replace the `thiserror` derives for the five core error types; the one exec
helper of the port's shims the core calls (`stream_keys_of`) goes in as `fork_shims`; vstd is a dependency.
Usage: fork_layout.py QUINN_DIR PORT_DIR SPEC_DIR"""
import sys, os, re, shutil
Q, PORT, SPEC = sys.argv[1:4]
P = Q + "/quinn-proto/src"
CORE = ["connection/streams/state.rs", "connection/streams/mod.rs", "connection/streams/recv.rs",
        "connection/streams/send.rs", "connection/streams/couple.rs", "connection/assembler.rs",
        "connection/send_buffer.rs", "range_set/btree_range_set.rs"]
for f in CORE:
    shutil.copy(os.path.join(PORT, f), os.path.join(P, f))
# methods that gained ghost parameters in Q3: name -> (original arity, ghost parameters added)
GHOST_PARAMS = {"insert": (3, 2), "read": (2, 2), "ensure_ordering": (1, 2), "defragment": (1, 1), "ingest": (4, 2)}
GA1 = "vstd::prelude::Ghost::assume_new()"

def ghost_args(t):
    out, i = [], 0
    pat = re.compile(r"\.(" + "|".join(GHOST_PARAMS) + r")\(")
    while True:
        m = pat.search(t, i)
        if not m: out.append(t[i:]); return "".join(out)
        j, depth, args, cur = m.end(), 1, [], ""
        while depth:
            c = t[j]
            if c in "([{": depth += 1
            elif c in ")]}": depth -= 1
            if depth == 0: break
            if c == "," and depth == 1: args.append(cur); cur = ""
            else: cur += c
            j += 1
        if cur.strip(): args.append(cur)
        arity, extra = GHOST_PARAMS[m.group(1)]
        out.append(t[i:j])
        if len(args) == arity:
            trailing = t[m.end():j].rstrip().endswith(",")
            out.append(("" if trailing or not arity else ", ") + ", ".join([GA1] * extra))
        i = j

# quinn's own unit tests (NT4: not carried by the port; they run on the fork): each core file's trailing
# `#[cfg(test)] mod tests`, from the original
ORIG = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(PORT))), "third_party", "quinn", "quinn-proto", "src")
for f in ["connection/streams/state.rs", "connection/streams/recv.rs", "connection/streams/send.rs",
          "connection/assembler.rs", "connection/send_buffer.rs"]:
    o = open(os.path.join(ORIG, f)).read()
    i = o.index("\n#[cfg(test)]\nmod test")
    d = os.path.join(P, f)
    open(d, "a").write("\n// [Q6 fork] quinn's unit tests for this file, from the original (NT4); calls of methods that\n"
                       "// gained ghost parameters (Q3) pass zero-sized ghost arguments" + ghost_args(o[i:]))
# btree_range_set's tests use `Replace` as an iterator dropped at the end of its statement; the port's QT3 makes its
# `next` and `Drop` explicit methods (`replace_next`, `replace_finish`), and the tests call them the same way
o = open(os.path.join(ORIG, "range_set/btree_range_set.rs")).read()
t = o[o.index("\n#[cfg(test)]\nmod tests {"):]
t = t.replace("    use super::*;\n", """    use super::*;

    // [Q6 fork] QT3 at the tests' call sites: iterate (`replace_next`) and drop (`replace_finish`) explicitly
    fn replace_collect(set: &mut RangeSet, r: Range<u64>) -> Vec<Range<u64>> {
        let mut it = RangeSet::replace(set, r);
        let mut v = Vec::new();
        while let Some(x) = set.replace_next(&mut it) {
            v.push(x);
        }
        set.replace_finish(it);
        v
    }
    fn replace_drop(set: &mut RangeSet, r: Range<u64>) {
        let it = RangeSet::replace(set, r);
        set.replace_finish(it);
    }
""", 1)
t = re.sub(r"set\.replace\(([^)]*)\)\.collect::<Vec<_>>\(\)", r"replace_collect(&mut set, \1)", t)
t = re.sub(r"set\.replace\(([^)]*)\);", r"replace_drop(&mut set, \1);", t)
open(os.path.join(P, "range_set/btree_range_set.rs"), "a").write(
    "\n// [Q6 fork] quinn's unit tests for this file, from the original (NT4), QT3 at the call sites" + t)
# the spec and the ghost-log library
os.makedirs(P + "/qspec", exist_ok=True)
shutil.rmtree(P + "/qspec/Quic", ignore_errors=True)
shutil.copytree(SPEC, P + "/qspec/Quic")
LIB = sorted(f[:-3] for f in os.listdir(os.path.dirname(SPEC)) if f.startswith("ghost_log_") and f.endswith(".rs"))
for m in LIB:
    shutil.copy(os.path.join(os.path.dirname(SPEC), m + ".rs"), P + "/qspec/" + m + ".rs")
open(P + "/qspec/mod.rs", "w").write("#[allow(non_snake_case)] pub mod Quic;\n" + "".join("pub mod %s;\n" % m for m in LIB))
# errors: the port's written-out impls for the five core error types
ef = open(os.path.join(PORT, "errors_fmt.rs")).read()
keep = ["ClosedStream", "ReadError", "ReadableError", "WriteError", "FinishError"]
blocks = re.split(r"\n(?=impl )", ef)
out = ["//! [Q6 fork] the port's QT2 impls (errors_fmt.rs) for the core's error types, in place of `thiserror`'s derives\n"
       "use std::fmt;\nuse crate::{ClosedStream, FinishError, ReadError, ReadableError, WriteError};\n"]
for b in blocks:
    m = re.match(r"impl (?:fmt::Display|std::error::Error) for (\w+)", b)
    if m and m.group(1) in keep: out.append(b.rstrip() + "\n")
open(P + "/fork_errors_fmt.rs", "w").write("\n".join(out))
# the exec helper the core calls from the port's shims, for the real hash map
open(P + "/fork_shims.rs", "w").write('''//! [Q6 fork] the port's `shims::stream_keys_of` (trusted in the port, `external_body`), for quinn's `FxHashMap`
use std::collections::HashMap;
use crate::StreamId;
pub(crate) fn stream_keys_of<V, S>(m: &HashMap<StreamId, V, S>) -> Vec<StreamId> {
    let mut out = Vec::with_capacity(m.len());
    for k in m.keys() {
        out.push(*k);
    }
    out
}
''')
TRACING = {"connection/streams/state.rs": "use tracing::{debug, trace};",
           "connection/streams/mod.rs": "use tracing::trace;",
           "connection/streams/recv.rs": "use tracing::debug;"}
n = 0
for root, _, fs in os.walk(P):
    for f in fs:
        if not f.endswith(".rs"): continue
        p = os.path.join(root, f); rel = os.path.relpath(p, P)
        if not (rel in CORE or rel.startswith("qspec")): continue
        s = open(p).read(); t = s
        t = t.replace("crate::ports::quinn::shims::bytes::", "bytes::")
        t = t.replace("crate::ports::quinn::shims::FxHashMap", "rustc_hash::FxHashMap")
        t = t.replace("crate::ports::quinn::shims::stream_keys_of", "crate::fork_shims::stream_keys_of")
        t = t.replace("crate::ports::quinn::", "crate::")
        t = t.replace("crate::protocol::Quic", "crate::qspec::Quic").replace("crate::protocol::ghost_log_", "crate::qspec::ghost_log_")
        if rel in TRACING:
            t = t.replace("use vstd::prelude::*;", TRACING[rel] + " // [Q6 fork] QT1 reversed\nuse vstd::prelude::*;", 1)
        if t != s: open(p, "w").write(t); n += 1
# callers outside the core: the assembler's ghost parameters (the content view, Q3) are zero-sized; the CRYPTO stream's
# two call sites in connection/mod.rs pass them
cm = P + "/connection/mod.rs"; s = open(cm).read()
GA = "vstd::prelude::Ghost::assume_new(), vstd::prelude::Ghost::assume_new()"
for old, new in [(".insert(crypto.offset, crypto.data.clone(), payload_len)", ".insert(crypto.offset, crypto.data.clone(), payload_len, " + GA + ")"),
                 ("space.crypto_stream.read(usize::MAX, true)", "space.crypto_stream.read(usize::MAX, true, " + GA + ")")]:
    assert s.count(old) == 1, old
    s = s.replace(old, new + " /* [Q6 fork] ghost args */")
open(cm, "w").write(s)
lib = P + "/lib.rs"; s = open(lib).read()
if "pub mod qspec;" not in s:
    s = s.replace("\nmod connection;", "\nmod connection;\n// [Q6 fork] the spec the core refines, and the fork's support\n#[allow(non_snake_case, unused_imports, dead_code, unexpected_cfgs)] pub mod qspec;\nmod fork_shims;\nmod fork_errors_fmt;", 1)
    open(lib, "w").write(s)
c = open(Q + "/quinn-proto/Cargo.toml").read()
if "vstd" not in c:
    c = c.replace("[dependencies]\n", "[dependencies]\nvstd = \"=0.0.0-2026-10-18-0147\" # [Q6 fork] the verified core's ghost types\n", 1)
    open(Q + "/quinn-proto/Cargo.toml", "w").write(c)
print("ok layout; files re-rooted:", n)
