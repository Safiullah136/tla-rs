#!/usr/bin/env python3
"""[DL5] A delta-rs whose commit path is the verified port (docs/ghost-log/delta-rs/perf.md).

OUT is `git archive` of BASE, the pin with the three fixes (`reports/upstream-drafts/delta-rs/patches`), so that
the fork and BASE differ only by verification: the fixes are in both. In it:
 (1) `kernel/transaction/conflict_checker.rs` and `logstore/committer.rs` are the port's executable code
     (erase.py: the verification lines dropped), with the original's unit tests appended;
 (2) in `kernel/transaction/mod.rs`, the commit loop (`IntoFuture for PreparedCommit`) is the port's
     (`into_future_body` and its nested `commit_with_retries`), with its glue;
 (3) the port's stand-ins are mapped back to delta-rs's (`unshim`): module paths, the shims of external crates,
     the concrete types the port used for `dyn` ones (T4, by the originals the port records), the error newtype
     (DT1), the store view (`sv`), the `datafusion` cfg (DT0).
Usage: make_fork.py PAPER_TABLE CLONE BASE OUT"""
import os, re, subprocess, sys

G = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(G, "../../../.."))
PAPER, CLONE, BASE, OUT = sys.argv[1:5]
PORT = os.path.join(ROOT, "src/ports/deltars")
CORE = os.path.join(OUT, "crates/core/src")


def sh(*a, **k):
    return subprocess.check_output(a, **k).decode()


def erased(rel):
    return sh(sys.executable, os.path.join(G, "erase.py"), PAPER, os.path.join(PORT, rel))


def original(rel):
    return sh("git", "-C", CLONE, "show", f"{BASE}:crates/core/src/{rel}")


def tail_from(text, marker_line):
    """The original's lines from the `#[cfg(test)]` module on."""
    lines = text.split("\n")
    for i, l in enumerate(lines):
        if l.startswith("#[cfg(test)]") and i >= marker_line - 2:
            return "\n".join(lines[i:])
    raise SystemExit("no test module")


def unshim(s):
    out = []
    for line in s.split("\n"):
        st = line.strip()
        # imports the port added for its proofs (spec items, coupling, the spec)
        if st.startswith("use ") and ("[port, diff-2]" in line or "coupling::" in line or "protocol::Delta::" in line
                                      or re.search(r"protocol::Delta\b(?!Operation)", line)):
            continue
        # the alias that keeps external crates' `use` lines verbatim: the crates are dependencies here
        if re.match(r"use crate::ports::deltars::shims::\{[^}]*\};", st) or re.match(r"use crate::ports::deltars::shims::(\w+);", st):
            continue
        # the store view: a parameter, an argument on its own line
        if re.match(r"sv: &mut [\w:]*StoreView,", st) or re.match(r"sv,\s*(//.*)?$", st):
            continue
        line = re.sub(r",\s*sv: &mut [\w:]*StoreView", "", line)
        line = re.sub(r",\s*sv\)", ")", line)
        # DT1: the error newtype was `Box<dyn Error + Send + Sync>`
        line = re.sub(r"(crate::ports::deltars::shims::)?DynError::new\(", "Box::new(", line)
        line = re.sub(r"\bDynError\b", "Box<dyn std::error::Error + Send + Sync + 'static>", line)
        # DT0: the `datafusion` feature
        line = line.replace("#[cfg(all())] // [port, DT0]", "#[cfg(feature = \"datafusion\")] // [port, DT0]")
        line = line.replace("#[cfg(any())] // [port, DT0]", "#[cfg(not(feature = \"datafusion\"))] // [port, DT0]")
        # T4: `dyn` types back
        line = line.replace("{LogStoreHandle as LogStore, get_actions}", "{LogStore, get_actions}")
        line = line.replace("log_store: &LogStore, // [port, T4] `&dyn LogStore`", "log_store: &dyn LogStore,")
        line = line.replace("DynObjectStore as ObjectStore", "ObjectStore")
        if "[port, T4] `dyn ObjectStore`" in line:
            line = line.replace("Arc<ObjectStore>", "Arc<dyn ObjectStore>")
        # T4 in the committer: the trait is `#[async_trait]`, the commit methods implement it
        if "pub trait Committer: Send + Sync { // [port, T4]" in line:
            out.append("#[async_trait::async_trait]")
        if "impl FileSystemCommitter { // [port, T4] `impl Committer for FileSystemCommitter`" in line:
            out.append("#[async_trait::async_trait]")
            line = "impl Committer for FileSystemCommitter {"
        line = line.replace("    pub async fn commit(", "    async fn commit(")
        line = line.replace("pub async fn abort( // [port, T4] `pub`", "async fn abort(")
        line = line.replace("pub fn payload_kind(&self) -> PayloadKind { // [port, T4] `pub`", "fn payload_kind(&self) -> PayloadKind {")
        # adapters: where the port's stand-in returns a `Vec` and delta-rs an iterator, collect it (the verified
        # code works on the collected files, as the port's contracts state)
        line = line.replace("Ok(files) => files,", "Ok(files) => files.collect(),")
        line = line.replace(".file_adds(), // [port, T11] `.into_iter().map(|f| f.to_add())`",
                            ".into_iter().map(|f| f.to_add()).collect::<Vec<_>>(), // [port, T11]")
        line = line.replace("Ok(matched) => cloned_adds(&matched),", "Ok(matched) => cloned_adds(&matched.collect::<Vec<_>>()),")
        # paths: the port mirrors delta-rs's module tree; external crates by name
        line = line.replace("crate::ports::deltars::shims::", "")
        line = line.replace("crate::ports::deltars::", "crate::")
        out.append(line)
    return "\n".join(out)


os.makedirs(OUT, exist_ok=True)
subprocess.check_call(f"git -C {CLONE} archive {BASE} | tar -x -C {OUT}", shell=True)

# (1) the checker and the committer
cc = unshim(erased("kernel/transaction/conflict_checker.rs"))
tests = tail_from(original("kernel/transaction/conflict_checker.rs"), 742)
# the port takes the winning commit's actions as a `&Vec` (T4): the original's unit test passes an array
tests = tests.replace("can_downgrade_to_snapshot_isolation(&[", "can_downgrade_to_snapshot_isolation(&vec![")
cc += "\n" + tests + "\n"
open(os.path.join(CORE, "kernel/transaction/conflict_checker.rs"), "w").write(cc)

cm = unshim(erased("logstore/committer.rs"))
cm += "\n" + tail_from(original("logstore/committer.rs"), 183) + "\n"
open(os.path.join(CORE, "logstore/committer.rs"), "w").write(cm)
# (2) the commit loop
def block_from(text, start_pat):
    """The text of the item starting at the line that contains `start_pat`, through its matching brace (braces in
    comments and string literals are not counted)."""
    i = text.index(start_pat)
    i = text.rindex("\n", 0, i) + 1
    depth, seen, pos = 0, False, i
    for line in text[i:].split("\n"):
        code = re.sub(r'"(\\.|[^"\\])*"', '""', line)
        code = code.split("//", 1)[0]
        for c in code:
            if c == "{": depth += 1; seen = True
            elif c == "}": depth -= 1
        pos += len(line) + 1
        if seen and depth == 0:
            return i, pos - 1
    raise SystemExit("unbalanced: " + start_pat)

port_mod = erased("kernel/transaction/mod.rs")
a, b = block_from(port_mod, "impl<'a> PreparedCommit<'a> { // [port, DT2]")
loop = unshim(port_mod[a:b])
loop = loop.replace("table_data: Option<&'a EagerSnapshot>,", "table_data: Option<&'a dyn TableReference>,")
loop = loop.replace("committer: &Arc<FileSystemCommitter>,", "committer: &Arc<dyn Committer>,")
glue = """

impl<'a> IntoFuture for PreparedCommit<'a> {
    type Output = DeltaResult<PostCommit>;
    type IntoFuture = BoxFuture<'a, Self::Output>;

    fn into_future(self) -> Self::IntoFuture {
        Box::pin(async move { self.into_future_body().await })
    }
}

/// The port's `own_entry` (host): the two commits carry the same transaction id (D1's fix, its host part).
fn own_entry(a: &Bytes, b: &Bytes) -> bool {
    match (get_actions(0, a), get_actions(0, b)) {
        (Ok(x), Ok(y)) => matches!((commit_txn_id(&x), commit_txn_id(&y)), (Some(i), Some(j)) if i == j),
        _ => false,
    }
}
"""
base = original("kernel/transaction/mod.rs")
c, d = block_from(base, "impl<'a> IntoFuture for PreparedCommit<'a> {")
mod = base[:c] + loop + glue + base[d:]
open(os.path.join(CORE, "kernel/transaction/mod.rs"), "w").write(mod)
print("fork written:", OUT)
