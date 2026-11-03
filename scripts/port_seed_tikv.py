#!/usr/bin/env python3
"""Seed src/ports/tikv/<file> from the pinned TiKV (third_party/tikv.lock, v8.5.8), T1a of
docs/ghost-log/tikv/roadmap.md.

The ONLY edits applied are mechanical and counted (the diff-1 ledger, docs/ghost-log/tikv/port-audit.md):
  (1) import re-anchoring. Two source crates are ported into one module tree: `txn_types` (its `crate::`
      becomes `crate::ports::tikv::txn_types::`) and TiKV's `src/storage` (its `crate::` becomes
      `crate::ports::tikv::`, and `txn_types::` the ported module). `tikv_kv::` and `crate::storage::kv::`
      both become `crate::ports::tikv::storage::kv::` (TiKV re-exports the one as the other). Every other
      external crate becomes `crate::ports::tikv::shims::<crate>::`.
  (2) dropping proc-macro attributes no shim can supply: the `thiserror::Error` derive and its
      `#[error(..)]` attributes.
  (3) dropping the declarations of modules that are not ported (`consistency_check`, `mvcc_read_tracker`,
      `scanner`, `stream_event`): their items the port uses come from the shims; `metrics` keeps its
      declaration and is a hand-written no-op shim; `extern crate` declarations are dropped; TiKV's
      `pub mod tests` of `mvcc/mod.rs` is gated `#[cfg(test)]`.
Every rewritten or dropped line is counted and printed. `lib.rs` becomes `mod.rs`.

Usage: scripts/port_seed_tikv.py [file ...] [--force]   (default: all mapped files)
"""
import glob, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ORIG = os.path.join(ROOT, "third_party/tikv")
PORT = os.path.join(ROOT, "src/ports/tikv")
ANCHOR = "crate::ports::tikv"
SHIMS = ANCHOR + "::shims"

# (source path in the pin, destination under src/ports/tikv, the crate the source belongs to)
FILES = [
    ("components/txn_types/src/lib.rs", "txn_types/mod.rs", "txn_types"),
    ("components/txn_types/src/types.rs", "txn_types/types.rs", "txn_types"),
    ("components/txn_types/src/lock.rs", "txn_types/lock.rs", "txn_types"),
    ("components/txn_types/src/write.rs", "txn_types/write.rs", "txn_types"),
    ("components/txn_types/src/timestamp.rs", "txn_types/timestamp.rs", "txn_types"),
    ("src/storage/mvcc/mod.rs", "storage/mvcc/mod.rs", "tikv"),
    ("src/storage/mvcc/txn.rs", "storage/mvcc/txn.rs", "tikv"),
    ("src/storage/mvcc/reader/mod.rs", "storage/mvcc/reader/mod.rs", "tikv"),
    ("src/storage/mvcc/reader/reader.rs", "storage/mvcc/reader/reader.rs", "tikv"),
    ("src/storage/mvcc/reader/point_getter.rs", "storage/mvcc/reader/point_getter.rs", "tikv"),
    # T-slice: the transaction layer's hub and the slice's commands and actions (prewrite, commit), the latch,
    # the txn status cache, the storage root's types and errors, the lock manager's interface
    ("src/storage/txn/mod.rs", "storage/txn/mod.rs", "tikv"),
    ("src/storage/txn/latch.rs", "storage/txn/latch.rs", "tikv"),
    ("src/storage/txn/txn_status_cache.rs", "storage/txn/txn_status_cache.rs", "tikv"),
    ("src/storage/txn/commands/mod.rs", "storage/txn/commands/mod.rs", "tikv"),
    ("src/storage/txn/commands/macros.rs", "storage/txn/commands/macros.rs", "tikv"),
    ("src/storage/txn/commands/prewrite.rs", "storage/txn/commands/prewrite.rs", "tikv"),
    ("src/storage/txn/commands/commit.rs", "storage/txn/commands/commit.rs", "tikv"),
    # [T1b] the remaining gated commands and their actions
    ("src/storage/txn/commands/rollback.rs", "storage/txn/commands/rollback.rs", "tikv"),
    ("src/storage/txn/commands/cleanup.rs", "storage/txn/commands/cleanup.rs", "tikv"),
    ("src/storage/txn/commands/check_secondary_locks.rs", "storage/txn/commands/check_secondary_locks.rs", "tikv"),  # [T3b-3]
    ("src/storage/txn/commands/check_txn_status.rs", "storage/txn/commands/check_txn_status.rs", "tikv"),
    ("src/storage/txn/commands/resolve_lock.rs", "storage/txn/commands/resolve_lock.rs", "tikv"),
    ("src/storage/txn/commands/resolve_lock_lite.rs", "storage/txn/commands/resolve_lock_lite.rs", "tikv"),
    ("src/storage/txn/commands/resolve_lock_readphase.rs", "storage/txn/commands/resolve_lock_readphase.rs", "tikv"),
    ("src/storage/txn/commands/acquire_pessimistic_lock.rs", "storage/txn/commands/acquire_pessimistic_lock.rs", "tikv"),  # [T4b]
    ("src/storage/txn/commands/pessimistic_rollback.rs", "storage/txn/commands/pessimistic_rollback.rs", "tikv"),  # [T4b]
    ("src/storage/txn/commands/pessimistic_rollback_read_phase.rs", "storage/txn/commands/pessimistic_rollback_read_phase.rs", "tikv"),  # [T4b]
    ("src/storage/txn/commands/txn_heart_beat.rs", "storage/txn/commands/txn_heart_beat.rs", "tikv"),  # [HB-1]
    ("src/storage/txn/commands/acquire_pessimistic_lock_resumed.rs", "storage/txn/commands/acquire_pessimistic_lock_resumed.rs", "tikv"),  # [PL-6]
    ("src/storage/txn/actions/acquire_pessimistic_lock.rs", "storage/txn/actions/acquire_pessimistic_lock.rs", "tikv"),  # [T4b]
    ("src/storage/txn/actions/cleanup.rs", "storage/txn/actions/cleanup.rs", "tikv"),
    ("src/storage/txn/actions/check_txn_status.rs", "storage/txn/actions/check_txn_status.rs", "tikv"),
    ("src/storage/txn/actions/mod.rs", "storage/txn/actions/mod.rs", "tikv"),
    ("src/storage/txn/actions/prewrite.rs", "storage/txn/actions/prewrite.rs", "tikv"),
    ("src/storage/txn/actions/commit.rs", "storage/txn/actions/commit.rs", "tikv"),
    ("src/storage/txn/actions/common.rs", "storage/txn/actions/common.rs", "tikv"),
    ("src/storage/txn/actions/check_data_constraint.rs", "storage/txn/actions/check_data_constraint.rs", "tikv"),
    # [T2-3] the scheduler's synchronous parts (an item subset, ITEM_SUBSETS) and the task
    ("src/storage/txn/scheduler.rs", "storage/txn/scheduler.rs", "tikv"),
    ("src/storage/txn/task.rs", "storage/txn/task.rs", "tikv"),
    ("src/storage/types.rs", "storage/types.rs", "tikv"),
    ("src/storage/errors.rs", "storage/errors.rs", "tikv"),
    ("src/storage/lock_manager/mod.rs", "storage/lock_manager/mod.rs", "tikv"),
    ("components/tikv_util/src/deadline.rs", "shims/tikv_util/deadline.rs", "tikv_util"),
    ("components/tikv_util/src/lru.rs", "shims/tikv_util/lru.rs", "tikv_util"),
    # the codec (trusted, roadmap §0) and the storage interface's cursor, carried verbatim as code so that
    # the port runs; they are not verified (the codec's contract is stated in surface/trusted.txt)
    ("components/tikv_util/src/codec/mod.rs", "shims/tikv_util/codec/mod.rs", "tikv_util"),
    ("components/tikv_util/src/codec/bytes.rs", "shims/tikv_util/codec/bytes.rs", "tikv_util"),
    ("components/tikv_util/src/codec/number.rs", "shims/tikv_util/codec/number.rs", "tikv_util"),
    ("components/tikv_util/src/keybuilder.rs", "shims/tikv_util/keybuilder.rs", "tikv_util"),
    ("components/tikv_kv/src/cursor.rs", "storage/kv/cursor.rs", "tikv_kv"),
    # tidb's `codec` crate (`components/codec`; trusted with tikv_util's codec): the number codec the
    # write parser reads with; `byte` (the memcomparable byte codec) is not carried
    ("components/codec/src/lib.rs", "shims/codec/mod.rs", "codec"),
    ("components/codec/src/buffer.rs", "shims/codec/buffer.rs", "codec"),
    ("components/codec/src/number.rs", "shims/codec/number.rs", "codec"),
    ("components/codec/src/error.rs", "shims/codec/error.rs", "codec"),
    ("components/codec/src/convert.rs", "shims/codec/convert.rs", "codec"),
    # the `farmhash` crate (crates.io 1.1.5, edition 2015), verbatim: `Key::gen_hash` (the latch slot of
    # T2) is its fingerprint64
    ("src/lib.rs", "shims/farmhash/mod.rs", "farmhash"),
    ("src/platform.rs", "shims/farmhash/platform.rs", "farmhash"),
    ("src/farmhashna.rs", "shims/farmhash/farmhashna.rs", "farmhash"),
    ("src/farmhashmk.rs", "shims/farmhash/farmhashmk.rs", "farmhash"),
    ("src/farmhashuo.rs", "shims/farmhash/farmhashuo.rs", "farmhash"),
    ("src/farmhashxo.rs", "shims/farmhash/farmhashxo.rs", "farmhash"),
    ("src/farmhashna_shared.rs", "shims/farmhash/farmhashna_shared.rs", "farmhash"),
    ("src/farmhashcc_shared.rs", "shims/farmhash/farmhashcc_shared.rs", "farmhash"),
    ("src/farmhashmk_shared.rs", "shims/farmhash/farmhashmk_shared.rs", "farmhash"),
]

FILES += [
    # the `fxhash` crate (crates.io 0.2.1, edition 2015), verbatim: the slot hash of the txn status cache
    ("lib.rs", "shims/fxhash/mod.rs", "fxhash"),
]
FARMHASH = sorted(glob.glob(os.path.expanduser("~/.cargo/registry/src/*/farmhash-1.1.5")))
FXHASH = sorted(glob.glob(os.path.expanduser("~/.cargo/registry/src/*/fxhash-0.2.1")))
ROOTS = {"farmhash": FARMHASH[0] if FARMHASH else None,    # every other crate is under the pinned TiKV tree
         "fxhash": FXHASH[0] if FXHASH else None}

CRATES = ["kvproto", "tikv_util", "collections", "bitflags", "byteorder", "error_code", "thiserror", "log_wrappers",
          "resource_metering", "farmhash", "static_assertions", "crossbeam", "parking_lot", "tracker", "protobuf",
          "fxhash", "futures_executor",
          "causal_ts", "resource_control", "tokio", "futures", "smallvec",   # [T2-3] the scheduler's imports
          "engine_traits", "raftstore", "concurrency_manager", "tidb_query_datatype", "pd_client", "engine_rocks",
          "prometheus", "lazy_static", "tracing", "log", "slog", "slog_global", "fail", "api_version"]

def rules_for(crate):
    rules = []
    if crate == "txn_types":
        rules.append((re.compile(r"\bcrate::(?!ports::tikv)"), ANCHOR + "::txn_types::", "crate-root re-anchor (txn_types)"))
    elif crate == "tikv_util":
        rules.append((re.compile(r"\bcrate::(?!ports::tikv)"), SHIMS + "::tikv_util::", "crate-root re-anchor (tikv_util)"))
    elif crate == "codec":
        rules.append((re.compile(r"\bcrate::(?!ports::tikv)"), SHIMS + "::codec::", "crate-root re-anchor (codec)"))
    elif crate in ("farmhash", "fxhash"):
        pass   # edition-2015 paths, rewritten line by line below
    elif crate == "tikv_kv":
        rules.append((re.compile(r"\bcrate::(?!ports::tikv)"), ANCHOR + "::storage::kv::", "crate-root re-anchor (tikv_kv)"))
        rules.append((re.compile(r"(?<![\w:])(?:::)?txn_types(?=::)"), ANCHOR + "::txn_types", "txn_types -> the ported module"))
    else:
        rules.append((re.compile(r"(?<![\w:.])codec::"), SHIMS + "::codec::", "codec crate -> shim"))
        rules.append((re.compile(r"\bcrate::storage::kv::"), ANCHOR + "::storage::kv::", "storage::kv re-anchor"))
        rules.append((re.compile(r"\bcrate::(?!ports::tikv)"), ANCHOR + "::", "crate-root re-anchor (tikv)"))
        rules.append((re.compile(r"(?<![\w:])(?:::)?txn_types(?=::)"), ANCHOR + "::txn_types", "txn_types -> the ported module"))
        rules.append((re.compile(r"(?<![\w:])(?:::)?tikv_kv(?=::)"), ANCHOR + "::storage::kv", "tikv_kv -> storage::kv"))
    for c in CRATES:
        rules.append((re.compile(r"(?<![\w:])(?:::)?" + c + r"(?=::)"), SHIMS + "::" + c, c + " -> shim"))
    return rules

DERIVE = re.compile(r"#\[derive\(([^)]*)\)\]")
DROP_DERIVES = {"Error", "thiserror::Error"}
MULTILINE_DERIVE = re.compile(r"#\[derive\(\s*\n([^)]*?)\)\]", re.S)
DROP_ATTR = re.compile(r"^\s*#\[(error)\(.*\)\]\s*$")
# The slice (roadmap §5 T-slice): the commands and actions ported now. Every other command module of
# `txn/commands/mod.rs` (and action of `txn/actions/mod.rs`) is EXCLUDED by the seed: its declaration, its
# re-export, its `Command` variant, its request conversion and its dispatch arms are dropped, each counted.
# T1b widens the slice by shortening this list and re-seeding; nothing else changes.
EXCLUDED_COMMANDS = {
    "atomic_store": ["RawAtomicStore"],  # [T3b-3] check_secondary_locks is ported
    "compare_and_swap": ["RawCompareAndSwap"], "flashback_to_version": ["FlashbackToVersion"],
    "flashback_to_version_read_phase": ["FlashbackToVersionReadPhase"], "flush": ["Flush"], "mvcc_by_key": ["MvccByKey"],
    "mvcc_by_start_ts": ["MvccByStartTs"], "pause": ["Pause"],  # [T4b] pessimistic_rollback(_read_phase) are ported
}  # [PL-6] acquire_pessimistic_lock_resumed is ported  # [HB-1] txn_heart_beat is ported  # [T1b] rollback, cleanup, check_txn_status, resolve_lock, resolve_lock_lite, resolve_lock_readphase are ported; [T3b-3] check_secondary_locks
EXCLUDED_REQUESTS = ["PessimisticLockRequest", "CleanupRequest", "BatchRollbackRequest", "PessimisticRollbackRequest",
                     "TxnHeartBeatRequest", "CheckTxnStatusRequest", "CheckSecondaryLocksRequest", "ResolveLockRequest",
                     "MvccGetByKeyRequest", "MvccGetByStartTsRequest", "PrepareFlashbackToVersionRequest",
                     "FlashbackToVersionRequest", "FlushRequest"]
EXCLUDED_ACTIONS = ["flashback_to_version", "gc"]  # [T4b] acquire_pessimistic_lock is ported  # [T1b] check_txn_status and cleanup are ported
EXCLUDED_VARIANTS = [v for vs in EXCLUDED_COMMANDS.values() for v in vs]
UNPORTED = ["consistency_check", "mvcc_read_tracker", "scanner", "stream_event", "byte",
            "store"] + list(EXCLUDED_COMMANDS) + EXCLUDED_ACTIONS
# (`sched_pool` keeps its declaration: a hand-written subset, T9-subset; [T2-3] `task` is ported and `scheduler` is
# an item subset (ITEM_SUBSETS); `flow_controller` and `lock_waiting_queue` are hand-written subsets of the types
# the scheduler's struct names)
DROP_MODS = re.compile(r"^\s*(pub(\([a-z]+\))? )?mod (" + "|".join(UNPORTED) + r");\s*$")
# a `use` group member rooted at an unported module: `scanner::{ ... },` (multi-line) or `cleanup::cleanup,`
DROP_USE_MEMBER = re.compile(r"\n[ \t]*(" + "|".join(UNPORTED) + r")::(\{[^}]*\}|\w+),")
# `pub use cleanup::Cleanup;` / `pub use flashback_to_version_read_phase::{ ... };` of an excluded command
DROP_PUB_USE = re.compile(r"^pub use (" + "|".join(EXCLUDED_COMMANDS) + r")::(\{[^}]*\}|\w+);\n", re.M)
# a `Command::V(t) => ...,` arm or a `V(V),` variant of an excluded command (single-line)
DROP_ARM = re.compile(r"^[ \t]*Command::(" + "|".join(EXCLUDED_VARIANTS) + r")\(t\) => .*\n", re.M)
DROP_VARIANT = re.compile(r"^[ \t]*(" + "|".join(EXCLUDED_VARIANTS) + r")\(\1\),\n", re.M)
# `impl From<XRequest> for TypedCommand<..> { ... }` of an excluded request
DROP_FROM_REQ = re.compile(r"^impl From<(" + "|".join(EXCLUDED_REQUESTS) + r")> for TypedCommand<", re.M)
RESOLVE_LOCK_CONST = re.compile(r"commands::\{Command, RESOLVE_LOCK_BATCH_SIZE\}")
EXCLUDED_ITEM = re.compile(r"\n[ \t]*scheduler::TxnScheduler,")   # the scheduler module is a one-constant subset
STD_GROUP_OPEN = re.compile(r"^use std::\{\s*$")
# a module replaced by a hand-written subset (T9-subset): its declaration stays, its re-export shrinks to the items carried
SUBSET_MODS = {"src/storage/mvcc/reader/mod.rs": ("scanner", ["has_data_in_range"])}
FAIL_USE = re.compile(r"^use fail::fail_point;\s*$")
PUB_MOD_TESTS_FILE = re.compile(r"^pub mod tests;\s*$")
THISERROR_USE = re.compile(r"^\s*use thiserror::Error;\s*$")
TESTS_REEXPORT = re.compile(r"^pub use self::reader::tests as reader_tests;\s*$")
INTRINSIC_UNLIKELY = re.compile(r"^(use std::intrinsics::|\s+intrinsics::)(\{likely, unlikely\}|unlikely|likely)(;|,)\s*$")
FARMHASH_USE = re.compile(r"^use (platform|farmhash\w*)(::|;)")
RANGE_2015 = re.compile(r"(\d+) ?\.\.\.(\d+)")   # `0 ...16` -> `0 ..=16`
ANON_PARAM = re.compile(r"^(\s*fn \w+\(&mut self, )Self\);")   # `fn f(&mut self, Self);` -> `_: Self`
CODEC_CRATE = re.compile(r"^(\s*(?:pub )?use )codec::")   # the `codec` crate (tidb's), imported only; `codec` elsewhere is tikv_util's module
EXTERN_CRATE = re.compile(r"^\s*extern crate \w+;\s*$")
INNER_LINT = re.compile(r"^#!\[(deny|warn|allow)\(.*\)\]\s*$")   # a crate root's inner lint attribute, not ours
TESTS_MOD = re.compile(r"^pub mod tests \{\s*$")


# ---- the thiserror derive, expanded ----------------------------------------------------------------
# `#[derive(Error)]` cannot be supplied by a shim (a proc macro), so the seed expands it: for each
# derive site it reads the `#[error(..)]` / `#[from]` / `#[source]` attributes, removes them, and appends
# to the file the `Display`, `std::error::Error` and `From` impls the derive would have generated (the
# same format strings, the same sources, the same conversions). Counted under T9-derive.

def balanced(text, i, open_ch, close_ch):
    """index just past the bracket matching text[i] (== open_ch); skips string literals"""
    depth, j, n = 0, i, len(text)
    while j < n:
        c = text[j]
        if c == '"':
            j += 1
            while text[j] != '"':
                j += 2 if text[j] == "\\" else 1
        elif c == open_ch:
            depth += 1
        elif c == close_ch:
            depth -= 1
            if depth == 0:
                return j + 1
        j += 1
    raise ValueError("unbalanced")


def split_top(s, sep=","):
    parts, depth, cur, i = [], 0, "", 0
    while i < len(s):
        c = s[i]
        if c == '"':
            j = i + 1
            while s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            cur += s[i:j + 1]; i = j + 1; continue
        if c in "([{<":
            depth += 1
        elif c in ")]}>":
            depth -= 1
        if c == sep and depth == 0:
            parts.append(cur); cur = ""
        else:
            cur += c
        i += 1
    if cur.strip():
        parts.append(cur)
    return [p.strip() for p in parts if p.strip()]


def parse_fields(body):
    """body of `(..)` or `{..}`; returns [(name or None, type, from, source)] and the body with the
    field attributes removed"""
    fields, new = [], []
    for f in split_top(body):
        is_from, is_source = "#[from]" in f, "#[source]" in f
        g = f.replace("#[from]", "").replace("#[source]", "").strip()
        g = re.sub(r"^pub(\([a-z]+\))?\s+", "", g)
        if re.match(r"^\w+\s*:(?!:)", g):   # a named field (`name: Type`, not a path `io::Error`)
            nm, ty = g.split(":", 1)
            fields.append((nm.strip(), ty.strip(), is_from, is_source))
        else:
            fields.append((None, g, is_from, is_source))
        new.append(f.replace("#[from] ", "").replace("#[source] ", "").replace("#[from]", "").replace("#[source]", ""))
    return fields, ", ".join(new)


def fmt_call(err, fields, named):
    """the write! for one `#[error(..)]` payload over fields bound as their names / _0, _1"""
    if err.strip() == "transparent":
        return None
    parts = split_top(err)
    fmt, args = parts[0], parts[1:]
    if not named:
        fmt = re.sub(r"\{(\d+)", r"{_\1", fmt)
    args = [re.sub(r"(?<![\w)\]\"])\.(\w+)", r"\1", a) if named else re.sub(r"(?<![\w)\]\"])\.(\d+)", r"_\1", a) for a in args]
    return "write!(f, " + ", ".join([fmt] + args) + ")"


def expand_thiserror(text, counts):
    derive_rx = re.compile(r"#\[derive\(([^)]*)\)\]\s*\n")
    out_impls, pos, changed = [], 0, []
    while True:
        m = derive_rx.search(text, pos)
        if not m:
            break
        pos = m.end()
        items = [x.strip() for x in m.group(1).split(",")]
        if "Error" not in items and "thiserror::Error" not in items:
            continue
        # outer #[error(transparent)] on a struct; doc comments between the derive and the item are skipped
        i = m.end()
        outer_err = None
        while text.startswith("#[", i) or text.startswith("//", i):
            if text.startswith("//", i):
                i = text.index("\n", i) + 1
                continue
            j = balanced(text, i + 1, "[", "]")
            attr = text[i:j]
            if attr.startswith("#[error("):
                outer_err = attr[len("#[error("):-2]
                text = text[:i] + text[j:].lstrip("\n")   # dropped
                counts["#[error] attribute expanded"] = counts.get("#[error] attribute expanded", 0) + 1
                continue
            i = j
            while text[i] in " \n":
                i += 1
        hm = re.match(r"pub(?:\([a-z]+\))?\s+(enum|struct)\s+(\w+)(<[^>]*>)?\s*", text[i:])
        kind, name = hm.group(1), hm.group(2)
        k = i + hm.end()
        if kind == "struct":
            close = ")" if text[k] == "(" else "}"
            e = balanced(text, k, text[k], close)
            fields, newbody = parse_fields(text[k + 1:e - 1])
            if newbody != text[k + 1:e - 1]:
                counts["#[from]/#[source] dropped"] = counts.get("#[from]/#[source] dropped", 0) + sum(1 for f in fields if f[2] or f[3])
                text = text[:k + 1] + newbody + text[e - 1:]
            impl = []
            if outer_err is not None and outer_err.strip() == "transparent":
                impl.append(f"impl std::fmt::Display for {name} {{\n    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {{ std::fmt::Display::fmt(&self.0, f) }}\n}}")
                impl.append(f"impl std::error::Error for {name} {{\n    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {{ std::error::Error::source(&self.0) }}\n}}")
            else:
                raise ValueError("struct derive(Error) without transparent: " + name)
            for (fn_, ty, is_from, _) in fields:
                if is_from:
                    impl.append(f"impl From<{ty}> for {name} {{\n    fn from(source: {ty}) -> Self {{ {name}(source) }}\n}}")
            out_impls.append((name, impl))
            continue
        # enum
        e = balanced(text, k, "{", "}")
        body = text[k + 1:e - 1]
        variants, newbody, q = [], "", 0
        while q < len(body):
            # whitespace and comments
            if body[q] in " \n\t":
                newbody += body[q]; q += 1; continue
            if body.startswith("//", q):
                r = body.index("\n", q); newbody += body[q:r]; q = r; continue
            err = None
            while body.startswith("#[", q):
                r = balanced(body, q + 1, "[", "]")
                attr = body[q:r]
                if attr.startswith("#[error("):
                    err = attr[len("#[error("):-2]
                    counts["#[error] attribute expanded"] = counts.get("#[error] attribute expanded", 0) + 1
                    q = r
                    while body[q] in " \n\t":
                        q += 1
                    continue
                newbody += attr + "\n" + " " * 4; q = r
                while body[q] in " \n\t":
                    q += 1
            vm = re.match(r"(\w+)", body[q:])
            vname = vm.group(1); q += vm.end()
            while q < len(body) and body[q] == " ":
                q += 1
            fields, shape = [], "unit"
            if q < len(body) and body[q] in "({":
                close = ")" if body[q] == "(" else "}"
                r = balanced(body, q, body[q], close)
                fields, nb = parse_fields(body[q + 1:r - 1])
                n_dropped = sum(1 for f in fields if f[2] or f[3])
                if n_dropped:
                    counts["#[from]/#[source] dropped"] = counts.get("#[from]/#[source] dropped", 0) + n_dropped
                shape = "tuple" if close == ")" else "named"
                newbody += vname + (" " if close == "}" else "") + body[q] + (nb if n_dropped else body[q + 1:r - 1]) + close
                q = r
            else:
                newbody += vname
            variants.append((vname, shape, fields, err))
            # trailing comma
            while q < len(body) and body[q] in " \t":
                q += 1
            if q < len(body) and body[q] == ",":
                newbody += ","; q += 1
        text = text[:k + 1] + newbody + text[e - 1:]
        # Display
        arms = []
        for (vname, shape, fields, err) in variants:
            if shape == "unit":
                pat, named = f"{name}::{vname}", True
            elif shape == "tuple":
                pat, named = f"{name}::{vname}(" + ", ".join(f"_{ix}" for ix in range(len(fields))) + ")", False
            else:
                pat, named = f"{name}::{vname} {{ " + ", ".join(f[0] for f in fields) + " }", True
            if err is None:
                raise ValueError(f"{name}::{vname} has no #[error]")
            call = fmt_call(err, fields, named)
            if call is None:   # transparent variant
                call = "std::fmt::Display::fmt(" + (fields[0][0] if named else "_0") + ", f)"
            arms.append(f"            {pat} => {call},")
        impl = [f"#[allow(unused_variables)]\nimpl std::fmt::Display for {name} {{\n    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {{\n        match self {{\n" + "\n".join(arms) + "\n        }\n    }\n}"]
        # source()
        sarms = []
        for (vname, shape, fields, err) in variants:
            for ix, (fn_, ty, is_from, is_source) in enumerate(fields):
                if is_from or is_source or fn_ == "source":
                    if shape == "tuple":
                        pat = f"{name}::{vname}(" + ", ".join("source" if jx == ix else "_" for jx in range(len(fields))) + ")"
                    else:
                        pat = f"{name}::{vname} {{ {fn_}: source, .. }}"
                    # thiserror's AsDynError: a boxed trait object is dereferenced, a sized error is borrowed
                    sarms.append(f"            {pat} => Some(" + ("&**source" if ty.startswith("Box<dyn") else "source") + "),")
        impl.append(f"impl std::error::Error for {name} {{\n    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {{\n        match self {{\n" + "\n".join(sarms) + "\n            _ => None,\n        }\n    }\n}")
        # From
        for (vname, shape, fields, err) in variants:
            if len(fields) == 1 and fields[0][2]:
                fn_, ty = fields[0][0], fields[0][1]
                ctor = f"{name}::{vname}(source)" if shape == "tuple" else f"{name}::{vname} {{ {fn_}: source }}"
                impl.append(f"impl From<{ty}> for {name} {{\n    fn from(source: {ty}) -> Self {{ {ctor} }}\n}}")
        out_impls.append((name, impl))
    if not out_impls:
        return text, ""
    counts["thiserror derive expanded"] = len(out_impls)
    gen = "\n// [port, T9-derive] The `thiserror::Error` derives of this file, expanded by scripts/port_seed_tikv.py from the\n// dropped `#[error(..)]`, `#[from]` and `#[source]` attributes: the same messages, sources and conversions.\n"
    for name, impl in out_impls:
        gen += "\n" + "\n".join(impl) + "\n"
    return text, gen


def exclude_commands(text, counts):
    """the excluded commands' traces in the hub files, each dropped and counted (see EXCLUDED_COMMANDS)"""
    n = len(DROP_PUB_USE.findall(text))
    if n:
        text = DROP_PUB_USE.sub("", text); counts["excluded command: re-export dropped"] = n
    n = len(DROP_VARIANT.findall(text))
    if n:
        text = DROP_VARIANT.sub("", text); counts["excluded command: Command variant dropped"] = n
    n = len(DROP_ARM.findall(text))
    if n:
        text = DROP_ARM.sub("", text); counts["excluded command: dispatch arm dropped"] = n
    k = 0
    while True:
        m = DROP_FROM_REQ.search(text)
        if not m:
            break
        e = balanced(text, text.index("{", m.start()), "{", "}")
        while e < len(text) and text[e] == "\n":
            e += 1
        text = text[:m.start()] + text[e:]
        k += 1
    if k:
        counts["excluded command: request conversion dropped"] = k
    n = len(RESOLVE_LOCK_CONST.findall(text)) if "resolve_lock" in EXCLUDED_COMMANDS else 0  # [T1b] the constant is ported
    if n:
        text = RESOLVE_LOCK_CONST.sub("commands::Command", text); counts["excluded command: constant re-export dropped"] = n
    return text


# ---- item subsets ([T2-3]) ------------------------------------------------------------------------------
# A file of which the port carries a subset of the items, verbatim: the items named are kept (for an `impl`,
# the members named), the others dropped and counted; a stubbed member keeps its signature and gets an
# `unreachable!` body (the gate excludes the path). `use` items are kept, less the members named in `drop_use`
# (items the port has no counterpart of).
ITEM_SUBSETS = {
    "src/storage/txn/scheduler.rs": dict(
        why="the synchronous parts around the latches; the worker pool, `execute`, `process`, the async write and the pessimistic-lock paths are the host's steps (roadmap §3.6 (a), §5 T2-3)",
        keep_items={"TASKS_SLOTS_NUM", "DEFAULT_EXECUTION_DURATION_LIMIT", "LAST_CHANGE_TS", "SVec", "CmdTimer", "Drop for CmdTimer",
                    "IN_MEMORY_PESSIMISTIC_LOCK", "PessimisticLockMode",  # [PL-8] (the file is frozen: carried by hand)
                    "TaskContext", "SchedulerTaskCallback", "From for SchedulerTaskCallback", "TxnSchedulerInner", "id_index",
                    "TxnScheduler", "Send for TxnScheduler", "SchedulerDetails"},
        keep_members={
            "TaskContext": {"new", "on_schedule", "try_own"},
            "SchedulerTaskCallback": {"execute", "unwrap_normal_request_callback"},
            "TxnSchedulerInner": {"gen_id", "get_task_slot", "new_task_context", "dequeue_task_context", "try_own_and_take_cb",
                                  "take_task_cb", "store_lock_changes", "acquire_lock_on_wakeup"},
            "TxnScheduler": {"release_latches", "schedule_command", "fail_fast_or_check_deadline", "try_to_wake_up", "get_sched_pool",
                             "finish_with_err", "on_read_finished", "on_write_finished", "gen_latches_for_lock_wait_entries",
                             "on_acquired_locks_finished", "is_undetermined_error", "early_response", "check_task_deadline_exceeded",
                             "put_back_lock_wait_entries", "get_txn_status_cache"},
        },
        stub_members={"TxnScheduler": {"schedule_awakened_pessimistic_locks": "the pessimistic path (`woken_up_resumable_lock_requests` is empty under the gate)"}},
        drop_use=["DynamicConfigs", "config::Config", "get_causal_ts", "get_raw_key_guard", "FlowStatsReporter", "SnapContext",
                  "LockWaitContext", "smallvec", "WriteEvent"],
    ),
    "src/storage/txn/task.rs": dict(
        why="the task as the scheduler's sync parts see it; `allocate` (the memory quota) is the host's",
        keep_items={"Task"},
        keep_members={"Task": {"force_create", "cid", "tracker_token", "cmd", "cmd_mut", "extra_op", "set_extra_op", "process_write", "process_read"}},
        stub_members={},
        drop_use=["MemoryQuotaExceeded"],
    ),
}
ITEM_HEAD = re.compile(r"(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?(?:async\s+)?(?:const\s+)?(?:default\s+)?(struct|enum|fn|const|static|type|trait|mod|impl|use|macro_rules!)\b")


def skip_ws_comments_attrs(text, j):
    n = len(text)
    while j < n:
        if text[j] in " \t\n":
            j += 1
        elif text.startswith("//", j):
            k = text.find("\n", j); j = n if k < 0 else k + 1
        elif text.startswith("#[", j) or text.startswith("#![", j):
            j = balanced(text, text.index("[", j), "[", "]")
        else:
            break
    return j


def item_end(text, j, kind):
    """index just past the item whose head starts at j: its body's closing brace, or its `;`"""
    n, k, depth = len(text), j, 0
    while k < n:
        c = text[k]
        if c == '"':
            k += 1
            while text[k] != '"':
                k += 2 if text[k] == "\\" else 1
            k += 1; continue
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
        elif c == "{" and depth == 0:
            if kind == "use":
                depth += 1; k += 1; continue
            e = balanced(text, k, "{", "}")
            return e + 1 if e < n and text[e] == "\n" else e
        elif c == "}" and depth > 0 and kind == "use":
            depth -= 1
        elif c == ";" and depth == 0:
            return k + 2 if k + 1 < n and text[k + 1] == "\n" else k + 1
        k += 1
    return n


def item_name(text, j, kind):
    if kind == "impl":
        h = text[j:text.index("{", j)]
        prev = None
        while prev != h:
            prev, h = h, re.sub(r"<[^<>]*>", "", h)
        h = " ".join(h.split())
        h = re.sub(r"^(pub(\([^)]*\))? )?(unsafe )?impl ", "", h)
        return h.strip()
    if kind == "use":
        return "use"
    m = re.search(r"\b" + re.escape(kind) + r"\s*!?\s*(\w+)", text[j:])
    return m.group(1) if m else "?"


def scan_items(text):
    """the top-level items of `text`: (start, end, kind, name), attributes and comments attached to the item after them"""
    items, i, n = [], 0, len(text)
    while i < n:
        start = i
        j = skip_ws_comments_attrs(text, i)
        if j >= n:
            items.append((start, n, "tail", "")); break
        m = ITEM_HEAD.match(text, j)
        if not m:
            raise ValueError("unrecognised item at: " + text[j:j + 80].replace("\n", "\\n"))
        kind = m.group(1)
        e = item_end(text, j, kind)
        items.append((start, e, kind, item_name(text, j, kind)))
        i = e
    return items


def subset_items(text, cfg, counts):
    """keep the items of cfg (ITEM_SUBSETS), drop the rest, stub the members named; count every dropped line"""
    out, dropped, stubbed = [], [], []
    for (s0, e0, kind, name) in scan_items(text):
        chunk = text[s0:e0]
        if kind == "tail" or kind == "use":
            for nm in cfg["drop_use"]:
                if kind != "use":
                    continue
                own = re.compile(r"(?m)^[ \t]*" + re.escape(nm) + r",[ \t]*\n")
                inl = re.compile(r"(?<![\w:])" + re.escape(nm) + r",[ \t]*")
                last = re.compile(r",[ \t]*" + re.escape(nm) + r"(?=\s*\})")   # the last member of a group
                for rx in (own, inl, last):
                    if rx.search(chunk):
                        chunk = rx.sub("", chunk, 1); counts["import member dropped (no counterpart in the port)"] = counts.get("import member dropped (no counterpart in the port)", 0) + 1
                        break
            out.append(chunk); continue
        if name == "tests" and kind == "mod":
            dropped.append(("mod tests", chunk.count("\n"))); continue
        if name not in cfg["keep_items"]:
            dropped.append((kind + " " + name, chunk.count("\n"))); continue
        if kind == "impl" and name in cfg["keep_members"]:
            keep, stubs = cfg["keep_members"][name], cfg["stub_members"].get(name, {})
            b = text.index("{", s0 + (len(chunk) - len(chunk.lstrip())))
            # the impl head up to and including its opening brace; its members; its closing brace
            bo = chunk.index("{", chunk.index("impl"))
            body = chunk[bo + 1:chunk.rindex("}")]
            new_body = []
            for (ms, me, mk, mn) in scan_items(body):
                mchunk = body[ms:me]
                if mk == "tail":
                    new_body.append(mchunk); continue
                if mn in keep:
                    new_body.append(mchunk)
                elif mn in stubs:
                    hb = mchunk.index("{", mchunk.index("fn " + mn))
                    sig = mchunk[:hb].rstrip()
                    new_body.append(sig + " {\n        // [port, T2, T9-stub] " + stubs[mn] + "\n        unreachable!(\"outside the gate: " + stubs[mn].split(" (")[0] + "\")\n    }\n")
                    stubbed.append((name + "::" + mn, mchunk.count("\n")))
                else:
                    dropped.append((name + "::" + mn, mchunk.count("\n")))
            out.append(chunk[:bo + 1] + "".join(new_body) + "}\n")
        else:
            out.append(chunk)
    counts["items dropped (the host's steps)"] = sum(1 for _ in dropped)
    counts["lines of dropped items"] = sum(n for _, n in dropped)
    if stubbed:
        counts["members stubbed (outside the gate)"] = len(stubbed)
        counts["lines of stubbed bodies"] = sum(n for _, n in stubbed)
    note = ("// [port, T2, T9-exclude] An item subset of the original (scripts/port_seed_tikv.py ITEM_SUBSETS): " + cfg["why"] + ".\n"
            "// Not carried (" + str(len(dropped)) + " items, " + str(sum(n for _, n in dropped)) + " lines): " + ", ".join(nm for nm, _ in dropped) + ".\n")
    if stubbed:
        note += "// Stubbed (signature kept, `unreachable!` body): " + ", ".join(nm for nm, _ in stubbed) + ".\n"
    return note + "\n" + "".join(out)


def header(orig, crate="tikv"):
    if crate == "farmhash":
        return (f"//! The `farmhash` crate 1.1.5 (crates.io), `src/{orig}`, carried verbatim as a shim (T9-import): the hash of\n"
                f"//! `Key::gen_hash`. Seeded by scripts/port_seed_tikv.py (edition-2015 `use` paths rewritten only).\n\n")
    if crate == "fxhash":
        return (f"//! The `fxhash` crate 0.2.1 (crates.io), `{orig}`, carried verbatim as a shim (T9-import): the slot hash of the\n"
                f"//! txn status cache. Seeded by scripts/port_seed_tikv.py (`extern crate` dropped only).\n\n")
    return (f"//! Port of TiKV `{orig}` (pinned: third_party/tikv.lock, v8.5.8).\n"
            f"//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror\n"
            f"//! derive and the declarations of unported modules only); every further edit is logged in\n"
            f"//! docs/ghost-log/tikv/port-audit.md.\n\n")


def strip_derives(line, counts):
    m = DERIVE.search(line)
    if not m:
        return line
    items = [x.strip() for x in m.group(1).split(",") if x.strip()]
    kept = [x for x in items if x not in DROP_DERIVES]
    if len(kept) == len(items):
        return line
    counts["proc-macro derive dropped"] = counts.get("proc-macro derive dropped", 0) + 1
    if kept:
        return line[:m.start()] + "#[derive(" + ", ".join(kept) + ")]" + line[m.end():]
    return line[:m.start()] + line[m.end():]


# Files that have entered `verus!` (T-slice): they carry hand edits recorded in the ledger and are no longer
# re-seeded. `--force` skips them; `--force-frozen` overwrites them (and loses the edits).
FROZEN = {
    "txn_types/timestamp.rs", "txn_types/types.rs", "txn_types/write.rs", "txn_types/lock.rs",
    "storage/txn/actions/common.rs", "storage/kv/cursor.rs", "txn_types/mod.rs", "storage/mvcc/txn.rs",
    "storage/mvcc/mod.rs", "storage/txn/mod.rs", "storage/errors.rs", "storage/mvcc/reader/mod.rs",
    "storage/mvcc/reader/reader.rs", "storage/txn/actions/commit.rs",
    "storage/txn/commands/commit.rs", "storage/txn/commands/mod.rs", "storage/txn/commands/macros.rs", "storage/types.rs",
    "storage/txn/actions/prewrite.rs", "storage/txn/actions/check_data_constraint.rs", "storage/txn/actions/common.rs",
    "storage/txn/sched_pool.rs", "storage/txn/commands/prewrite.rs", "storage/mvcc/reader/scanner.rs",
    "storage/mvcc/reader/point_getter.rs",
    # [T2-3] the scheduler's subset carries hand edits (the hooks and the constructor; re-apply them after a re-seed)
    "storage/txn/scheduler.rs", "storage/txn/task.rs",
}


def seed(entry, force):
    orig, dest, crate = entry
    if dest in FROZEN and "--force-frozen" not in sys.argv:
        print(f"{orig}: frozen (hand edits since T-slice), skipped")
        return
    root = ROOTS.get(crate, ORIG)
    if root is None:
        print(f"{orig}: the {crate} crate's source is not on this machine (cargo registry), skipped")
        return
    src = os.path.join(root, orig)
    dst = os.path.join(PORT, dest)
    if os.path.exists(dst) and not force:
        print(f"{orig}: exists, skipped (use --force)")
        return
    counts, out, pending_use, in_std_group = {}, [], [], False
    text = open(src).read()
    n_multi = len(MULTILINE_DERIVE.findall(text))
    if n_multi:
        text = MULTILINE_DERIVE.sub(lambda m: "#[derive(" + " ".join(m.group(1).split()) + ")]", text)
        counts["multi-line derive joined"] = n_multi
    rules = rules_for(crate)
    n_mem = len(DROP_USE_MEMBER.findall(text))
    if n_mem:
        text = DROP_USE_MEMBER.sub("", text)
        counts["unported module's re-export dropped"] = n_mem
    if crate == "tikv" and orig.startswith("src/storage/txn/"):
        text = exclude_commands(text, counts)
        n = len(EXCLUDED_ITEM.findall(text))
        if n:
            text = EXCLUDED_ITEM.sub("", text); counts["unported module's re-export dropped"] = counts.get("unported module's re-export dropped", 0) + n
    if orig in ITEM_SUBSETS:
        text = subset_items(text, ITEM_SUBSETS[orig], counts)
    if orig in SUBSET_MODS:
        mod, items = SUBSET_MODS[orig]
        text = text.replace("pub use self::{\n", "pub use self::{\n    " + mod + "::{" + ", ".join(items) + "}, // [port, T9-subset] the items carried of a module replaced by a subset\n", 1)
        counts["subset module's re-export"] = 1
    text, n_exp = expand_thiserror(text, counts)
    for line in text.splitlines(keepends=True):
        if DROP_ATTR.match(line):
            counts["#[error] attribute dropped"] = counts.get("#[error] attribute dropped", 0) + 1
            continue
        if INNER_LINT.match(line) and crate in ("fxhash", "farmhash", "codec"):
            counts["crate-root lint attribute dropped"] = counts.get("crate-root lint attribute dropped", 0) + 1
            out.append("// [port, T9-import] " + line.strip() + "\n")
            continue
        if EXTERN_CRATE.match(line):
            counts["extern crate declaration dropped"] = counts.get("extern crate declaration dropped", 0) + 1
            while out and re.match(r"^\s*#\[(cfg|allow)\(.*\)\]\s*$", out[-1]):
                out[-1] = "// [port, T9-import] " + out[-1].strip() + "\n"   # its attribute goes with it
            out.append("// [port, T9-import] " + line.strip() + "  (the port links no crates)\n")
            continue
        if THISERROR_USE.match(line):
            counts["thiserror derive import dropped"] = counts.get("thiserror derive import dropped", 0) + 1
            out.append("// [port, T9-derive] " + line.strip() + "  (the derive is expanded at the end of this file)\n")
            continue
        if TESTS_REEXPORT.match(line):
            counts["tests re-export cfg-gated"] = counts.get("tests re-export cfg-gated", 0) + 1
            out.append("#[cfg(test)] // [port, T9-cfg]\n")
            out.append(line)
            continue
        if FAIL_USE.match(line):
            counts["fail_point import dropped (the macro is textual here)"] = 1
            out.append("// [port, T9-import] " + line.strip() + "  (the shim macro is in textual scope)\n")
            continue
        if PUB_MOD_TESTS_FILE.match(line) and crate == "tikv":
            counts["tests module cfg-gated"] = counts.get("tests module cfg-gated", 0) + 1
            out.append("#[cfg(test)] // [port, T9-cfg] TiKV's shared test helpers; not carried\n")
            out.append(line)
            continue
        if INTRINSIC_UNLIKELY.match(line):
            counts["std::intrinsics likely/unlikely -> shim"] = 1
            im = INTRINSIC_UNLIKELY.match(line)
            if im.group(1).startswith("use"):
                out.append("use crate::ports::tikv::shims::" + im.group(2) + "; // [port, T9-import] the branch hints, without `core_intrinsics`\n")
            else:   # a member of a `use std::{..}` group: dropped there, imported on its own line after the group
                pending_use.append("use crate::ports::tikv::shims::" + im.group(2) + "; // [port, T9-import] the branch hints, without `core_intrinsics`\n")
            continue
        if pending_use and line.startswith("};"):
            out.append(line)
            out.extend(pending_use)
            pending_use, in_std_group = [], False
            continue
        if crate in ("farmhash", "fxhash") and FARMHASH_USE.match(line):
            counts["edition-2015 use path"] = counts.get("edition-2015 use path", 0) + 1
            line = "use " + ("self::" if orig == "src/lib.rs" else "super::") + line[4:]
        if crate == "fxhash" and ANON_PARAM.match(line):
            counts["edition-2015 anonymous parameter"] = counts.get("edition-2015 anonymous parameter", 0) + 1
            line = ANON_PARAM.sub(r"\1_: Self);", line)
        if crate in ("farmhash", "fxhash") and RANGE_2015.search(line):
            counts["edition-2015 range pattern"] = counts.get("edition-2015 range pattern", 0) + 1
            line = RANGE_2015.sub(r"\1..=\2", line)
        if TESTS_MOD.match(line) and crate == "tikv":
            counts["tests module cfg-gated"] = counts.get("tests module cfg-gated", 0) + 1
            out.append("#[cfg(test)] // [port, T9-cfg] TiKV exposes its mvcc test helpers to other crates; here they compile only as tests\n")
            out.append(line)
            continue
        if CODEC_CRATE.match(line):
            counts["codec crate -> shim"] = counts.get("codec crate -> shim", 0) + 1
            line = CODEC_CRATE.sub(lambda m: m.group(1) + SHIMS + "::codec::", line)
        if STD_GROUP_OPEN.match(line):
            in_std_group = True
        if in_std_group:
            out.append(line)
            if line.startswith("};"):
                in_std_group = False
            continue
        if DROP_MODS.match(line) and orig in SUBSET_MODS and DROP_MODS.match(line).group(3) == SUBSET_MODS[orig][0]:
            counts["subset module declared"] = 1
            out.append(line.rstrip("\n") + "  // [port, T9-subset] a hand-written subset of the module\n")
            continue
        if DROP_MODS.match(line):
            counts["unported module declaration dropped"] = counts.get("unported module declaration dropped", 0) + 1
            out.append("// [port, T9-mod] " + line.strip() + "  (not ported; its items come from the shims)\n")
            continue
        new = strip_derives(line, counts)
        for rx, rep, tag in rules:
            n = len(rx.findall(new))
            if n:
                new = rx.sub(rep, new)
                counts[tag] = counts.get(tag, 0) + n
        out.append(new)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    with open(dst, "w") as f:
        f.write(header(orig, crate))
        f.writelines(out)
        if n_exp:
            for rx, rep, tag in rules:   # the expansion names the same crates the attributes did
                n_exp = rx.sub(rep, n_exp)
            f.write(n_exp)
    total = sum(counts.values())
    detail = ", ".join(f"{k}: {v}" for k, v in sorted(counts.items()))
    print(f"{orig} -> {dest}: {len(out)} lines, {total} rewrites ({detail})")


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    force = "--force" in sys.argv
    todo = FILES if not args else [e for e in FILES if e[0] in args or e[1] in args]
    for e in todo:
        seed(e, force)
