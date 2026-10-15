#!/usr/bin/env python3
"""Build the pinned upstream crate or its auditable private correctness fork.

[K5] --fork DIR builds the witness crate from DIR's kad crate instead, into target/integration-port: DIR is a
rust-libp2p tree, the fork made by fork/make_fork.sh (whose kad crate is the verified port) or an exported upstream
revision or release.

All generated copies stay under target/. Access-only adapters are appended;
--corrected additionally applies the tracked private-fork patch before adapters.
"""
import os, json
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
UPSTREAM = ROOT / "third_party/rust-libp2p"
FORK = Path(sys.argv[sys.argv.index("--fork") + 1]).resolve() if "--fork" in sys.argv else None
if FORK:
    UPSTREAM = FORK
OUT = HERE.parent / ("target/integration-port" if FORK else "target/integration-fixed" if "--corrected" in sys.argv else "target/integration")


def value(obj):
    if isinstance(obj, dict):
        return "{ " + ", ".join(f"{json.dumps(k)} = {value(v)}" for k, v in obj.items()) + " }"
    return json.dumps(obj)


def main():
    if sys.argv[1:] not in ([], ["--corrected"]) and not (len(sys.argv) == 3 and sys.argv[1] == "--fork"):
        raise SystemExit("usage: prepare.py [--corrected | --fork DIR]")
    corrected = sys.argv[1:] == ["--corrected"]
    lock = dict(line.split("=", 1) for line in (ROOT / "third_party/libp2p-kad.lock").read_text().splitlines())
    if FORK:
        head = "fork:" + str(FORK)  # [K5] a generated tree, not a checkout
    else:
        head = subprocess.check_output(["git", "-C", str(UPSTREAM), "rev-parse", "HEAD"], text=True).strip()
        if head != lock["commit"]:
            raise SystemExit("upstream revision differs from pin")
        subprocess.run(["git", "-C", str(UPSTREAM), "diff", "--exit-code", head, "--"], check=True)
    src = UPSTREAM / "protocols/kad/src"
    OUT.mkdir(parents=True, exist_ok=True)
    shutil.copytree(src, OUT / "src", dirs_exist_ok=True)
    if corrected:
        corrected_lock = dict(line.split("=", 1) for line in (ROOT / "third_party/libp2p-kad-corrected.lock").read_text().splitlines())
        patch = ROOT / "third_party" / corrected_lock["patch"]
        if corrected_lock["base_commit"] != head or hashlib.sha256(patch.read_bytes()).hexdigest() != corrected_lock["patch_sha256"]:
            raise SystemExit("corrected source provenance mismatch")
        subprocess.run(["git", "apply", "--unsafe-paths", f"--directory={OUT}", str(patch)], check=True, cwd=ROOT)
    workspace = tomllib.loads((UPSTREAM / "Cargo.toml").read_text())["workspace"]
    package = tomllib.loads((UPSTREAM / "protocols/kad/Cargo.toml").read_text())
    def dependencies(section):
        deps = {}
        for name, original in package.get(section, {}).items():
            entry = original.copy() if isinstance(original, dict) else {"version": original}
            base_dir = UPSTREAM / "protocols/kad"
            if entry.pop("workspace", False):
                base = workspace["dependencies"][name]
                base = base.copy() if isinstance(base, dict) else {"version": base}
                if "features" in entry:
                    entry["features"] = base.get("features", []) + entry["features"]
                base.update(entry)
                entry = base
                base_dir = UPSTREAM
            if "path" in entry:
                entry["path"] = str((base_dir / entry["path"]).resolve())
            deps[name] = entry
        return "\n".join(f"{name} = {value(dep)}" for name, dep in deps.items())

    manifest = ('[package]\nname = "kad-integration-witness"\nversion = "0.0.0"\n'
                'edition = "2024"\npublish = false\n\n[workspace]\n\n[features]\nserde = ["dep:serde", "bytes/serde"]\n')
    for section in ("dependencies", "dev-dependencies"):
        manifest += f"\n[{section}]\n" + dependencies(section) + "\n"
    manifest += '\n\n[patch.crates-io]\nlibp2p-identity = { path = ' + value(str(UPSTREAM / "identity")) + ' }\n'
    (OUT / "Cargo.toml").write_text(manifest)
    dependency_lock = HERE / "Cargo.lock"
    if dependency_lock.exists() and not FORK:
        shutil.copyfile(dependency_lock, OUT / "Cargo.lock")
    with (OUT / "src/handler.rs").open("a") as file:
        file.write('\n// Access-only adapter; upstream process_kad_response is unchanged.\n'
                   'pub(crate) fn refinement_response(response: KadResponseMsg, id: crate::RefinementRequestId) -> HandlerEvent {\n'
                   '    process_kad_response(response, id)\n}\n')
    for source, adapter in [
        ("kbucket.rs", "routing_source.rs"),
        ("kbucket/bucket.rs", "routing_bucket_source.rs"),
        ("addresses.rs", "routing_addresses_source.rs"),
        ("protocol.rs", "records_protocol.rs"),
        ("jobs.rs", "records_jobs.rs"),
        ("handler.rs", "records_handler.rs"),
        ("behaviour.rs", "records_behaviour.rs"),
        ("behaviour.rs", "expiry_source.rs"),
        ("query/peers/fixed.rs", "fixed_source.rs"),
        ("query/peers/closest/disjoint.rs", "disjoint_source.rs"),
    ]:
        text = (HERE / adapter).read_text()
        if FORK and adapter == "fixed_source.rs" and "gmembers" in (src / "query/peers/fixed.rs").read_text():
            # [K5] the port's `FixedPeersIter` carries a ghost field (zero-sized under plain cargo)
            text = text.replace("            iter: iter.iter.clone(),\n", "            iter: iter.iter.clone(),\n            gmembers: vstd::prelude::Ghost::assume_new(),\n", 1)
        if FORK and adapter == "disjoint_source.rs" and "IterOrderK3" in (src / "query/peers/closest/disjoint.rs").read_text():
            # [K7-2] the port's `iter_order` is wrapped (`IterOrderK3`, T3): the adapter copies the wrapped cycle
            text = text.replace("iter.iter_order.clone()", "IterOrderK3(iter.iter_order.0.clone())")
            text = text.replace("IterOrderK3(iter.iter_order.0.clone()).next()", "iter.iter_order.0.clone().next()")
        if FORK and adapter == "disjoint_source.rs" and "glearned" in (src / "query/peers/closest/disjoint.rs").read_text():
            # [fixes, KAD-10] the fixed port's disjoint iterator carries a ghost field (zero-sized under plain cargo)
            text = text.replace("        let result_copy = ClosestDisjointPeersIter {\n            target: iter.target,\n",
                                "        let result_copy = ClosestDisjointPeersIter {\n            target: iter.target,\n"
                                "            glearned: vstd::prelude::Ghost::assume_new(),\n", 1)
        with (OUT / "src" / source).open("a") as file:
            file.write("\n" + text)
    with (OUT / "src/query/peers/closest.rs").open("a") as file:
        file.write("\n" + (HERE / "lifecycle_upstream.rs").read_text())
    with (OUT / "src/query.rs").open("a") as file:
        file.write('\npub(crate) fn refinement_trace(line: &str) -> String { peers::closest::refinement_trace(line) }\n'
                   'pub(crate) fn refinement_fixed_trace(line: &str) -> String { peers::fixed::refinement_fixed_trace(line) }\n'
                   'pub(crate) fn refinement_disjoint_trace(line: &str) -> String { peers::closest::disjoint::refinement_disjoint_trace(line) }\n')
    # [fixes, KAD-02] a fixed port's handler carries the query's phase too, as the first cut's corrected source does
    phased = corrected or (FORK and "QueryPhaseId" in (src / "query.rs").read_text())
    token_type = "crate::query::QueryPhaseId" if phased else "crate::QueryId"
    token_expr = "self.queries.get(&id).unwrap().request_id()" if phased else "id"
    with (OUT / "src/behaviour.rs").open("a") as file:
        file.write('\nimpl<TStore: RecordStore> Behaviour<TStore> {\n'
                   '    pub(crate) fn refinement_request_id(&self, id: QueryId) -> crate::RefinementRequestId {\n'
                   f'        {token_expr}\n    }}\n}}\n')
    with (OUT / "src/lib.rs").open("a") as file:
        file.write(f'\n#[path = {value(str(HERE / "rpc.rs"))}]\nmod refinement_rpc;\n'
                   f'#[path = {value(str(HERE / "fixture.rs"))}]\nmod refinement_data;\n'
                   f'#[path = {value(str(HERE / "records_witness.rs"))}]\nmod refinement_records;\n'
                   'pub(crate) use refinement_data::fixture as refinement_fixture;\n'
                   f'pub(crate) type RefinementRequestId = {token_type};\n'
                   f'pub const REFINEMENT_CORRECTED: bool = {str(corrected).lower()};\n'
                   'pub fn refinement_rpc_witness() { refinement_rpc::run(); }\n'
                   'pub fn refinement_routing_witness() { kbucket::refinement_routing_witness(); addresses::refinement_addresses_witness(); }\n'
                   'pub fn refinement_routing_trace(line: &str) -> String { kbucket::refinement_routing_trace(line) }\n'
                   'pub fn refinement_geometry_trace(line: &str) -> String { kbucket::refinement_geometry_trace(line) }\n'
                   'pub fn refinement_records_witness() { refinement_records::run(); }\n'
                   'pub fn refinement_expiry_trace(line: &str) -> String { behaviour::refinement_expiry_trace(line) }\n'
                   'pub fn refinement_trace(line: &str) -> String { query::refinement_trace(line) }\n'
                   'pub fn refinement_fixed_trace(line: &str) -> String { query::refinement_fixed_trace(line) }\n'
                   'pub fn refinement_disjoint_trace(line: &str) -> String { query::refinement_disjoint_trace(line) }\n'
                   'pub fn refinement_distances() -> String { refinement_data::distances() }\n')
    if os.environ.get("KAD_WITNESS_OBSERVE"):
        # [fixes] a fixed port changes outcomes the witnesses assert (the original's, or the first cut's correction's):
        # each such assertion prints `OBSERVE file:line` instead of panicking, so every witness line still runs
        import re
        lib = OUT / "src/lib.rs"
        for name in ["rpc.rs", "records_witness.rs"]:
            (OUT / "src" / ("observe_" + name)).write_text((HERE / name).read_text())
            text = lib.read_text().replace(value(str(HERE / name)), value(str(OUT / "src" / ("observe_" + name))))
            lib.write_text(text)
        for f in (OUT / "src").rglob("*.rs"):
            lines = f.read_text().split("\n")
            changed = False
            for i, l in enumerate(lines):
                if "REFINEMENT_CORRECTED" in l and ("assert_eq!(" in l or "assert!(" in l):
                    lines[i] = l.replace("assert_eq!(", "kad_observe_eq!(").replace("assert!(", "kad_observe!(")
                    changed = True
            if changed:
                f.write_text("\n".join(lines))
        lines = lib.read_text().split("\n")
        k = 0
        while k < len(lines) and (lines[k].startswith("#!") or lines[k].startswith("//") or not lines[k].strip()):
            k += 1  # after the crate's inner attributes and comments, before its first module (textual macro scope)
        text = ["\n".join(lines[:k]), "\n".join(lines[k:])]
        macros = ('macro_rules! kad_observe_eq { ($a:expr, $b:expr $(,)?) => { if ($a) != ($b) { '
                  'println!("OBSERVE {}:{} differs from the witnessed outcome", file!(), line!()); } }; }\n'
                  'macro_rules! kad_observe { ($c:expr $(,)?) => { if !($c) { '
                  'println!("OBSERVE {}:{} differs from the witnessed outcome", file!(), line!()); } }; }\n')
        lib.write_text(text[0] + "\n" + macros + text[1])
    (OUT / "src/main.rs").write_text((HERE / "main.rs").read_text())
    print(f"integration witness source: {head}; corrected={corrected}")


if __name__ == "__main__":
    main()
