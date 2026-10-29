# Locality metrics

Measures how much a proof goal depends on beyond the code it is about. Written on 2026-10-12 for the
raft-rs roadmap's A14 (`docs/ghost-log/raftrs/roadmap.md` §3), which records the baseline numbers.

A *goal* is a verified exec function (not `external_body`, with a body) of a chosen set of modules; the
summaries count the goals that have a contract. All references are read from Verus's VIR, so they are
resolved by the compiler, not guessed from text. Only crate definitions count (vstd, core, alloc and std
are left out); datatypes and broadcast groups are not counted.

| Metric | What it counts |
|---|---|
| M1-full | Definitions reachable from the goal's requires/ensures, unfolding spec-function bodies (opaque or not): what one has to read to understand the goal |
| M1-visible | The same, but opaque spec functions are not unfolded: what the statement exposes |
| M2-direct | Definitions the goal's contract and body name |
| M2-closure | M2-direct, closed under spec bodies and the contracts (not bodies) of called functions and lemmas |
| M3 static | For each definition, how many goals have it in their M1 closure |
| M3 history | For each commit touching a port directory, the functions whose lines changed (`hist.py`) |

A change that only adds opacity moves M1-visible but not M1-full, so both are reported.

Two more scripts split the implementation-side refinement proof of raft-rs into templated work, representation
and reasoning about the code (A14's baseline):

| Script | What it splits |
|---|---|
| `glue_families.py funcs.json` | The coupling layer (`coupling`, `certs`, `outputs`, `alpha`, `surface/` (A16; `rankidx` before it)), by the role of each function: ghost operations, action lemmas, views, gate and other predicates, and the remaining lemmas by name family (bookkeeping, view algebra, protocol reasoning, batching decomposition) |
| `protocol_level.py funcs.json metrics.json` | The 125 protocol-level contracts of the port (a contract whose M1 closure touches the log or the glue, generated writers left out) and the inner ones outside `raw_node.rs`: median M1-full, M1-visible, M2, and the spec and log definitions visible behind a contract. A14's L numbers |
| `port_refinement_lines.py funcs.json` | The ghost lines added to the port modules (diff-2): refinement-related or ordinary verification, by the definitions each line names; the refinement lines then by role (recording, contract, proof) and how many of them are boilerplate. Run it from the repository root, on the commit the VIR was taken from |
| `audit_surface.py funcs.json raft-rs\|kad\|timely [--check INDEX]` | The audit surface of a case (A16): the visible closure of the final theorem, the port's `inv` and the bridge (spec functions unfolded, opaque library predicates stopped at), each definition placed by module and a name table into views / scope / coupling / bindings / structural / instance / library / spec, plus the port's `external_body` contracts as `trusted`; written as `docs/ghost-log/<case>/audit-surface.md`. `--check` fails when a category's lines exceed the checked-in index. `audit_surface_check.sh <verus> <outdir>` runs the dump, the parse and the three checks (the rolling CI job) |

All rely on name families and are approximate; read their numbers as a split, not an exact census.

## Running

```bash
# 1. VIR of the whole crate, without verifying (about a minute; 176 MB for main)
~/.local/verus-shim/verus-1004 --crate-type=dylib --no-verify \
    --log vir --log vir-option=no_type --log-dir OUT/vir src/lib.rs
# 2. per-function references and extents
python3 scripts/locality/parse_vir.py OUT/vir/crate.vir OUT/funcs.json
# 3. M1, M2 and M3 static for the main crate's goal sets (or metrics_openraft.py on the openraft branch)
python3 scripts/locality/metrics_main.py OUT/funcs.json OUT/metrics.json
# 4. A14's split of the implementation-side proof (run from the repository root)
python3 scripts/locality/glue_families.py OUT/funcs.json
python3 scripts/locality/port_refinement_lines.py OUT/funcs.json
python3 scripts/locality/protocol_level.py OUT/funcs.json OUT/metrics.json
# 5. M3 history: every commit touching the port directory (a few minutes)
python3 scripts/locality/hist.py . src/ports/raftrs coupling,certs,outputs,compose_bridge,alpha,surface/ OUT/hist.json [REF]
```

`hist.py` finds function extents in each file version with a brace-depth scan. Checked against the VIR
spans of main `cd9619d3`: 996 of 1,006 functions of `src/ports/raftrs` agree; the rest are mostly trait
declarations without a body. The glue argument lists file basenames, or directory prefixes ending in `/`
(for openraft: `openraft/coupling/,compose_bridge`).
