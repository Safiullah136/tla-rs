# Contributing

Pull requests are welcome: fixes, new library lemmas, and new verified systems.

## Add a system you verified

If you verified a system with ReFlex, send a pull request that adds it. A case is complete when its top
theorem `theorem_exec_<case>` verifies, the whole crate verifies with 0 errors, its negative controls
are all rejected, and its documents state the scope and the trusted contracts
([what a finished case contains](docs/ghost-log/verification-guide.md)). Add a row for it to the
table of verified systems in the [README](README.md).

## Ground rules

- Reuse the library's interfaces and lemmas before adding a proof mechanism.
- Keep ported code's behavior; record adaptations and intended fixes in separate ledgers.
- Propose spec changes with their reason and their effect on the properties.
- Do not hand-edit generated code; see [CLAUDE.md](CLAUDE.md) for how to tell which code is generated.
- Report the command, the Verus version, the commit and the counts with every result.

## Checks

Every pull request runs formatting, lints, the transpiler tests and the model checks on GitHub. The
Verus verification of the whole crate takes longer than GitHub's runners allow, so a maintainer runs
it on our server (`scripts/ci_local.sh`) and the result appears on the commit as `ci-local/*` statuses.
