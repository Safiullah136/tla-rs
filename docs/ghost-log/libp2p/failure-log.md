# K3 failure log (libp2p-kad)

> The record that roadmap §6 asks for: every obligation that fails during K3 is entered here as it fails, before
> any fix or witness, and then classified. K6 rewrites `findings.md` §4 from it. Started 2026-10-06, empty until
> the first K3 step runs (`coupling.md` §7).

## Format

One entry per failed obligation:

| # | Date, commit | File, function | Clause (spec action, guard or update) | Verus output (excerpt) | Classification | Follow-up |
|---|---|---|---|---|---|---|

Classification is one of:

- **spec too strict**: the code's behaviour is acceptable; the spec is widened, with the reason, in a general
  action (never a code-shaped one);
- **code violates the spec**: a boundary row is added (roadmap §5) so the proof can proceed, and a finding is
  opened or matched (KAD-01 to KAD-10 expected, `coupling.md` §4);
- **proof incomplete**: neither; the proof was missing a step. Kept for the record, so that the log shows every
  failure, not only the interesting ones.

The raw Verus output of each entry is kept under `evidence/`.

## Entries

(none yet)
