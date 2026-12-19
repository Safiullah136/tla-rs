## What this changes

<!-- One or two sentences. Link the issue if there is one. -->

## How it was checked

<!-- Give the command, the Verus version and the result, e.g.
     verus --crate-type=dylib src/lib.rs --verify-module <module>
     verification results:: N verified, 0 errors -->

## Checklist

- [ ] The change does not alter the behavior of ported code, or the port ledger records why it does.
- [ ] No generated code was edited by hand.
- [ ] New assumptions (`assume`, `external_body`, `admit`) are listed in the case's trusted manifest.
- [ ] Documents that describe the changed code are updated.
