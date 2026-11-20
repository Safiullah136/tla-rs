#!/usr/bin/env bash
# Negative controls for the two named halves of the ticket invariant (src/protocol/ghost_log_tickets.rs,
# docs/ghost-log/verification-guide.md §7 "GroupValid and LogLegal over a ticket history"): each control weakens
# one predicate and verifies the modules that use the weakened clause; Verus must reject each.
#   scripts/ticket_predicates_negative_controls.sh <verus>
# 1. LogLegal without the action: `group_legal` made `true`. `path_ok` is then no longer the two halves
#    (`ghost_log_tickets_split::lemma_path_ok_split`), so nothing that needs an action of the specification from
#    `log_legal` goes through. The split module is verified with the ticket module: verifying the ticket module
#    alone would take the lemma for granted.
# 2. GroupValid without the accounting: `accounted` dropped from `group_valid_hist`. The raw replay is then no
#    longer the certified state when nothing is pending (`lemma_complete_accounting`), and a close cannot be shown.
set -uo pipefail
verus=$1
cd "$(dirname "$0")/.."
f=src/protocol/ghost_log_tickets.rs
[ -z "$(git status --porcelain $f)" ] || { echo "$f has changes: commit them first" >&2; exit 2; }
rc=0
control() {   # name, text to replace, replacement, expected pattern in the output, modules...
    name=$1; old=$2; new=$3; want=$4; shift 4
    python3 - "$f" "$old" "$new" <<'PY' || { echo "NOT APPLIED: $name"; rc=1; return; }
import sys
p, old, new = sys.argv[1:4]
s = open(p).read()
assert s.count(old) == 1, (old, s.count(old))
open(p, 'w').write(s.replace(old, new))
PY
    mods=(); for m in "$@"; do mods+=(--verify-module "$m"); done
    out=$("$verus" --crate-type=dylib src/lib.rs --multiple-errors 20 "${mods[@]}" 2>&1)
    git checkout -q "$f"
    if echo "$out" | grep -q "$want" && echo "$out" | grep -q "verification results::.* [1-9][0-9]* errors"; then
        echo "rejected: $name ($(echo "$out" | grep -o 'verification results::.*errors'))"
    else
        echo "ACCEPTED: $name"; echo "$out" | grep "verification results\|^error" | head; rc=1
    fi
}
control "LogLegal without action_holds" \
    '    P::action_holds(g.label, s, replay_from::<P>(s, g.group), c, sends_of::<P>(g.group))
}

/// Every group is its labelled action from the state the groups before it leave: the action half of `path_ok`.' \
    '    true
}

/// Every group is its labelled action from the state the groups before it leave: the action half of `path_ok`.' \
    "lemma_path_ok_split" \
    protocol::ghost_log_tickets protocol::ghost_log_tickets_split
control "GroupValid without the accounting" \
    '    &&& shapes_ok::<P>(cert_groups::<P>(h))
    &&& accounted::<P>(s0, h)
}' \
    '    &&& shapes_ok::<P>(cert_groups::<P>(h))
}' \
    "lemma_complete_accounting" \
    protocol::ghost_log_tickets protocol::ghost_log_tickets_bridge protocol::ghost_log_tickets_env
exit $rc
