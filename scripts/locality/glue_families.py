#!/usr/bin/env python3
"""Split raft-rs's coupling layer (coupling, certs, outputs, alpha, surface/; rankidx before A16) by the role of each function.

Usage: glue_families.py funcs.json   (funcs.json from parse_vir.py on main)

A function's lines are its VIR extent. The roles:
  ghost operations       exec/proof functions that write the ghost log (ghost_*, open_*, close_seg, settle, ...)
  action lemmas          proof functions whose contract names a spec action predicate (L*) or action_holds
  views                  spec functions named *view*
  gate predicates        the gate and its pieces
  other predicates       invariant bundles, the send rule, certificates, labels, append state
  lemma: <family>        the remaining proof functions, by name family (bookkeeping, view algebra,
                         protocol reasoning, batching decomposition)
  exec helpers           the rest of the exec code (gate checks, configuration loading)
"""
import collections
import re
import sys
from analyze import load, contract

by = load(sys.argv[1])
GLUE = {'coupling', 'certs', 'outputs', 'alpha', 'rankidx', 'surface'}
SPEC_ACTIONS = {p for p, f in by.items()
                if (f['module'] or '').startswith('lib::protocol::Raft')
                and not (f['module'] or '').startswith('lib::protocol::Raft::ghost_log')
                and re.match(r'L[A-Z]', p.split('::')[-1])}
FAMILIES = [
    ('bookkeeping', r'wire_ok|comps?_recorded|seg_sends|seg_dsts|boundaries|group_trigger|closed_at|frontier|ins_only'
                    r'|certs?_|init_replay|after_send|^lemma_emit|read_outs|local_out|taken_out|taken_read_seg'
                    r'|local_read_seg|inv_mid_split|drop_opener|marks_kept|last_ready|durable_pos|core_frame'),
    ('batching decomposition', r'comp_after|comp_guards|append_groups|append_decomposition|append_state|matched_entries'
                               r'|ents_view_push'),
    ('protocol reasoning', r'majority_of$|replicators|commit_quorum|read_request_no_quorum|votes_view_quorum'
                           r'|candidate_log_ok|timeout_ok|inv_after|reads_ok_same_queue|reads_view_after|stable_iff'
                           r'|confs_applied|last_conf_index_free|log_conf_free|prefix_config_conf_free|last_change_in'),
    ('view algebra', r'view|rank|my_id_in|ids_of_in|cs_ids_nonzero|adds_removes|gated_shapes|conf_shape|axiom_spec'),
]

out = collections.Counter()
for p, f in by.items():
    m = f['module'] or ''
    parts = m.split('::')
    if not (m.startswith('lib::ports::raftrs') and len(parts) > 3 and parts[3] in GLUE) or 'line_lo' not in f:
        continue
    n = f['line_hi'] - f['line_lo'] + 1
    name = p.split('::')[-1]
    refs = contract(f)
    mode = f['mode']
    if mode in ('Exec', 'Proof') and re.match(r'(ghost_|open_|close_seg|settle|reopen|emit|record)', name):
        c = 'ghost operations'
    elif mode == 'Proof' and (refs & SPEC_ACTIONS or any(r.endswith(('::action_holds', '::segment_refines')) for r in refs)):
        c = 'action lemmas'
    elif mode == 'Spec' and 'view' in name:
        c = 'views'
    elif mode == 'Spec' and re.match(r'(gate|.*_gated|gated_|modeled_msg_type|cs_shape|.*_in_gate)', name):
        c = 'gate predicates'
    elif mode == 'Spec':
        c = 'other predicates'
    elif mode == 'Proof':
        c = 'lemma: unclassified'
        for fam, rx in FAMILIES:
            if re.search(rx, name):
                c = 'lemma: ' + fam
                break
    else:
        c = 'exec helpers'
    out[c] += n
for c, n in out.most_common():
    print(f'{n:6d}  {c}')
print(f'{sum(out.values()):6d}  total')
