#!/usr/bin/env python3
"""The audit surface of a case: every definition the final theorem's statement depends on (the visible closure,
spec functions unfolded, the library's opaque predicates stopped at), classified and indexed, plus the trusted
contracts of the port. Reviewers start from the index; the proofs are the machine's (raftrs/roadmap.md §3 A16).

Usage (from the repository root, with funcs.json from parse_vir.py on the commit being indexed):
  python3 scripts/locality/audit_surface.py funcs.json raft-rs  > docs/ghost-log/raftrs/audit-surface.md
  python3 scripts/locality/audit_surface.py funcs.json kad      > docs/ghost-log/libp2p/audit-surface.md
  python3 scripts/locality/audit_surface.py funcs.json timely   > docs/ghost-log/timely/audit-surface.md
  python3 scripts/locality/audit_surface.py funcs.json raft-rs --check docs/ghost-log/raftrs/audit-surface.md
The classification is by module and by a name table kept here; an item the table does not place is listed
under "other" so that it is read, not lost. --check recomputes the summary and fails if a category grew.
"""
import json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import load, closure  # noqa: E402

CASES = {
    'raft-rs': dict(
        title='raft-rs', port='lib::ports::raftrs', instance=('lib::protocol::Raft::ghost_log',),
        spec=('lib::protocol::Raft',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::protocol::Raft::ghost_log_compose::theorem_compose']
            + [p for p in by if re.search(r'^lib::ports::raftrs::(surface::couple|coupling)::impl&%\d+::inv$', p)]
            + [p for p in by if p.startswith('lib::ports::raftrs_compose_bridge') and by[p]['mode'] == 'Proof'],
        names=[
            ('scope', r'gate|gated|modeled_msg_type|in_gate|cs_shape|^synchronous$|store_hs_core_ok'),  # store_hs_core_ok: a gate clause's body (B42)
            ('bindings', r'^wire_|comps?_recorded|reads_ok|read_witness|outs_ok|local_out|taken_read|read_outs|read_answer'),
            ('structural', r'^wf$|_wf$|well_formed|bounded|sorted|no_dup|len_ok|conf_shape_ok|wf_sans_promotable|promotable_ok'),  # the wf split around `promotable` is structural
            ('coupling', r'^inv|coupl|frozen|append_state|conf_state_matches|snapshot_ok|conf_applied|c_bound|role_inv|durable|^certs?_ok|log_conf_free|prefix_ok|dummy_term_known|compacted_floor'),
            ('views', r'view|rank|ids_of|my_id|codec|read_as|entry_of|conf_of|cs_of|change|payload|shape|^spec_|last_change|_g$|^INVALID_|^base$|voters|universe|_ids$|status_at|ctx_at|^len$'),
        ],
        modules={'alpha': 'views', 'rankidx': 'views', 'outputs': 'bindings', 'certs': 'coupling',
                 'views': 'views', 'scope': 'scope', 'couple': 'coupling', 'bindings': 'bindings', 'scope_gen': 'scope-generated', 'views_gen': 'views-generated'},
    ),
    'kad': dict(
        title='libp2p-kad (node port)', port='lib::ports::kad',
        instance=('lib::protocol::Kademlia::ghost_log', 'lib::protocol::Kademlia::compose', 'lib::protocol::Kademlia::defer'),
        spec=('lib::protocol::Kademlia',), spec_generated=r'^$',
        starts=lambda by: ['lib::protocol::Kademlia::compose::theorem_compose']
            + [p for p in by if re.search(r'^lib::ports::kad::behaviour::impl&%\d+::(inv|poll_k3)$', p)],
        names=[
            ('bindings', r'sent_ok|send_at|send_need|entry_need|entry_ok|queue_ok|event_ok|event_pred|event_need|out_need|recorded|found_output|providers_output|put_output_matches|put_key|ranks_of|reports_event|response_output|says|request_body|reply_body_ok|rpc_ok|is_message|carries_message|stream_rpc|proto_ttl|delivers_reply'),
            ('coupling', r'^inv$|live_ok|table_inv|touched_ok|query_inv|pq_ok|queries_view|puts_ok|waits_ok|boot_ok|announce_ok|jobs_ok|own_ok|node_view|^g[a-z]+$'),
            ('structural', r'^wf$|_wf$|well_formed|bounded|sorted|no_dup|len_ok|is_disjoint|it_disjoint|udom|uowner'),
            ('views', r'view|rank|key_of|value_of|addr|deadline|ticks|time_of|anon|model_config|peer_bytes|bucket_of|cands|seeds_of'
                      r'|^spec_|_of$|_at$|^at$|^it_|npaths|owner|path|^idx$|resp_cand|honest_key|asref_kb|dur_secs|looks_up|gnext_seq|own_snapshot'),
        ],
        modules={'view': 'views', 'views': 'views', 'views_gen': 'views-generated', 'reply': 'views', 'transport': 'bindings', 'outputs': 'bindings', 'couple': 'coupling'},
    ),
    'mako': dict(
        # Mako's core is a crate of its own (src/ports/mako/core); its VIR comes from verify.sh with
        # `--no-verify --log vir`, and the spec is the imported crate `glr` (the exported protocol/).
        title='Mako (the Raft core)', port='lib::', instance=('glr::protocol::Raft::ghost_log',),
        spec=('glr::protocol::Raft',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::coupling::theorem_mako_safety']
            + [p for p in by if re.search(r'^lib::(coupling::impl&%\d+::ginv|event::impl&%\d+::step(_checked)?|node::impl&%\d+::inv)$', p)],
        names=[
            ('scope', r'^coupled|^admits|settle_inputs_ok|^gated'),
            ('bindings', r'sends_recorded|reply_send|recorded_send|payload_|tick_send|send_count|ae_view|ae_answer|campaign_msg|send_msg|^AeView|reply_msg|vote_reply_view|request_vote_msg'),
            ('coupling', r'^ginv$|^v2$|log_entries_ok|^fresh$|group_ok|cluster_logs'),
            ('structural', r'^inv$|inv_config|inv_peers|^wf|spec_len$|spec_has_value|sorted|spec_last_index|spec_cap|raft_index_limit'),
            ('views', r'view$|^rank$|match_of|n_view|my_rank|^spec_|at_phys|RAFT_SERVER_INVALID'),
        ],
        modules={'scope_gen': 'scope-generated', 'views_gen': 'views-generated'},
    ),
    'timely': dict(
        title='Timely (progress core)', port='lib::ports::timely',
        instance=('lib::protocol::Timely::ghost_log', 'lib::protocol::Timely::ghost_log_compose', 'lib::protocol::Timely::worker'),
        spec=('lib::protocol::Timely',), spec_generated=r'^$',
        starts=lambda by: ['lib::protocol::Timely::ghost_log_compose::theorem_compose_timely_t', 'lib::protocol::Timely::ghost_log_compose::theorem_frontier_output_t']
            + [p for p in by if re.search(r'^lib::ports::timely::progress::subgraph::impl&%\d+::(lemma_worker_cert_e|logs)$', p)],
        names=[
            ('scope', r'^gate$|laws_hold|acyclic|tables_ok|tables_exact|exact$|view_exact|out_flags|guarded'),
            ('bindings', r'told|outputs_ok|scope_out|out_pending|sent|sends_of|spec_sent|out_view|outs_since|pushed'),
            ('coupling', r'logs_core|^logs$|init_ready|refines|reachable|records|init_lview|consts'),
            ('structural', r'^wf$|_wf$|wf_at|wf_ord|well_formed|bounded|shape|frame_parts|same_view|loc_ok|^structural$|distinct_|frame_ok|source_ok|target_ok|node0_rows_empty|obeys_order_spec|^bound$'),
            ('views', r'view|pconfig_of|dataflow_of|zmset_of|batch_msg|reloc|loc_index|loc_of_index|num_locations|node_offset|ext_of|worklist|pending|frontier|image|ent_img|summaries|conn|tables_of|stash|builder'
                      r'|^spec_|count_true|^dataflow$|^ext$|^inputs$|^outputs$|log_of|tracks'),
        ],
        modules={'alpha': 'views', 'outview': 'bindings', 'outputs': 'bindings', 'acyclic': 'scope', 'glog': 'instance',
                 'views': 'views', 'views_gen': 'views-generated', 'scope': 'scope', 'scope_gen': 'scope-generated', 'couple': 'coupling', 'bindings': 'bindings'},
    ),
}

ORDER = ['views', 'views-generated', 'scope', 'scope-generated', 'coupling', 'bindings', 'trusted', 'structural', 'other', 'instance', 'library', 'spec', 'spec-generated']
EXPLAIN = {
    'views': 'how the code\'s values read as the spec\'s (the meaning of every comparison the theorem makes)',
    'views-generated': 'the message and state views generated from `surface/view_schema.json`: read as the tables `views.md`, not as code',
    'scope': 'which executions the theorem covers (the gate, the laws and flags it assumes)',
    'scope-generated': 'the gate generated from `surface/gate_schema.json`: read as the table `gate.md` (one row per clause), not as code',
    'coupling': 'the invariant tying the code to the log and the log to the spec (`Couple`), with its certificates',
    'bindings': 'what the code emits or consumes against what the log records (the framework\'s obligations 2 and 3)',
    'trusted': 'contracts the verifier takes on faith: `external_body` bodies and axioms of the port (shims, storage, host)',
    'structural': 'well-formedness of the data structures, pulled in by the invariant; structural, not meaning',
    'other': 'definitions the name table did not place: read them',
    'instance': 'the protocol-side log instance (labels, `action_holds`, the composition step)',
    'library': 'the common library\'s visible definitions (shared by the four cases, read once)',
    'spec': 'the protocol specification (hand-written)',
    'spec-generated': 'generated accessors of the specification (from the schema)',
}


def rel(path):
    return 'src/' + path.split('/src/', 1)[1] if '/src/' in path else path


def doc_comment(f):
    try:
        lines = open(f['file']).read().split('\n')
    except OSError:
        return ''
    k = f['line_lo'] - 2
    while k >= 0 and lines[k].strip().startswith('#['):  # attributes between the comment and the item
        k -= 1
    out = []
    while k >= 0 and lines[k].strip().startswith('///'):
        out.insert(0, lines[k].strip()[3:].strip())
        k -= 1
    s = ' '.join(out)
    return (s[:157] + '...') if len(s) > 160 else s


def short(p):
    parts = p.split('::')
    return parts[-1]


def ln(f):
    # a span over 400 lines is a VIR artefact (an item's spans merged with its impl block's), counted as 0
    return f['line_hi'] - f['line_lo'] + 1 if 'line_lo' in f and f['line_hi'] - f['line_lo'] < 400 else 0


def classify(case, by, p):
    f = by[p]
    m = f.get('module') or ''
    n = short(p)
    if m.startswith('lib::protocol::ghost_log_') or m.startswith('glr::protocol::ghost_log_'):
        return 'library'
    if any(m.startswith(i) for i in case['instance']):
        return 'instance'
    if any(m.startswith(s) for s in case['spec']):
        return 'spec-generated' if re.search(case['spec_generated'], n) else 'spec'
    if m.startswith(case['port']):
        rel = m[len(case['port']):].strip(':').split('::')   # the module path below the port's root
        sub = rel[0] if rel and rel[0] else ''
        if sub == 'surface' and len(rel) > 1:
            sub = rel[1]
        if sub in case['modules'] and case['modules'][sub].endswith('-generated'):
            return case['modules'][sub]
        for cat, rx in case['names']:
            if re.search(rx, n):
                return cat
        if sub in case['modules']:
            return case['modules'][sub]
        return 'other'
    return 'other'


def surface(case, by):
    starts = [p for p in case['starts'](by) if p in by]
    cl = closure(by, set(starts), True, stop_opaque=True)
    items = {}
    for p in cl:
        f = by[p]
        if f['mode'] != 'Spec' or 'line_lo' not in f:
            continue
        items.setdefault(classify(case, by, p), []).append(p)
    trusted = [p for p, f in by.items() if (f.get('module') or '').startswith(case['port']) and f.get('external_body') and 'line_lo' in f]
    items['trusted'] = trusted
    return starts, items


def render(case, by, starts, items):
    out = []
    out.append(f"# The audit surface of {case['title']}")
    out.append('')
    out.append('What a human must read to trust the theorem: every definition its statement depends on (the visible closure of the')
    out.append('final theorem, the certificate and the bindings; spec functions unfolded, the library\'s opaque predicates stopped at),')
    out.append('plus the contracts the verifier takes on faith. Everything else is machine-checked. Generated by')
    out.append('`scripts/locality/audit_surface.py`; regenerate when the surface changes (`raftrs/roadmap.md` §3 A16).')
    out.append('')
    out.append('Roots: ' + ', '.join('`' + short(p) + '`' for p in starts))
    out.append('')
    out.append('| Category | Items | Lines | What it is |')
    out.append('|---|---|---|---|')
    tot_own = 0
    for cat in ORDER:
        ps = items.get(cat, [])
        if not ps:
            continue
        n = len(ps); l = sum(ln(by[p]) for p in ps)
        if cat in ('views', 'scope', 'coupling', 'bindings', 'trusted', 'other'):
            tot_own += l
        out.append(f'| {cat} | {n} | {l} | {EXPLAIN[cat]} |')
    out.append(f'| **the case\'s own (views + scope + coupling + bindings + trusted + other)** | | **{tot_own}** | |')
    out.append('')
    for cat in ORDER:
        ps = items.get(cat, [])
        if not ps:
            continue
        out.append(f'## {cat} ({len(ps)} items, {sum(ln(by[p]) for p in ps)} lines)')
        out.append('')
        out.append(EXPLAIN[cat] + '.')
        out.append('')
        out.append('| Definition | Where | Lines | Says |')
        out.append('|---|---|---|---|')
        for p in sorted(ps, key=lambda p: (-ln(by[p]), short(p), rel(by[p]['file']), by[p]['line_lo'])):
            f = by[p]
            where = f"`{rel(f['file'])}:{f['line_lo']}`"
            out.append(f"| `{short(p)}` | {where} | {ln(f)} | {doc_comment(f).replace('|', '\\|')} |")
        out.append('')
    return '\n'.join(out)


def summary(items, by):
    return {cat: sum(ln(by[p]) for p in items.get(cat, [])) for cat in ORDER}


def main():
    funcs, which = sys.argv[1], sys.argv[2]
    case = CASES[which]
    by = load(funcs)
    starts, items = surface(case, by)
    if len(sys.argv) > 4 and sys.argv[3] == '--check':
        old = open(sys.argv[4]).read()
        grew = []
        for cat, l in summary(items, by).items():
            m = re.search(r'^\| ' + re.escape(cat) + r' \| \d+ \| (\d+) \|', old, re.M)
            if m and l > int(m.group(1)):
                grew.append(f'{cat}: {m.group(1)} -> {l}')
        if grew:
            print('audit surface grew without the index being regenerated: ' + '; '.join(grew), file=sys.stderr)
            sys.exit(1)
        print('audit surface within the index')
        return
    print(render(case, by, starts, items))


if __name__ == '__main__':
    main()
