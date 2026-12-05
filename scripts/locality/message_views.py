#!/usr/bin/env python3
"""The message readings of a case (T3 of its verification summary): the definitions through which the theorem
compares what really crossed the node's boundary with the specification's messages.

For each case: the spec functions reachable from the roots below through the bodies of spec functions, kept
inside the case's own files (the port, and the protocol-side files named). The specification, the common
library and vstd are not entered; `outside` names files of the case that hold something else (gate predicates,
functions counted as library specifications), `alone` a definition added without what it reaches, `through` definitions that are followed and not counted. Lines are each definition's extent in the VIR dump.

    python3 scripts/locality/message_views.py funcs.json            # every case: definitions / lines
    python3 scripts/locality/message_views.py funcs.json kad -v     # one case, one line per definition

funcs.json: scripts/locality/parse_vir.py on a VIR log of the tree (verus --no-verify --log vir).
"""
import json
import sys

CASES = {
    # the gate's three predicates are passed through (what they read of a payload is a reading) and not counted
    'raft-rs': dict(inside=['src/ports/raftrs/'], roots=['msg_view', 'msg_view_at', 'msg_view_count'],
                    through=['gated_singles', 'gated_cc', 'gated_cc_view']),
    'openraft': dict(inside=['src/ports/openraft/'], roots=['pread', 'cmd_pmsg', 'seg_comps', 'proj', 'tg']),
    # the codec's functions are T4; `req_of` (the request a label answers) is added alone
    'tikv': dict(inside=['src/ports/tikv/'], outside=['src/ports/tikv/surface/codec.rs'], alone=['req_of'],
                 roots=['cmd_facts', 'cmd_reqs', 'cmd_ts_pos', 'slice_eff', 'reply_matched', 'reply_says', 'out_fits', 'out_rec',
                        'io_out', 'read_out', 'status_out', 'is_status', 'status_is', 'read_admitted']),
    'kad': dict(inside=['src/ports/kad/'], roots=['pkts', 'send_rec', 'send_pkt', 'surface/inputs.rs:reads', 'recv_pkt']),
    'timely': dict(inside=['src/ports/timely/', 'src/protocol/Timely/'],
                   roots=['spec_sent', 'spec_received', 'sends_of', 'recv_msgs_of', 'sent_upds', 'recvd_from', 'ev_action']),
    'smoltcp': dict(inside=['src/ports/smoltcp/', 'src/protocol/Tcp/view.rs'],
                    roots=['out_seg', 'in_seg', 'wire_of', 'out_seg_w', 'io_seg', 'rx_reads', 'emitted', 'reply_sends', 'send_pkt',
                           'recv_pkt', 'out_pkts', 'in_pkts']),
}


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('-')]
    by = {}
    for f in json.load(open(args[0])):
        by.setdefault(f['path'], f)
    for case, c in CASES.items():
        if len(args) > 1 and case not in args[1:]:
            continue
        ok = lambda p: (p in by and by[p]['mode'] == 'Spec' and any(by[p]['file'].startswith(x) for x in c['inside'])
                        and not any(by[p]['file'].startswith(x) for x in c.get('outside', [])))
        roots = {r.split(':')[-1]: (r.split(':')[0] if ':' in r else '') for r in c['roots']}
        seen = {p for p in by if p.split('::')[-1] in roots and ok(p) and by[p]['file'].endswith(roots[p.split('::')[-1]])}
        todo = list(seen)
        while todo:
            for q in by[todo.pop()]['sections'].get('body', []):
                if q not in seen and ok(q):
                    seen.add(q)
                    todo.append(q)
        seen = {p for p in seen if p.split('::')[-1] not in c.get('through', [])}
        seen |= {p for p in by if p.split('::')[-1] in c.get('alone', []) and by[p]['mode'] == 'Spec'}
        n = lambda p: by[p]['line_hi'] - by[p]['line_lo'] + 1
        print(f'{case:9s} {len(seen):3d} definitions  {sum(n(p) for p in seen):4d} lines')
        if '-v' in sys.argv:
            for p in sorted(seen, key=lambda p: (by[p]['file'], by[p]['line_lo'])):
                print(f'      {n(p):4d}  {by[p]["file"]}:{by[p]["line_lo"]}  {p.split("::")[-1]}')


if __name__ == '__main__':
    main()
