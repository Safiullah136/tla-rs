#!/usr/bin/env python3
"""Lines of code per case study for the paper's case-study table (Reflex S5), by one rule for every case.

Counted lines are non-blank, non-comment source lines (SLOC). Every line of a case falls in one bucket:

  spec      the protocol spec: spec functions, datatypes and the other non-proof lines of the spec files
            (the safety proof is not part of it; a lemma inside a spec file is safety proof)
  safety    the spec's safety proof: proof functions of the spec files, and the whole of the proof files
            (their spec functions are invariants); and a case's `algorithm` modules: lemma-only files of the
            port that are about the algorithm, not about a line of code (Timely)
  instance  the protocol-side log instance (labels, action_holds, the composition step), case-specific
  proof     the implementation-side proof: the port's proof modules, and every verification line inside
            the ported code (contracts, proof blocks, asserts, ghost lets and fields, spec/proof items)
  impl      verified executable code: exec lines inside `verus!`, outside `external_body` / `external`
  trusted   `external_body` functions (contract and body), shims, trusted axiom modules
  unverified  ported code outside `verus!` or marked `#[verifier::external]`: compiled, not verified

The split inside the ported files is textual (a small lexer: comments and strings removed, braces matched):
`spec fn` / `proof fn` items, contract and loop clauses up to the body's `{`, `proof { }` blocks,
`assert` / `assume` / `let ghost` / `let tracked` / `reveal` / `hide` statements, `Ghost` / `Tracked`
fields and arguments on their own line, `View` impls, `#[verifier` / `#[trigger]` attributes and `vstd`
imports. A line mixing exec code with an inline ghost argument counts as exec.

Usage (from the repository root):  python3 scripts/locality/paper_table.py [--json OUT]
"""
import glob, json, os, re, sys

P = 'src/protocol/'
CASES = {
    'raft-rs': dict(
        spec=[P + 'Raft/' + f for f in ('raft.rs', 'raft_composite.rs', 'raft_refinement.rs', 'read_index.rs', 'membership.rs', 'types.rs', 'mod.rs')],
        safety=[P + 'Raft/refinement_proof/**', P + 'Raft/committed_prefix.rs'],
        instance=[P + 'Raft/ghost_log.rs', P + 'Raft/ghost_log_fields.rs', P + 'Raft/ghost_log_compose.rs', P + 'Raft/crash.rs'],
        port='src/ports/raftrs/',
        proof=['coupling.rs', 'certs.rs', 'outputs.rs', 'alpha.rs', 'compose_bridge.rs', 'surface/**', 'ghost_fields_gen.rs'],
        trusted=['shims.rs'], exclude=[]),
    'mako': dict(
        spec='raft-rs', safety='raft-rs', instance='raft-rs',   # the same Raft spec, proof and instance
        port='src/ports/mako/core/src/',
        proof=['coupling.rs', 'surface/**'], trusted=[], exclude=[]),
    'openraft': dict(
        spec=[P + 'RaftOR/' + f for f in ('raft.rs', 'raft_composite.rs', 'raft_refinement.rs', 'read_index.rs', 'membership.rs', 'types.rs', 'mod.rs')],
        safety=[P + 'RaftOR/refinement_proof/**', P + 'RaftOR/subsumption/**'],
        instance=[P + 'RaftOR/ghost_log.rs', P + 'RaftOR/ghost_log_fields.rs', P + 'RaftOR/ghost_log_compose.rs'],
        port='src/ports/openraft/',
        proof=['coupling/**', 'compose_bridge.rs'], trusted=['shims/**'],
        exclude=['**/*_test.rs', '**/tests.rs', '**/tests/**', 'engine/testing.rs']),
    'kad': dict(
        spec=[P + 'Kademlia/' + f for f in ('types.rs', 'node.rs', 'lookup_defs.rs', 'dist.rs', 'mod.rs')],
        safety=[P + 'Kademlia/' + f for f in ('lifetime.rs', 'binding.rs', 'lookup.rs', 'global.rs', 'routing.rs', 'paths.rs', 'node_inv.rs')],
        instance=[P + 'Kademlia/' + f for f in ('ghost_log.rs', 'compose.rs', 'defer.rs')],
        port='src/ports/kad/',
        proof=['query_log.rs', 'table_log.rs', 'reply.rs', 'surface/couple.rs', 'surface/mod.rs', 'surface/outputs.rs',
               'surface/scope.rs', 'surface/views.rs', 'surface/views_gen.rs',
               'surface/inputs.rs', 'surface/app.rs'],  # [IOMatch-in], [IOMatch-app] (kad-iomatch, 2026-11-01)
        trusted=['shims.rs', 'shims/**', 'surface/transport.rs'], exclude=['behaviour/test.rs']),
    'smoltcp': dict(
        spec=[P + 'Tcp/' + f for f in ('types.rs', 'endpoint.rs', 'dist.rs', 'mod.rs')],
        safety=[P + 'Tcp/robust.rs', P + 'Tcp/stream.rs'],
        instance=[P + 'Tcp/ghost_log.rs', P + 'Tcp/compose.rs', P + 'Tcp/view.rs'],
        port='src/ports/smoltcp/',
        proof=[], trusted=['shims.rs'], exclude=[]),
    'timely': dict(
        spec=[P + 'Timely/' + f for f in ('graph.rs', 'order.rs', 'zmset.rs', 'finsum.rs', 'image.rs', 'propagate.rs', 'exchange.rs',
                                          'exchange_ext.rs', 'exchange_nl.rs', 'combined.rs', 'combined_ext.rs', 'combined_nl.rs',
                                          'scope_out.rs', 'mod.rs')],
        safety=[P + 'Timely/' + f for f in ('propagate_safety.rs', 'exchange_safety.rs', 'exchange_inv.rs', 'exchange_mono.rs', 'justified.rs')],
        instance=[P + 'Timely/' + f for f in ('ghost_log.rs', 'ghost_log_compose.rs', 'worker.rs', 'run.rs', 'exec.rs')],
        port='src/ports/timely/',
        proof=['alpha.rs', 'outview.rs', 'glog.rs', 'surface/**'],
        # lemma-only modules about the algorithm (what a propagation pass, the output summary and the cycle check
        # compute), with no executable line: proof about the specification's side, reported with the safety proof
        algorithm=['refine.rs', 'outputs.rs', 'acyclic.rs'],
        trusted=['shims.rs'], exclude=[]),
    'tikv': dict(   # branch tikv-txn; the positive witnesses t0/t3a/gc_instance.rs and the client models (client/) are reported apart
        spec=[P + 'TiKV/' + f for f in ('model.rs', 'mod.rs', 'dist_spec.rs', 'msgs.rs', 'msg_spec.rs')],   # the per-node and message specs (DS)
        safety=[P + 'TiKV/safety.rs', P + 'TiKV/msg_locks.rs'],
        instance=[P + 'TiKV/' + f for f in ('ghost_log.rs', 'compose.rs', 'compose_ext.rs', 'run.rs', 'msg_logs.rs', 'msg_stamp.rs')],
        port='src/ports/tikv/',
        proof=['surface/' + f for f in ('abort.rs', 'compose_bridge.rs', 'couple.rs', 'drivers.rs', 'effects.rs', 'heartbeat.rs', 'mod.rs',
                                        'onepc.rs', 'onepc_fb.rs', 'onepc_host.rs', 'onepc_pess.rs', 'onepc_pess_host.rs', 'onepc_pfb.rs',
                                        'pess_async.rs', 'ready.rs', 'replies.rs', 'segments.rs', 'store.rs', 'views.rs')],
        trusted=['shims/**', 'surface/codec.rs', 'surface/host_types.rs'], exclude=['client/**']),
    'quinn': dict(  # branch quinn; P6's two-endpoint model is spec (dist.rs), its proof safety (delivery.rs)
        spec=[P + 'Quic/' + f for f in ('types.rs', 'sums.rs', 'bytes.rs', 'endpoint.rs', 'dist.rs', 'mod.rs')],
        safety=[P + 'Quic/safety.rs', P + 'Quic/delivery.rs'],
        instance=[P + 'Quic/ghost_log.rs', P + 'Quic/compose.rs'],
        port='src/ports/quinn/',
        proof=['connection/streams/couple.rs'],
        trusted=['shims.rs', 'support_specs.rs'], exclude=[]),
    'qdrant': dict(  # branch qdrant; the cluster-metadata model is spec, P2 its safety; no library instance (the node's
                     # event log, host/events.rs, is port-side); replay.rs and host/retry.rs are the verified P1 harnesses
        spec=[P + 'Qdrant/' + f for f in ('types.rs', 'model.rs', 'actions.rs', 'mod.rs', 'dist.rs')],
        safety=[P + 'Qdrant/safety.rs', P + 'Qdrant/p2.rs'],
        instance=[P + 'Qdrant/dist_log.rs', P + 'Qdrant/dist_compose.rs'],
        port='src/ports/qdrant/',
        proof=['couple.rs', 'replay.rs', 'agree.rs', 'host/events.rs', 'host/p3.rs', 'host/retry.rs'],
        trusted=['support_specs.rs'], exclude=[]),
    'delta-rs': dict(
        spec=[P + 'Delta/' + f for f in ('model.rs', 'dist.rs', 'mod.rs')],
        safety=[P + 'Delta/' + f for f in ('safety.rs', 'content.rs', 'live.rs')],
        instance=[P + 'Delta/' + f for f in ('ghost_log.rs', 'compose.rs', 'dist_log.rs', 'dist_compose.rs')],
        port='src/ports/deltars/',
        proof=['coupling/**'], trusted=['shims/**'], exclude=[]),
}
LIBRARY = {
    'Log core': ['core', 'local', 'node', 'wire', 'outputs', 'bind', 'segs', 'group'],
    'Interleaving': ['defer', 'tickets', 'tickets_bridge'],
    'Persistence': ['certs'],
    'Composition': ['compose', 'run'],
}


def files(patterns, root=''):
    out = []
    for p in patterns:
        out += [f for f in glob.glob(root + p, recursive=True) if f.endswith('.rs')]
    return sorted(set(out))


def lex(text):
    """Per line: the code with comments and string / char literals blanked."""
    out, depth, i, cur = [], 0, 0, []
    in_str = False
    n = len(text)
    while i < n:
        c = text[i]
        if c == '\n':
            out.append(''.join(cur)); cur = []; i += 1; continue
        if depth:
            if text.startswith('*/', i): depth -= 1; i += 2; continue
            if text.startswith('/*', i): depth += 1; i += 2; continue
            i += 1; continue
        if in_str:
            if c == '\\': i += 2; continue
            if c == '"': in_str = False; cur.append('"')
            i += 1; continue
        if text.startswith('//', i):
            j = text.find('\n', i); i = n if j < 0 else j; continue
        if text.startswith('/*', i): depth = 1; i += 2; continue
        m = re.match(r"r(#*)\"", text[i:i + 8]) if c == 'r' and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == '_')) else None
        if m:
            end = text.find('"' + m.group(1), i + len(m.group(0)))
            seg = text[i:end + 1 + len(m.group(1))] if end >= 0 else text[i:]
            cur.append('""'); out.extend([''] * 0)
            nl = seg.count('\n')
            for _ in range(nl):
                out.append(''.join(cur)); cur = []
            i += len(seg); continue
        if c == '"': in_str = True; cur.append('"'); i += 1; continue
        if c == "'":
            m = re.match(r"'(\\.|\\u\{[0-9a-fA-F]+\}|[^\\'])'", text[i:i + 12])
            if m: cur.append("' '"); i += len(m.group(0)); continue
        cur.append(c); i += 1
    out.append(''.join(cur))
    return out


WARN = []
GHOST_FN = re.compile(r'^(pub(\([^)]*\))?\s+)?(open\s+|closed\s+|uninterp\s+)?(broadcast\s+)?(spec|proof)\s+fn\b')
ANY_FN = re.compile(r'^(pub(\([^)]*\))?\s+)?(const\s+)?(async\s+)?(unsafe\s+)?(extern\s+"[^"]*"\s+)?(exec\s+)?fn\b')
CLAUSE = re.compile(r'^(requires|ensures|recommends|decreases|returns|opens_invariants|no_unwind|default_ensures|invariant|invariant_except_break|invariant_ensures)\b')
GHOST_STMT = re.compile(r'^(assert\b|assert_by|assume\b|assume\(|let\s+ghost\b|let\s+tracked\b|reveal\b|reveal\(|reveal_with_fuel|hide\(|broadcast\s+use\b|calc!|assert_seqs_equal!|assert_sets_equal!|assert_maps_equal!)')
GHOST_LINE = re.compile(r'^(#\[verifier|#!\[verifier|#\[trigger\]|#!\[trigger|#!\[auto\]|#\[cfg\(verus_keep_ghost\)\]|use\s+vstd\b|use\s+builtin|use\s+crate::protocol|use\s+crate::ports::\w+::(coupling|surface|certs|outputs|alpha)|broadcast\s+use\b|(pub\s+)?ghost\s+\w+\s*:|(pub\s+)?tracked\s+\w+\s*:|(Ghost|Tracked)\(.*\)\s*[,)]?\s*$)')
GHOST_FIELD = re.compile(r'^(pub(\([^)]*\))?\s+)?\w+\s*:\s*(Ghost|Tracked)<')
GHOST_INIT = re.compile(r'^(\w+\s*:\s*(Ghost|Tracked)\(|[\w.@]+\s*=\s*(Ghost|Tracked)\()')   # a ghost field's value, a ghost assignment
GHOST_USE = re.compile(r'\b(vstd|builtin|protocol|coupling|surface|certs|alpha|lemma_\w+|theorem_\w+|spec_\w+)\b')


def strip_ghost_args(s):
    """The line with every balanced `Ghost(...)` / `Tracked(...)` group removed."""
    while True:
        m = re.search(r'\b(Ghost|Tracked)\(', s)
        if not m:
            return s
        d = 0; j = m.end() - 1
        for j in range(m.end() - 1, len(s)):
            if s[j] == '(': d += 1
            elif s[j] == ')':
                d -= 1
                if d == 0: break
        s = s[:m.start()] + s[j + 1:]


def ghost_call(s):
    """A call statement whose arguments are all ghost (a ghost operation of the instrumentation)."""
    if not re.search(r'\b(Ghost|Tracked)\(', s) or not s.endswith(';'):
        return False
    r = strip_ghost_args(s)
    m = re.match(r'^[\w.:<>]+\s*\((.*)\)\s*;$', r)
    if not m:
        return False
    args = [a.strip() for a in m.group(1).split(',') if a.strip()]
    return all(re.match(r'^&(mut\s+)?[\w.]+$', a) for a in args)


def classify_port_file(path, whole=None):
    """Bucket per line of one ported file: 'impl', 'proof', 'trusted', 'unverified', or None (blank / comment)."""
    lines = lex(open(path).read())
    n = len(lines)
    kind = [None] * n
    warn = WARN
    if whole:
        for i, l in enumerate(lines):
            if l.strip(): kind[i] = whole
        return kind
    # the verus! regions
    inside = [False] * n
    i = 0
    while i < n:
        if re.search(r'\bverus!\s*\{', lines[i]):
            d = 0; j = i
            while j < n:
                d += lines[j].count('{') - lines[j].count('}')
                inside[j] = True
                if d <= 0 and j > i: break
                j += 1
            i = j + 1; continue
        i += 1

    def block_end(i, opened_at_line=True):
        """The line of the brace that closes the first `{` on or after line i."""
        d = 0; seen = False
        for j in range(i, n):
            for ch in lines[j]:
                if ch == '{': d += 1; seen = True
                elif ch == '}': d -= 1
            if seen and d <= 0:
                return j
        return n - 1

    def stmt_end(i, comma=False):
        """The line ending a statement begun on line i: `;` (or `,` for a field) or a closing brace at depth 0."""
        d = 0
        for j in range(i, n):
            for ch in lines[j]:
                if ch in '({[': d += 1
                elif ch in ')}]': d -= 1
            s = lines[j].strip()
            if d <= 0 and (s.endswith(';') or s.endswith('}') or (comma and s.endswith(','))):
                return j
        return n - 1

    def body(lo, hi, base):
        """Lines lo..hi of an exec body (or of a module / impl level region)."""
        k = lo
        while k <= hi:
            s = lines[k].strip()
            if not s:
                k += 1; continue
            if kind[k] is not None:
                k += 1; continue
            if s.startswith('#[cfg(test)]'):
                # a test module or function: not counted
                e = block_end(k)
                for t in range(k, e + 1): kind[t] = 'excluded'
                k = e + 1; continue
            if s.startswith('#[verifier::external]') or s.startswith('#[verifier(external)]'):
                e = item_end(k)
                for t in range(k, e + 1):
                    if lines[t].strip(): kind[t] = 'unverified'
                k = e + 1; continue
            if s.startswith('#[verifier::external_body]') or s.startswith('#[verifier(external_body)]'):
                e = item_end(k)
                for t in range(k, e + 1):
                    if lines[t].strip(): kind[t] = 'trusted'
                k = e + 1; continue
            if GHOST_FN.match(s) or re.match(r'^(pub(\([^)]*\))?\s+)?(open\s+|closed\s+)?spec\s+const\b', s):
                e = item_end(k)
                for t in range(k, e + 1):
                    if lines[t].strip(): kind[t] = 'proof'
                k = e + 1; continue
            if re.match(r'^impl\b.*\bView\s+for\b', s) or re.match(r'^impl\b.*\bDeepView\s+for\b', s):
                e = block_end(k)
                for t in range(k, e + 1):
                    if lines[t].strip(): kind[t] = 'proof'
                k = e + 1; continue
            if ANY_FN.match(s) or (s.startswith('fn ') ):
                k = exec_fn(k, base); continue
            if s.startswith('proof') and (s == 'proof' or s.startswith('proof {') or s.startswith('proof{')):
                e = block_end(k)
                for t in range(k, e + 1):
                    if lines[t].strip(): kind[t] = 'proof'
                k = e + 1; continue
            if CLAUSE.match(s):
                # a loop's clauses (or a stray clause): up to the body's opening brace
                t = k
                while t <= hi:
                    st = lines[t].strip()
                    if st == '{':
                        kind[t] = base; break
                    if st:
                        kind[t] = 'proof'
                    if st.endswith('{') and not CLAUSE.match(st) and t > k and lines[t].count('{') > lines[t].count('}'):
                        break
                    t += 1
                k = t + 1; continue
            if re.match(r'^(pub(\([^)]*\))?\s+)?use\b', s):
                # an import: the verification's (vstd, the spec, the proof modules) or the code's
                e = stmt_end(k)
                g = 'proof' if GHOST_USE.search(' '.join(lines[k:e + 1])) else 'import'
                for t in range(k, e + 1):
                    if lines[t].strip(): kind[t] = g
                k = e + 1; continue
            if GHOST_STMT.match(s) or GHOST_INIT.match(s) or ghost_call(stmt_text(k)):
                e = stmt_end(k, comma=bool(re.match(r'^\w+\s*:', s)))
                for t in range(k, e + 1):
                    if lines[t].strip(): kind[t] = 'proof'
                k = e + 1; continue
            if GHOST_LINE.match(s) or GHOST_FIELD.match(s):
                kind[k] = 'proof'
                if s.startswith('#[cfg(verus_keep_ghost)]') and k + 1 <= hi:
                    e = stmt_end(k + 1)
                    for t in range(k + 1, e + 1):
                        if lines[t].strip(): kind[t] = 'proof'
                    k = e + 1; continue
                k += 1; continue
            if re.match(r'^verus!\s*\{', s) or (s in ('}', '} // verus!') and inside[k] and k == region_end(k)):
                kind[k] = 'neutral'; k += 1; continue
            kind[k] = base
            k += 1

    def stmt_text(k):
        e = stmt_end(k)
        return ' '.join(lines[t].strip() for t in range(k, e + 1)) if e - k < 12 else lines[k].strip()

    def region_end(k):
        return k if (k + 1 >= n or not inside[k + 1]) else -1

    def find_body(k):
        """(the line of the body's opening brace or None, the item's last line, the first clause line or None) for
        the item whose header starts at or after line k (attributes first). Before any clause the body's brace is
        the first `{` outside parentheses; once a clause (`requires`, `ensures`, ...) has begun it is a `{` that
        begins or ends a line indented less than the clauses (clause expressions are indented deeper)."""
        t = k
        while t < n and (lines[t].strip().startswith('#[') or not lines[t].strip()):
            t += 1
        hdr = t
        ind = len(lines[hdr]) - len(lines[hdr].lstrip())
        d = 0; cd = 0; clause = None
        while t < n:
            st = lines[t].strip()
            li = len(lines[t]) - len(lines[t].lstrip())
            if st and d <= 0 and cd == 0 and CLAUSE.match(st) and clause is None:
                clause = t
            if clause is not None and st and t > clause and (ANY_FN.match(st) or GHOST_FN.match(st) or (st.startswith('}') and li < ind and cd == 0)):
                warn.append('%s:%d clause overrun at %d' % (path, hdr + 1, t + 1))
                return None, t - 1, clause
            for ch in lines[t]:
                if ch in '([': d += 1
                elif ch in ')]': d -= 1
                elif ch == ';' and d <= 0 and cd == 0:
                    return None, t, clause
                elif ch == '{' and d <= 0:
                    if clause is not None and not (cd == 0 and li < ind + 4 and (st.startswith('{') or st.endswith('{'))):
                        cd += 1; continue
                    return t, block_end(t), clause
                elif ch == '}' and d <= 0 and clause is not None:
                    cd -= 1
            t += 1
        return None, n - 1, clause

    def item_end(k):
        """The last line of the item (fn / impl / mod) starting at or after line k."""
        return find_body(k)[1]

    def exec_fn(k, base):
        """An exec function: signature lines are `base`, clause lines and ghost parameters proof, the body
        classified line by line."""
        bo, e, clause = find_body(k)
        last = bo if bo is not None else e
        for t in range(k, last + 1):
            st = lines[t].strip()
            if not st:
                continue
            if (clause is not None and t >= clause) or re.match(r'^(Ghost|Tracked)\(', st) or re.match(r'^\w+\s*:\s*(Ghost|Tracked)<', st):
                kind[t] = 'proof'
            else:
                kind[t] = base
        if bo is None:
            return e + 1
        if lines[bo].strip().startswith('{') or clause is None:
            kind[bo] = base
        if e > bo:
            body(bo + 1, e - 1, base)
            if lines[e].strip() and kind[e] is None:
                kind[e] = base
        return e + 1

    body(0, n - 1, 'impl')
    out = []
    for i in range(n):
        k = kind[i]
        if k in (None, 'neutral', 'excluded'):
            out.append(None if k != 'excluded' else 'excluded'); continue
        if not inside[i] and k == 'impl':
            k = 'unverified'
        out.append('impl' if k == 'import' else k)
    return out


def sloc(path):
    return sum(1 for l in lex(open(path).read()) if l.strip())


def split_spec_file(path):
    """(spec lines, proof lines) of a spec file: proof functions are safety proof, the rest is spec."""
    lines = lex(open(path).read())
    n = len(lines); proof = [False] * n
    i = 0
    while i < n:
        s = lines[i].strip()
        if re.match(r'^(pub(\([^)]*\))?\s+)?(broadcast\s+)?proof\s+fn\b', s):
            # include the attributes right above
            a = i
            while a > 0 and lines[a - 1].strip().startswith('#['):
                a -= 1
            d = 0; seen = False; j = i; e = n - 1; pd = 0
            for j in range(i, n):
                done = False
                for ch in lines[j]:
                    if ch in '([': pd += 1
                    elif ch in ')]': pd -= 1
                    elif ch == '{' and pd <= 0: d += 1; seen = True
                    elif ch == '}' and pd <= 0: d -= 1
                    elif ch == ';' and pd <= 0 and not seen: done = True; break
                if done or (seen and d <= 0):
                    e = j; break
            for t in range(a, e + 1): proof[t] = True
            i = e + 1; continue
        i += 1
    sp = sum(1 for i in range(n) if lines[i].strip() and not proof[i])
    pr = sum(1 for i in range(n) if lines[i].strip() and proof[i])
    return sp, pr


def measure(name, c):
    r = dict(spec=0, safety=0, instance=0, proof=0, impl=0, trusted=0, unverified=0, files=0)
    if isinstance(c['spec'], str):
        r['shares'] = c['spec']
    else:
        for f in files(c['spec']):
            s, p = split_spec_file(f); r['spec'] += s; r['safety'] += p
        for f in files(c['safety']): r['safety'] += sloc(f)
        for f in files(c['instance']): r['instance'] += sloc(f)
    root = c['port']
    allf = files(['**'], root)
    excl = set(files(c['exclude'], root))
    prf = set(files(c['proof'], root)); tr = set(files(c['trusted'], root)); alg = set(files(c.get('algorithm', []), root))
    per = {}
    for f in allf:
        if f in excl: continue
        r['files'] += 1
        if f in alg:
            r['algorithm'] = r.get('algorithm', 0) + sloc(f); r['safety'] += sloc(f); continue
        ks = classify_port_file(f, 'proof' if f in prf else ('trusted' if f in tr else None))
        cnt = {}
        for k in ks:
            if k and k != 'excluded': cnt[k] = cnt.get(k, 0) + 1
        for k, v in cnt.items(): r[k] += v
        per[os.path.relpath(f, root)] = cnt
    r['per_file'] = per
    return r


def library():
    out = {}
    for cat, mods in LIBRARY.items():
        ps = ['src/protocol/ghost_log_%s.rs' % m for m in mods]
        miss = [p for p in ps if not os.path.exists(p)]   # a branch older than the library (tikv-txn lacks `group`)
        if miss: print('library: not in this tree:', miss, file=sys.stderr)
        ps = [p for p in ps if p not in miss]
        out[cat] = dict(physical=sum(sum(1 for _ in open(p)) for p in ps), sloc=sum(sloc(p) for p in ps))
    return out


def main():
    res = {k: measure(k, c) for k, c in CASES.items()}
    for k, r in res.items():
        if 'shares' in r:
            for x in ('spec', 'safety', 'instance'): r[x] = res[r['shares']][x]
    lib = library()
    if WARN:
        print('warnings:', len(WARN), WARN[:20], file=sys.stderr)
    print('| Case | Spec | Safety proof | Instance | Impl-side proof | Proof (instance + impl-side) | Impl (verified exec) | Trusted | Ported, unverified |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|')
    for k, r in res.items():
        sh = ' (shared with %s)' % r['shares'] if 'shares' in r else ''
        print('| %s | %d%s | %d%s | %d%s | %d | %d | %d | %d | %d |' % (k, r['spec'], sh, r['safety'], sh, r['instance'], sh, r['proof'],
                                                                  r['proof'] + r['instance'], r['impl'], r['trusted'], r['unverified']))
    print()
    print('| Library | Physical lines | SLOC |')
    print('|---|---:|---:|')
    for cat, v in lib.items(): print('| %s | %d | %d |' % (cat, v['physical'], v['sloc']))
    print('| Total | %d | %d |' % (sum(v['physical'] for v in lib.values()), sum(v['sloc'] for v in lib.values())))
    if '--json' in sys.argv:
        json.dump(dict(cases=res, library=lib), open(sys.argv[sys.argv.index('--json') + 1], 'w'), indent=1)


if __name__ == '__main__':
    main()
