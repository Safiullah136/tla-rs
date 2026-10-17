#!/usr/bin/env python3
"""The libp2p-kad node port's proof by the raft-rs accounting (as mako_measure.py does for Mako): the
port's own proof modules (view, reply, table_log, query_log) by function role over VIR extents, the exec
files (the ported rust-libp2p code) by line, each ghost line refinement-related or ordinary by the names
it uses, the protocol-side ghost-log instance, and the covered exec code.

Usage (from the repository root, on the libp2p-kad branch):
  verus --crate-type=dylib src/lib.rs --no-verify --log vir --log vir-option=no_type
  python3 scripts/locality/parse_vir.py .verus-log/crate.vir <dir>/kad-funcs.json
  S=<dir> python3 scripts/locality/kad_measure.py
"""
import json, re, collections, os
S=os.environ.get('S', os.path.dirname(os.path.abspath(__file__)))
ROOT='src/ports/kad/'
fns=[f for f in json.load(open(S+'/kad-funcs.json')) if (f['module'] or '').startswith('lib::ports::kad')]
name=lambda f: f['path'].split('::')[-1]
fname=lambda f: f['file'].split('src/ports/kad/')[-1]
COUPLING=['views.rs','views_gen.rs','couple.rs','reply.rs','table_log.rs','query_log.rs','outputs.rs']  # [K3-10] outputs.rs: the application-event binding; [A16] surface/{views,views_gen,couple}.rs
SHIMS_PREFIX='shims/'
TRUSTED=['transport.rs']
# ---- A. the port's own proof modules, by role
def role(f):
    n=name(f); fn=fname(f); m=f['mode']
    if fn in ('view.rs','views.rs','views_gen.rs'): return 'views' if m=='Spec' else 'view algebra'  # [A16] surface/views.rs
    if fn=='couple.rs': return 'coupling predicates'
    if fn=='reply.rs': return 'views (the reply)' if m=='Spec' else 'view algebra (the reply)'
    if fn in ('table_log.rs','query_log.rs'):
        if m=='Spec': return 'segment shapes'
        return 'segment lemmas'
    if fn=='outputs.rs': return 'output binding (events)'
    return 'other'
A=collections.Counter(); An=collections.Counter()
for f in fns:
    if fname(f) in COUPLING:
        n=f['line_hi']-f['line_lo']+1; A[role(f)]+=n; An[role(f)]+=1
print('=== A. the port\'s own proof modules (view, reply, table_log, query_log), by role (VIR extents)')
tot=sum(A.values())
for k,v in sorted(A.items(), key=lambda x:-x[1]): print('  %-28s %5d lines %3d items' % (k,v,An[k]))
print('  total in items', tot, '; files', sum(sum(1 for _ in open(ROOT+c)) for c in COUPLING))
# ---- B. the exec files, by line
import glob
EXEC=[p for p in glob.glob(ROOT+'**/*.rs', recursive=True)]
EXEC=[p for p in EXEC if not p.endswith('behaviour/test.rs') and os.path.relpath(p,ROOT) not in COUPLING]
ghost_items={}
for f in fns:
    fn=fname(f)
    if f['mode'] in ('Spec','Proof'):
        ghost_items.setdefault(fn,set()).update(range(f['line_lo'],f['line_hi']+1))
DIRECT=re.compile(r'gl::|\bglog\b|\bgcfg\b|\bgnow\b|\bgrec\b|\bgqueries\b|\bgtab\b|node_view|\binv\(\)|\.inv\b|spec::|snode::|\breplay\b|log_inv|fully_closed|_seg\b|apply_sets|Field::|table_inv|query_inv|live_ok|puts_ok|waits_ok|gnext_seq|gpending|gissued|goutputs|gmanual|gtouched|table_of|touched_ok|queries_view|_view\b|rank_of|key_of|model_cfg|gid\(\)|lemma_[a-z_]*(seg|log|view|frame)|Kademlia::')
CLAUSE=re.compile(r'^\s*(requires|ensures|invariant|decreases|returns|recommends|invariant_except_break)\b')
tot=collections.Counter(); per=collections.defaultdict(collections.Counter)
for p in EXEC:
    fn=os.path.relpath(p,ROOT); lines=open(p).read().split('\n'); gi=ghost_items.get(fn,set())
    kindfile='shims' if fn.startswith(SHIMS_PREFIX) or fn in TRUSTED else 'exec'
    state='exec'; depth=0; direct_block=[]; cfg_ghost=False; block_direct=False; i=0
    while i<len(lines):
        ln=lines[i]; s=ln.strip(); i+=1; lineno=i
        if s=='' or s.startswith('//'): tot['neutral']+=1; continue
        if lineno in gi:
            kind='ghost items'; tot[kind]+=1; per[fn][kind+('_direct' if DIRECT.search(ln) else '_ord')]+=1; continue
        if s.startswith('#[cfg(verus_keep_ghost)]'): cfg_ghost=True; tot['ghost fields']+=1; per[fn]['ghost fields']+=1; continue
        if cfg_ghost: cfg_ghost=False; tot['ghost fields']+=1; per[fn]['ghost fields']+=1; continue
        if re.match(r'^\s*\w+: Ghost<', ln): tot['ghost fields']+=1; per[fn]['ghost fields']+=1; continue
        if s.startswith('#[verifier'): tot['contract']+=1; per[fn]['contract_ord']+=1; continue
        if state=='exec':
            if CLAUSE.match(s): state='contract'; depth=0; direct_block=[]
            elif s.startswith('proof {') or s=='proof': state='proof'; depth=0; block_direct=bool(DIRECT.search(s))
            elif s.startswith('assert') or s.startswith('let ghost') or s.startswith('let tracked') or ('= Ghost(' in s and 'fn ' not in s):
                state='assert'; depth=0; block_direct=bool(DIRECT.search(s))
        if state=='contract':
            d=DIRECT.search(ln) is not None
            opens=ln.count('{')-ln.count('}')
            if depth==0 and s=='{':
                state='exec'; tot['neutral']+=1; continue
            sub='direct' if (d or any(direct_block)) else 'ord'
            tot['contract']+=1; per[fn]['contract_'+sub]+=1
            if opens>0: direct_block.extend([d]*opens)
            elif opens<0:
                for _ in range(-opens):
                    if direct_block: direct_block.pop()
            depth=max(0,depth+opens); continue
        if state in ('proof','assert'):
            opens=ln.count('{')-ln.count('}')
            if DIRECT.search(ln): block_direct=True
            rec=('glog' in ln and '=' in ln and '==' not in ln) or ('gl::lemma_' in ln) or ('log_lookup(' in ln or 'log_maint(' in ln or 'log_new_query(' in ln) or ('.glog = Ghost(' in ln)
            kind='recording' if rec else 'proof'
            sub='direct' if (block_direct or DIRECT.search(ln)) else 'ord'
            tot[kind]+=1; per[fn][kind+'_'+sub]+=1
            depth+=opens
            if state=='assert' and depth<=0 and (s.endswith(';') or not s.endswith('{')): state='exec'
            elif state=='proof' and depth<=0 and opens!=0: state='exec'
            continue
        tot[kindfile]+=1; per[fn][kindfile]+=1
print('=== B. the exec files (the ported code; shims and transport counted apart), by line')
for k in ['exec','shims','contract','proof','recording','ghost items','ghost fields','neutral']: print('  %-14s %6d' % (k,tot[k]))
g=sum(v for k,v in tot.items() if k not in ('exec','shims','neutral')); print('  ghost total', g)
dsum=collections.Counter()
for fn,c in per.items():
    for k,v in c.items():
        if k.endswith('_direct'): dsum['direct:'+k[:-7]]+=v
        elif k.endswith('_ord'): dsum['ordinary:'+k[:-4]]+=v
print('  refinement-related (direct) vs ordinary:')
for k,v in sorted(dsum.items()): print('    %-26s %6d' % (k,v))
print('  per file (top):')
for fn,c in sorted(per.items(), key=lambda x:-(sum(v for k,v in x[1].items() if k not in ('exec','shims')))):
    gh=sum(v for k,v in c.items() if k not in ('exec','shims')); 
    if gh<40: continue
    print('    %-26s exec %5d  ghost %5d  (direct %4d)' % (fn, c['exec']+c['shims'], gh, sum(v for k,v in c.items() if k.endswith('_direct'))))
# ---- C. covered code
ex=[f for f in fns if f['mode']=='Exec' and fname(f) not in COUPLING and not fname(f).startswith(SHIMS_PREFIX) and fname(f)!='behaviour/test.rs']
print('=== C. exec functions', len(ex), 'verified bodies', sum(1 for f in ex if f['has_body'] and not f['external_body']), 'external_body', sum(1 for f in ex if f['external_body']), 'lines', sum(f['line_hi']-f['line_lo']+1 for f in ex if f['external_body']))
