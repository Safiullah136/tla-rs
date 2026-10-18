#!/usr/bin/env python3
"""The Timely port's proof by the raft-rs accounting (as mako_measure.py and kad_measure.py do): the
port's own proof modules by function role over VIR extents, the exec files (the ported timely code) by
line, each ghost line refinement-related or ordinary by the names it uses, and the covered exec code.
Usage (from the repository root, on the Timely branch):
  verus --crate-type=dylib src/lib.rs --no-verify --log vir --log vir-option=no_type
  python3 scripts/locality/parse_vir.py .verus-log/crate.vir <dir>/timely-funcs.json
  S=<dir> python3 scripts/locality/timely_measure.py
"""
import json, re, collections, os, glob
S=os.environ.get('S', os.path.dirname(os.path.abspath(__file__)))
ROOT='src/ports/timely/'
fns=[f for f in json.load(open(S+'/timely-funcs.json')) if (f['module'] or '').startswith('lib::ports::timely')]
name=lambda f: f['path'].split('::')[-1]
fname=lambda f: f['file'].split('src/ports/timely/')[-1]
COUPLING=['glog.rs','alpha.rs','refine.rs','outputs.rs','outview.rs','acyclic.rs','views.rs','views_gen.rs','scope.rs','scope_gen.rs','couple.rs','bindings.rs']  # [A16] surface/  # [R7] compose.rs/compose_env.rs moved to src/protocol/Timely (measured by audit_refinement.py)
SHIMS=['shims.rs']
# ---- A. the port's own proof modules, by role
def role(f):
    fn=fname(f); m=f['mode']; n=name(f)
    if fn=='glog.rs': return 'bridge: receives (spec)' if m=='Spec' else 'bridge: receives (proof)'  # [R7] the instance itself is protocol-side
    if fn in ('alpha.rs','views.rs','views_gen.rs'): return 'views (spec)' if m=='Spec' else 'views: laws and algebra'  # [A16] the spec functions are in surface/
    if fn in ('scope.rs','scope_gen.rs'): return 'scope: the laws'
    if fn=='couple.rs': return 'coupling: logs'
    if fn=='bindings.rs': return 'output view (spec)' if m=='Spec' else 'output view: lemmas'
    if fn=='refine.rs': return 'action lemmas: definitions' if m=='Spec' else 'action lemmas'
    return 'output tables and the gate (D4/D7/G1)'
A=collections.Counter(); An=collections.Counter()
for f in fns:
    if fname(f) in COUPLING:
        n=f['line_hi']-f['line_lo']+1; A[role(f)]+=n; An[role(f)]+=1
print('=== A. the port\'s own proof modules (glog bridge, alpha, refine, outputs, outview, acyclic), by role (VIR extents)')
tot=sum(A.values())
for k,v in sorted(A.items(), key=lambda x:-x[1]): print('  %-44s %5d lines %3d items' % (k,v,An[k]))
print('  total in items', tot, '; files', sum(sum(1 for _ in open(ROOT+c)) for c in COUPLING))
# ---- B. the exec files, by line
EXEC=[p for p in glob.glob(ROOT+'**/*.rs', recursive=True) if os.path.relpath(p,ROOT) not in COUPLING and os.path.relpath(p,ROOT)!='mod.rs']
ghost_items={}
for f in fns:
    fn=fname(f)
    if f['mode'] in ('Spec','Proof'):
        ghost_items.setdefault(fn,set()).update(range(f['line_lo'],f['line_hi']+1))
DIRECT=re.compile(r'gl::|\bglog\b|lview\(\)|\blogs\(\)|logs_core|outputs_ok|scope_out_ok|spec_log\(\)|spec_views\(\)|spec_told|told_at|action_seg|recv_segs|refines\(\)|reachable\(\)|pconfig_of|dataflow_of|local_step|local_run|LAction|LView|init_view|init_lview|consts\(\)|spec_records|view_exact|\bgate\(\)|zmset_of|batch_msg|pending_view|pushed_view|pushes_since|frontier_mset|frontier_changes|cm_all|spec_propagate_all|propagate_behavior|propagate_chain|structural\(|same_view|view_frame|lemma_[a-z_]*(seg|log|view|frame|run|cm|behavior|told|mark)|exact@|guarded@|tables_ok|records@|out_view|outs_since|table_sound|table_complete|tables_of|tables_exact|acyclic@')
CLAUSE=re.compile(r'^\s*(requires|ensures|invariant|decreases|returns|recommends|invariant_except_break)\b')
tot=collections.Counter(); per=collections.defaultdict(collections.Counter); fields=collections.Counter()
for p in EXEC:
    fn=os.path.relpath(p,ROOT); lines=open(p).read().split('\n'); gi=ghost_items.get(fn,set())
    kindfile='shims' if fn in SHIMS else 'exec'
    state='exec'; depth=0; direct_block=[]; block_direct=False; i=0
    while i<len(lines):
        ln=lines[i]; s=ln.strip(); i+=1; lineno=i
        if s=='' or s.startswith('//'): tot['neutral']+=1; continue
        if lineno in gi:
            kind='ghost items'; tot[kind]+=1; per[fn][kind+('_direct' if DIRECT.search(ln) else '_ord')]+=1; continue
        if re.match(r'^\s*(pub )?\w+: Ghost<', ln): tot['ghost fields']+=1; per[fn]['ghost fields']+=1; fields[fn]+=1; continue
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
            rec=('.log = Ghost(' in ln) or ('gl::lemma_' in ln) or ('self.log@' in ln and '= Ghost(' in ln)
            kind='recording' if rec else 'proof'
            sub='direct' if (block_direct or DIRECT.search(ln)) else 'ord'
            tot[kind]+=1; per[fn][kind+'_'+sub]+=1
            depth+=opens
            if state=='assert' and depth<=0 and (s.endswith(';') or not s.endswith('{')): state='exec'
            elif state=='proof' and depth<=0 and opens!=0: state='exec'
            continue
        tot[kindfile]+=1; per[fn][kindfile]+=1
print('=== B. the exec files (the ported code; the shims counted apart), by line')
for k in ['exec','shims','contract','proof','recording','ghost items','ghost fields','neutral']: print('  %-14s %6d' % (k,tot[k]))
g=sum(v for k,v in tot.items() if k not in ('exec','shims','neutral')); print('  ghost total', g)
dsum=collections.Counter()
for fn,c in per.items():
    for k,v in c.items():
        if k.endswith('_direct'): dsum['direct:'+k[:-7]]+=v
        elif k.endswith('_ord'): dsum['ordinary:'+k[:-4]]+=v
print('  refinement-related (direct) vs ordinary:')
for k,v in sorted(dsum.items()): print('    %-26s %6d' % (k,v))
print('  ghost fields per file:', dict(fields))
print('  per file (top):')
for fn,c in sorted(per.items(), key=lambda x:-(sum(v for k,v in x[1].items() if k not in ('exec','shims')))):
    gh=sum(v for k,v in c.items() if k not in ('exec','shims'))
    if gh<40: continue
    print('    %-30s exec %5d  ghost %5d  (direct %4d)' % (fn, c['exec']+c['shims'], gh, sum(v for k,v in c.items() if k.endswith('_direct'))))
# ---- C. covered code
ex=[f for f in fns if f['mode']=='Exec' and fname(f) not in COUPLING and fname(f) not in SHIMS]
print('=== C. exec functions', len(ex), 'verified bodies', sum(1 for f in ex if f['has_body'] and not f['external_body']), 'external_body', sum(1 for f in ex if f['external_body']), 'lines', sum(f['line_hi']-f['line_lo']+1 for f in ex if f['external_body']))
