#!/usr/bin/env python3
"""The common library and the four instances (raft-rs, Mako, libp2p-kad, Timely) by lines and items,
for docs/ghost-log/theory/library-audit.md. Reads parse_vir.py output for the main crate (funcs.json)
and for the Mako crate (mako-funcs.json); the per-case role splits come from glue_families.py,
mako_measure.py, kad_measure.py and timely_measure.py, which this script does not repeat.

Usage (from the repository root):  S=<dir with funcs.json, mako-funcs.json> python3 scripts/locality/audit_refinement.py
"""
import json, os, re, collections, glob
S=os.environ.get('S', '.')
main=json.load(open(S+'/funcs.json')); mako=json.load(open(S+'/mako-funcs.json'))
def lines(path): return sum(1 for _ in open(path))
def items(fs, pred):
    sel=[f for f in fs if pred(f) and 'line_lo' in f]
    c=collections.Counter(f['mode'] for f in sel)
    decl=sum(1 for f in sel if 'TraitMethodDecl' in (f.get('kind') or ''))
    traits=len({re.search(r':trait_path (\S+)', f['kind']).group(1) for f in sel if 'TraitMethodDecl' in (f.get('kind') or '')})
    # lines covered by items, as a union per file (a macro-expanded item may report a span that is not its own)
    cov=collections.defaultdict(set)
    for f in sel:
        if f['line_hi']-f['line_lo'] < 400: cov[f['file']].update(range(f['line_lo'], f['line_hi']+1))
    ext=sum(len(v) for v in cov.values())
    return dict(n=len(sel), spec=c['Spec'], proof=c['Proof'], exec=c['Exec'], decls=decl, traits=traits, ext=ext)
def mod(prefix): return lambda f: (f.get('module') or '')==prefix or (f.get('module') or '').startswith(prefix+'::')
print('=== A. the common library (src/protocol/ghost_log_*.rs)')
tot=collections.Counter()
for m in ['core','local','node','certs','wire','outputs','segs','compose','bind','defer']:
    p='src/protocol/ghost_log_%s.rs'%m; r=items(main, mod('lib::protocol::ghost_log_'+m)); r['file']=lines(p)
    print('  %-9s file %5d  in-items %5d  items %3d (spec %3d proof %3d exec %2d; trait decls %2d in %d traits)' % (m, r['file'], r['ext'], r['n'], r['spec'], r['proof'], r['exec'], r['decls'], r['traits']))
    for k in ('file','ext','n','spec','proof','exec','decls'): tot[k]+=r[k]
print('  total     file %5d  in-items %5d  items %3d (spec %3d proof %3d exec %2d; trait decls %2d)' % (tot['file'],tot['ext'],tot['n'],tot['spec'],tot['proof'],tot['exec'],tot['decls']))
print('=== B. protocol-side instances and the composition instances')
for label,fs,pred,path in [
  ('Raft ghost_log.rs', main, mod('lib::protocol::Raft::ghost_log'), 'src/protocol/Raft/ghost_log.rs'),
  ('Raft ghost_log_fields.rs (generated)', main, mod('lib::protocol::Raft::ghost_log_fields'), 'src/protocol/Raft/ghost_log_fields.rs'),
  ('Raft ghost_log_compose.rs', main, mod('lib::protocol::Raft::ghost_log_compose'), 'src/protocol/Raft/ghost_log_compose.rs'),
  ('Kademlia ghost_log.rs', main, mod('lib::protocol::Kademlia::ghost_log'), 'src/protocol/Kademlia/ghost_log.rs'),
  ('Kademlia compose.rs', main, mod('lib::protocol::Kademlia::compose'), 'src/protocol/Kademlia/compose.rs'),
  ('Timely worker.rs', main, mod('lib::protocol::Timely::worker'), 'src/protocol/Timely/worker.rs'),
  ('Timely ghost_log.rs', main, mod('lib::protocol::Timely::ghost_log'), 'src/protocol/Timely/ghost_log.rs'),
  ('Timely ghost_log_compose.rs', main, mod('lib::protocol::Timely::ghost_log_compose'), 'src/protocol/Timely/ghost_log_compose.rs'),
  ('timely glog.rs (bridge)', main, mod('lib::ports::timely::glog'), 'src/ports/timely/glog.rs'),
  ('raft-rs compose_bridge.rs', main, lambda f: (f.get('file') or '').endswith('ports/raftrs/compose_bridge.rs'), 'src/ports/raftrs/compose_bridge.rs'),
  ('raft-rs certs.rs', main, mod('lib::ports::raftrs::certs'), 'src/ports/raftrs/certs.rs'),
  ('raft-rs outputs.rs', main, mod('lib::ports::raftrs::outputs'), 'src/ports/raftrs/outputs.rs'),
  ('raft-rs alpha.rs', main, mod('lib::ports::raftrs::alpha'), 'src/ports/raftrs/alpha.rs'),
  ('raft-rs coupling.rs', main, mod('lib::ports::raftrs::coupling'), 'src/ports/raftrs/coupling.rs'),
  ('kad transport.rs (trusted)', main, mod('lib::ports::kad::transport'), 'src/ports/kad/transport.rs'),
  ('kad outputs.rs (K3-10)', main, mod('lib::ports::kad::outputs'), 'src/ports/kad/outputs.rs'),
  ('Kademlia defer.rs (K3-11)', main, mod('lib::protocol::Kademlia::defer'), 'src/protocol/Kademlia/defer.rs'),
  ('Mako coupling.rs + surface/', mako, lambda f: (f.get('module') or '').startswith(('lib::coupling', 'lib::surface')), 'src/ports/mako/core/src/coupling.rs'),
]:
    r=items(fs,pred); print('  %-38s file %5d  in-items %5d  items %3d (spec %3d proof %3d exec %2d)' % (label, lines(path), r['ext'], r['n'], r['spec'], r['proof'], r['exec']))
print('=== C. action-discharge lines at the sites (exec files): ghost lines naming an action lemma or the close/step vocabulary')
def extents(fs, filepred):
    gi=collections.defaultdict(set)
    for f in fs:
        if 'line_lo' in f and f['mode'] in ('Spec','Proof') and filepred(f.get('file','')): gi[f['file']].update(range(f['line_lo'],f['line_hi']+1))
    return gi
def scan(files, gi, rx, root):
    n=0; per=collections.Counter()
    for p in files:
        rel=os.path.relpath(p, '.')
        for i,ln in enumerate(open(p).read().split('\n'),1):
            if i in gi.get(rel,set()): continue
            if rx.search(ln): n+=1; per[os.path.relpath(p,root)]+=1
    return n, per
# raft-rs: the coupling layer's action lemmas = proof fns whose contract names a spec action (L*) or action_holds
SPEC_ACTIONS={f['path'] for f in main if (f.get('module') or '').startswith('lib::protocol::Raft') and not (f.get('module') or '').startswith('lib::protocol::Raft::ghost_log') and re.match(r'L[A-Z]', f['path'].split('::')[-1])}
def crefs(f): s=f['sections']; return set(s.get('require',[]))|set(s.get('ensure',[]))|set(s.get('returns',[]))
GLUE={'coupling','certs','outputs','alpha','rankidx', 'surface'}
rr=[f for f in main if (f.get('module') or '').startswith('lib::ports::raftrs') and len((f['module']).split('::'))>3 and f['module'].split('::')[3] in GLUE and f['mode']=='Proof' and (crefs(f)&SPEC_ACTIONS or any(r.endswith(('::action_holds','::segment_refines')) for r in crefs(f)))]
names=sorted({f['path'].split('::')[-1] for f in rr})
rx=re.compile(r'\b(' + '|'.join(map(re.escape,names)) + r'|close_seg|settle|action_holds)\b')
files=[p for p in glob.glob('src/ports/raftrs/**/*.rs', recursive=True) if os.path.basename(p) not in ('coupling.rs','certs.rs','outputs.rs','alpha.rs','compose_bridge.rs','shims.rs','mod.rs','rankidx.rs')]
n,per=scan(files, extents(main, lambda f: f.startswith('src/ports/raftrs')), rx, 'src/ports/raftrs'); print('  raft-rs  %4d lines (%d action lemmas + close_seg/settle)  top: %s' % (n, len(names), per.most_common(4)))
MAKO_ACT='lemma_new_ginv lemma_load_config lemma_step_aside lemma_step_aside_ginv lemma_same_view_ginv lemma_client_request_ginv lemma_step_down_seg lemma_vote_group lemma_timeout_ginv lemma_become_leader lemma_settle_step_down lemma_settle_won lemma_settle_aside lemma_fae_seg lemma_append_entries lemma_recv_step_down lemma_har_ginv lemma_reply_stutter lemma_advance_ginv lemma_same_fields_ginv lemma_rebuild_ginv lemma_grant_groups lemma_fae_groups lemma_send_segs lemma_tick_sends_push lemma_comp_logs lemma_comp_logs_prev lemma_settle_quorum lemma_commit_quorum'.split()
rx=re.compile(r'\b(' + '|'.join(MAKO_ACT) + r')\b')
files=[p for p in glob.glob('src/ports/mako/core/src/*.rs') if os.path.basename(p)!='coupling.rs']  # surface/ is coupling-side, not here
n,per=scan(files, extents(mako, lambda f: 'mako' in f or f.endswith('.rs')), rx, 'src/ports/mako/core/src'); print('  Mako     %4d lines (%d action/batching/protocol lemmas)  top: %s' % (n, len(MAKO_ACT), per.most_common(4)))
kl=sorted({f['path'].split('::')[-1] for f in main if (f.get('module') or '') in ('lib::ports::kad::table_log','lib::ports::kad::query_log') and f['mode']=='Proof'})
rx=re.compile(r'\b(' + '|'.join(map(re.escape,kl)) + r')\b|snode::|action_holds|full_seg|lemma_close|close_label')
files=[p for p in glob.glob('src/ports/kad/**/*.rs', recursive=True) if os.path.relpath(p,'src/ports/kad') not in ('view.rs','reply.rs','table_log.rs','query_log.rs') and not p.endswith('behaviour/test.rs') and '/shims/' not in p]
n,per=scan(files, extents(main, lambda f: f.startswith('src/ports/kad')), rx, 'src/ports/kad'); print('  kad      %4d lines (%d segment lemmas + snode/full_seg/close)  top: %s' % (n, len(kl), per.most_common(4)))
tl=sorted({f['path'].split('::')[-1] for f in main if (f.get('module') or '')=='lib::ports::timely::refine' and f['mode']=='Proof'})
rx=re.compile(r'\b(' + '|'.join(map(re.escape,tl)) + r')\b|local_step|lemma_action_seg|recv_segs|lemma_seg_facts|action_seg\(')
files=[p for p in glob.glob('src/ports/timely/**/*.rs', recursive=True) if os.path.relpath(p,'src/ports/timely') not in ('glog.rs','alpha.rs','refine.rs','outputs.rs','outview.rs','acyclic.rs','shims.rs','mod.rs')]
n,per=scan(files, extents(main, lambda f: f.startswith('src/ports/timely')), rx, 'src/ports/timely'); print('  Timely   %4d lines (%d refine.rs lemmas + local_step/action_seg)  top: %s' % (n, len(tl), per.most_common(4)))
