import sys, os, re, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sigs import parse
UP='third_party/raft-rs/src'; PO='src/ports/raftrs'
FILES=['raw_node.rs','raft.rs','raft_log.rs','log_unstable.rs','storage.rs','config.rs','errors.rs','read_only.rs','status.rs','util.rs',
       'tracker.rs','tracker/progress.rs','tracker/inflights.rs','tracker/state.rs','quorum.rs','quorum/majority.rs','quorum/joint.rs',
       'confchange.rs','confchange/changer.rs','confchange/restore.rs']
def impl_key(impl):
    if not impl: return '-'
    s=re.sub(r'^impl\s*(<[^>]*(<[^>]*>[^>]*)*>)?\s*','',impl)
    s=re.sub(r'<.*','',s)  # drop generics
    s=re.sub(r'\s+',' ',s).strip()
    return s
def norm_sig(sig):
    s=sig
    s=re.sub(r'->\s*\((\w+)\s*:\s*(.*)\)\s*$', r'-> \2', s)  # named returns
    s=re.sub(r'\bpub(\([^)]*\))?\s+','',s)
    s=re.sub(r'crate::ports::raftrs::','crate::',s)
    s=re.sub(r'\s+',' ',s).replace('( ','(').replace(' )',')').replace(', )',')').replace(',)',')')
    return s.strip()
rows=[]
for f in FILES:
    u=[d for d in parse(os.path.join(UP,f)) if d['mode'] not in ('spec','proof')] if os.path.exists(os.path.join(UP,f)) else []
    p=[d for d in parse(os.path.join(PO,f)) if d['mode'] not in ('spec','proof')] if os.path.exists(os.path.join(PO,f)) else []
    pk={}
    for d in p: pk.setdefault((impl_key(d['impl']),d['name']),[]).append(d)
    seen=set()
    for d in u:
        k=(impl_key(d['impl']),d['name'])
        if not d['vis'].startswith('pub') and ' for ' not in (d['impl'] or ''): continue
        if d['vis']!='pub' and ' for ' not in (d['impl'] or ''): continue  # pub(crate) skipped
        q=pk.get(k,[])
        if q:
            q=q[0]; seen.add(k)
            same = norm_sig(d['sig'])==norm_sig(q['sig'])
            rows.append(dict(file=f,impl=k[0],name=k[1],uline=d['line'],pline=q['line'],usig=norm_sig(d['sig']),psig=norm_sig(q['sig']),same=same,ext=q['ext'],inv=q['inv'],req=q['req'],pvis=q['vis']))
        else:
            rows.append(dict(file=f,impl=k[0],name=k[1],uline=d['line'],pline=None,usig=norm_sig(d['sig']),psig=None,same=False,ext=False,inv=None,req='',pvis=''))
    for k,qs in pk.items():
        if k in seen: continue
        q=qs[0]
        if q['vis']!='pub' and ' for ' not in (q['impl'] or ''): continue
        # was it non-pub upstream?
        upriv=[d for d in u if (impl_key(d['impl']),d['name'])==k]
        rows.append(dict(file=f,impl=k[0],name=k[1],uline=upriv[0]['line'] if upriv else None,pline=q['line'],usig=norm_sig(upriv[0]['sig']) if upriv else None,psig=norm_sig(q['sig']),same=None,ext=q['ext'],inv=q['inv'],req=q['req'],pvis=q['vis'],uvis=upriv[0]['vis'] if upriv else 'absent'))
json.dump(rows, open(sys.argv[1],'w'), indent=0)
print(len(rows))
