import json, re, sys
rows=json.load(open(sys.argv[1]))
NOTES={}
STATUS={}
exec(open(sys.argv[2]).read())  # defines NOTES[(file, impl, name)] = text
def req_names(req):
    if not req: return ''
    names=[]
    for m in re.finditer(r'(?:\.|::|\b)([a-z_][a-z0-9_]*)\(', req):
        n=m.group(1)
        if n in ('old','unwrap','len','contains','contains_key','spec_metadata','to_set','subset_of','is_some','is_none','requires','ensures','get','view'): continue
        if n not in names: names.append(n)
    s=', '.join('`%s`'%n for n in names[:6])
    if not names:
        s='`'+req[:60].replace('|','\\|')+('...' if len(req)>60 else '')+'`'
    elif len(names)>6: s+=', ...'
    return s
def esc(s): return (s or '').replace('|','\\|')
groups=json.loads(sys.argv[3])
for title, files, impls in groups:
    print('\n#### '+title+'\n')
    print('| Item | Upstream | Port | Status | Signature (upstream; port if different) | Port: requires (runtime-unchecked) / flags | Notes |')
    print('|---|---|---|---|---|---|---|')
    for r in rows:
        if r['file'] not in files: continue
        if impls and r['impl'] not in impls: continue
        st = 'removed' if r['pline'] is None else ('port-only' if r['same'] is None else ('same' if r['same'] else 'differs'))
        if st=='port-only' and r.get('uvis') not in (None,'absent'): st='port-only (was %s)'%(r.get('uvis') or 'private')
        up = 'third_party/raft-rs/src/%s:%s'%(r['file'],r['uline']) if r['uline'] else '-'
        po = 'src/ports/raftrs/%s:%s'%(r['file'],r['pline']) if r['pline'] else '-'
        sig = '`%s`'%esc(r['usig']) if r['usig'] else ''
        if st in ('differs',) : sig += '<br>port: `%s`'%esc(r['psig'])
        if st.startswith('port-only'): sig = '`%s`'%esc(r['psig'])
        flags=[]
        if r['pline'] is not None:
            if r['ext']: flags.append('`external_body`')
            if r['inv'] is False: flags.append('outside `verus!`')
            rq=req_names(r['req'])
            if rq: flags.append('requires '+rq)
        name = '%s::%s'%(r['impl'],r['name']) if r['impl']!='-' else r['name']
        st = STATUS.get((r['file'], r['impl'], r['name']), st)
        if st=='port-only' and r['impl'].startswith('Default for '): st='same (derived upstream, hand-written here)'
        note = NOTES.get((r['file'], r['impl'], r['name']), '')
        print('| `%s` | %s | %s | %s | %s | %s | %s |'%(esc(name), up, po, st, sig, '; '.join(flags), note))
