"""List pub exec fns of a Rust/Verus file: impl context, name, signature (normalized), external_body,
requires (normalized, truncated), in-verus flag. Skips spec/proof fns and #[cfg(test)] mod test."""
import re, sys, json
sys.path.insert(0, __file__.rsplit('/',1)[0])
from regions import regions
def norm(s): return re.sub(r'\s+',' ',s).strip()
def parse(path):
    lines = regions(path)
    text = [t for _,_,t in lines]
    inv = [v for _,v,_ in lines]
    out=[]; impl=None
    i=0; n=len(text)
    while i<n:
        t=text[i]
        if re.match(r'^#\[cfg\(test\)\]', t) and i+1<n and re.match(r'^(pub\s+)?mod\b', text[i+1]):
            break
        if re.match(r'^mod tests?\b', t):
            break
        if re.match(r'^\}', t):
            impl=None
        m=re.match(r'^(impl\b.*?)\s*\{?\s*$', t)
        if m and not t.startswith(' '):
            impl=norm(m.group(1))
        if re.match(r'^impl\b.*\{\s*\}\s*$', t):
            impl=None
        m=re.match(r'^(\s*)(pub(?:\([^)]*\))?\s+)?((?:const\s+|unsafe\s+)?)(open\s+|closed\s+)?(spec\s+|proof\s+|exec\s+)?fn\s+(\w+)', t)
        if m and (m.group(2) or (impl and impl.startswith('impl') and ' for ' in impl)):
            mode=(m.group(5) or '').strip()
            name=m.group(6)
            # attrs above
            attrs=[]; j=i-1
            while j>=0 and (text[j].strip().startswith('#[') or text[j].strip().startswith('///') or text[j].strip().startswith('//')):
                if text[j].strip().startswith('#['): attrs.append(text[j].strip())
                j-=1
            # collect signature until '{' at depth 0 of parens, or requires/ensures
            buf=[]; k=i; depth=0; done=False
            while k<n and not done:
                s=re.sub(r'//.*','',text[k])
                for ci,c in enumerate(s):
                    if c in '([': depth+=1
                    elif c in ')]':
                        depth-=1
                    elif c=='{' and depth<=0:
                        buf.append(s[:ci]); done=True; break
                if not done: buf.append(s)
                k+=1
            sig=norm(' '.join(buf))
            req=ens=''
            mm=re.search(r'\brequires\b(.*?)(\bensures\b|\bdecreases\b|$)', sig)
            if mm: req=norm(mm.group(1)).rstrip(',')
            mm=re.search(r'\bensures\b(.*?)(\bdecreases\b|$)', sig)
            if mm: ens=norm(mm.group(1)).rstrip(',')
            head=re.split(r'\b(requires|ensures|recommends|decreases|where)\b', sig)[0].strip()
            out.append(dict(line=i+1, impl=impl, name=name, mode=mode, vis=(m.group(2) or '').strip(), sig=head,
                            ext=any('external_body' in a for a in attrs), extern=any(a.startswith('#[verifier::external]') for a in attrs),
                            attrs=attrs, req=req, ens=bool(ens), inv=inv[i], cfg=[a for a in attrs if a.startswith('#[cfg')]))
            i=k; continue
        i+=1
    return out
if __name__=='__main__':
    for p in sys.argv[1:]:
        for d in parse(p):
            if d['mode'] in ('spec','proof'): continue
            print(json.dumps(dict(file=p, **d)))
