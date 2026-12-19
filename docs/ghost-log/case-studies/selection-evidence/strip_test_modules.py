import sys,re,os
# Remove `#[cfg(test)]` followed by a `mod NAME {` block (brace-matched); keep everything else.
src,dst=sys.argv[1],sys.argv[2]
for root,_,files in os.walk(src):
    for f in files:
        if not f.endswith('.rs'): continue
        p=os.path.join(root,f); t=open(p,encoding='utf-8',errors='replace').read()
        out=[];i=0
        pat=re.compile(r'^#\[cfg\(test\)\]\s*\n\s*(pub(\(crate\))?\s+)?mod\s+\w+\s*\{',re.M)
        while True:
            m=pat.search(t,i)
            if not m: out.append(t[i:]); break
            out.append(t[i:m.start()]); d=0; j=m.end()-1
            while j<len(t):
                if t[j]=='{': d+=1
                elif t[j]=='}':
                    d-=1
                    if d==0: break
                j+=1
            i=j+1
        q=os.path.join(dst,os.path.relpath(p,src)); os.makedirs(os.path.dirname(q),exist_ok=True); open(q,'w').write(''.join(out))
