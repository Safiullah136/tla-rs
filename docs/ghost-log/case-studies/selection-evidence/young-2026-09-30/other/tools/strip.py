# Copy .rs files from SRC paths to DST, dropping test dirs/files and brace-matched `#[cfg(test)] mod X {..}` blocks.
import sys,re,os
dst=sys.argv[1]; srcs=sys.argv[2:]
pat=re.compile(r'^[ \t]*#\[cfg\(test\)\]\s*\n\s*(pub(\([a-z]+\))?\s+)?mod\s+\w+\s*\{',re.M)
skipdir={'tests','benches','examples','fuzz','test','testing','test-utils','test_utils'}
def strip(t):
    out=[];i=0
    while True:
        m=pat.search(t,i)
        if not m: out.append(t[i:]); return ''.join(out)
        out.append(t[i:m.start()]); d=0; j=m.end()-1
        while j<len(t):
            if t[j]=='{': d+=1
            elif t[j]=='}':
                d-=1
                if d==0: break
            j+=1
        i=j+1
for src in srcs:
    files=[src] if os.path.isfile(src) else [os.path.join(r,f) for r,ds,fs in os.walk(src) for f in fs if not (set(os.path.relpath(r,src).split(os.sep))&skipdir)]
    for p in files:
        if not p.endswith('.rs'): continue
        b=os.path.basename(p)
        if b in('tests.rs','test.rs') or b.endswith('_test.rs') or b.endswith('_tests.rs'): continue
        t=open(p,encoding='utf-8',errors='replace').read()
        q=os.path.join(dst,'f_'+os.path.normpath(p).lstrip('/').replace('/','__'))
        open(q,'w').write(strip(t))
