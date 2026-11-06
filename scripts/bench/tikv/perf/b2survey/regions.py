"""Mark which lines of a Rust file are inside a top-level `verus! { ... }` block (brace counting,
skipping // comments, string and char literals roughly). Usage: regions.py FILE... prints
FILE:LINE:{V|O}:text for lines matching an optional regex given via -e."""
import re, sys
def strip(line, state):
    # remove // comments and string contents (rough; handles "..." and b"..." and '\''-chars)
    out=[]; i=0; n=len(line)
    while i<n:
        c=line[i]
        if state['blk']:
            if line.startswith('*/',i): state['blk']=False; i+=2; continue
            i+=1; continue
        if line.startswith('/*',i): state['blk']=True; i+=2; continue
        if line.startswith('//',i): break
        if c=='"':
            j=i+1
            while j<n and line[j]!='"':
                j+= 2 if line[j]=='\\' else 1
            i=j+1; out.append('""'); continue
        if c=="'" :
            m=re.match(r"'(\\.|[^\\'])'", line[i:])
            if m: i+=len(m.group(0)); out.append("' '"); continue
        out.append(c); i+=1
    return ''.join(out)
def regions(path):
    st={'blk':False}; depth=0; inv=False; res=[]
    for ln,line in enumerate(open(path),1):
        s=strip(line,st)
        if not inv and re.match(r'^\s*verus!\s*\{',s):
            inv=True; depth=0
        res.append((ln, inv, line.rstrip('\n')))
        if inv:
            depth+=s.count('{')-s.count('}')
            if depth<=0: inv=False
    return res
if __name__=='__main__':
    args=sys.argv[1:]; pat=None
    if args and args[0]=='-e': pat=re.compile(args[1]); args=args[2:]
    for p in args:
        for ln,inv,t in regions(p):
            if pat is None or pat.search(t):
                print("%s:%d:%s:%s"%(p,ln,'V' if inv else 'O',t))
