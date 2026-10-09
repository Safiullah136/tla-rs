import re, sys
L=open(sys.argv[1]).read().split('\n')
out=[]
for i,l in enumerate(L):
    if l.startswith('error') and not l.startswith('error: could not'):
        loc=''
        for j in range(i+1,min(i+6,len(L))):
            m=re.search(r'--> (\S+)',L[j])
            if m: loc=m.group(1).replace('openraft/src/',''); break
        out.append(f"{loc} :: {l[:160]}")
for o in sorted(out): print(o)
