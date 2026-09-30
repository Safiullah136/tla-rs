# Re-run after cloning the repositories in the directory layout listed below.
# Usage: python3 raft-paxos-count.py [clone-base-directory]
import pathlib,re,subprocess,json,sys
base=pathlib.Path(sys.argv[1] if len(sys.argv)>1 else '/tmp/ghost-round5-raft');out=base/'count-inputs';out.mkdir(exist_ok=True)
configs={'noraft':'noraft/src','omnipaxos':'haraldng--omnipaxos/omnipaxos/src','omnipaxos-runtime':'haraldng--omnipaxos/omnipaxos_runtime/src','raft-io':'raft-io/src','toydb-raft':'erikgrinaker--toydb/src/raft'}
result={}
for name,rel in configs.items():
 src=base/rel;dest=out/name;dest.mkdir(exist_ok=True);files=[]
 for p in src.rglob('*.rs'):
  s=p.read_text();m=re.search(r'(?m)^#\[cfg\(test\)\]\s*\nmod tests\s*\{',s)
  if m:
   # These modules are terminal; manually inspect unusual modules before trusting.
   s=s[:m.start()]
  s=re.sub(r'(?m)^#\[cfg\(test\)\]\nextern crate std;\n','',s)
  q=dest/p.relative_to(src);q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s)
 d=json.loads(subprocess.check_output(['cloc','--json','--by-file','--quiet',str(dest)]));d.pop('header',None)
 result[name]={'files':{str(pathlib.Path(k).relative_to(dest)):v for k,v in d.items() if k!='SUM'},'sum':d['SUM']}
 print(name,d['SUM'])
result['pins']={p.name:subprocess.check_output(['git','-C',str(p),'show','-s','--format=%H %cI'],text=True).strip() for p in base.iterdir() if (p/'.git').exists()}
pathlib.Path('docs/ghost-log/case-studies/survey/round5/raft-paxos-evidence.json').write_text(json.dumps(result,indent=2))
