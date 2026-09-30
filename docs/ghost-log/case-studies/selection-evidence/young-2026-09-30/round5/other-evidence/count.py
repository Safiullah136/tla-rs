import re,json,subprocess
from pathlib import Path
base=Path('/tmp/ghost-round5-other');out=base/'counted';out.mkdir(exist_ok=True)
sets={'foca':list((base/'foca/src').rglob('*.rs')),'iroh-gossip':[(base/'iroh-gossip/src/proto.rs')]+list((base/'iroh-gossip/src/proto').rglob('*.rs')),'signaling':list((base/'signaling/src').rglob('*.rs')),'chitchat':list((base/'chitchat/chitchat/src').glob('*.rs'))}
result={}
for name,files in sets.items():
 d=out/name;d.mkdir(exist_ok=True);rows=[];totaltests=0
 for f in files:
  if f.name in ['sim.rs','testing.rs']:continue
  txt=f.read_text();m=re.search(r'^#\[cfg\(test\)\]\s*\nmod (?:test|tests)\s*\{',txt,re.M)
  core=txt[:m.start()] if m else txt
  target=d/f.name;target.write_text(core)
  j=json.loads(subprocess.check_output(['cloc','--json','--quiet',str(target)]));code=j.get('Rust',{}).get('code',0)
  tests=len(re.findall(r'#\[(?:tokio::)?test\]',txt));totaltests+=tests
  rows.append({'file':str(f.relative_to(base/name)),'core_physical':len(core.splitlines()),'core_code':code,'test_tail_physical':len(txt.splitlines())-len(core.splitlines()),'test_attributes':tests})
 result[name]={'core_code_total':sum(x['core_code'] for x in rows),'test_tail_physical':sum(x['test_tail_physical'] for x in rows),'test_attributes':totaltests,'files':rows}
print(json.dumps(result,indent=2));(base/'counts.json').write_text(json.dumps(result,indent=2))
