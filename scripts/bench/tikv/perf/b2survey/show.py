import json,sys
for l in sys.stdin:
    d=json.loads(l)
    print(d['file'].split('/raftrs/')[-1]+':'+str(d['line']), (d['impl'] or '-')[:40], d['vis'], d['name'], 'EXT' if d['ext'] else '', 'V' if d['inv'] else 'O', '| sig:', d['sig'][:150], '| req:', d['req'][:160])
