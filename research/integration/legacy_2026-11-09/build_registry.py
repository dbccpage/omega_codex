"""Build claim_registry.json: Repository -> Commit -> File -> Theorem -> Admissions -> Result -> Countermodel -> Open obligations."""
import json,glob,collections,sys
COMMITS={'19L57G1':'217130a','H3V7N5QF':'e38945d'}
wave=json.load(open('wave1.json'))
claims=[];applied=0;missing=[]
for f in sorted(glob.glob('units/*.map.json')):
    m=json.load(open(f)); unit=m['unit']
    vf=f.replace('.map.json','.verify.json')
    try: v=json.load(open(vf))
    except Exception: v={'corrections':[]}
    res={r['id']:dict(r) for r in m['results']}
    for c in v.get('corrections',[]):
        r=res.get(c.get('id'))
        if r is None: missing.append(c.get('id')); continue
        r[c['field']]=c['new']; r.setdefault('corrections',[]).append({'field':c['field'],'old':c.get('old'),'evidence':c.get('evidence')}); applied+=1
    for r in res.values():
        src=r.get('source') or ''
        file,_,thm=src.partition(':')
        oc=r.get('omega_counterpart') or {}
        if isinstance(oc,str): oc={'kind':'lean_decl' if ':' in oc else 'ref','ref':oc}
        claims.append({
          'id':r['id'],'repository':m.get('repo'),'commit':COMMITS.get(m.get('repo'),m.get('commit')),
          'file':file,'theorem':thm or None,'kind':r.get('kind'),
          'admissions':r.get('admissions') or [],
          'result':{'statement':r.get('statement'),'status':r.get('status')},
          'countermodel': r.get('statement') if r.get('kind')=='countermodel' else None,
          'open_obligation': r.get('statement') if r.get('kind')=='open' or r.get('status')=='open' else None,
          'omega':{'kind':oc.get('kind'),'ref':oc.get('ref') or None},
          'verdict':r.get('verdict'),'reason':r.get('reason'),
          'corrections':r.get('corrections',[]),'unit':unit})
by=collections.Counter(c['verdict'] for c in claims)
out={'schema':'Repository -> Commit -> File -> Theorem -> Admissions -> Result -> Countermodel -> Open obligations',
 'sources':{k:{'commit':v} for k,v in COMMITS.items()},'omega_base':'origin/main 0b00fc7',
 'coverage_gap':['L57-research-01 (map failed; not covered)'],
 'counts':{'claims':len(claims),'verifier_corrections_applied':applied,'by_verdict':dict(by),
   'countermodels':sum(1 for c in claims if c['countermodel']),'open_obligations':sum(1 for c in claims if c['open_obligation'])},
 'wave1_slices':[{'id':s['id'],'title':s['title'],'targets':s['targets'],'sources':s['sources']} for s in wave],
 'claims':claims}
json.dump(out,open(sys.argv[1],'w'),indent=1,ensure_ascii=False)
print(out['counts'],'unmatched corrections',len(missing))
