"""Run with python /path/to/inventory.py from an omega_codex checkout. Reports use committed HEAD only."""
import subprocess as sp, json, csv, collections as c, pathlib, graphlib, hashlib, re
out=pathlib.Path(__file__).resolve().parent
def git(*a): return sp.check_output(['git',*a])
rev=git('rev-parse','HEAD').decode().strip()
def write(name,head,rows):
 with (out/(name+'.csv')).open('w',encoding='utf-8-sig',newline='') as f:
  w=csv.writer(f);w.writerow(head.split());w.writerows(rows)
files={}
for row in git('ls-tree','-rz','HEAD').split(b'\0')[:-1]:
 meta,path=row.split(b'\t',1)
 if meta.startswith(b'100'):files[path.decode()]=meta.split()[2].decode()
groups=c.defaultdict(list); progs=c.defaultdict(list); roots=c.Counter()
exp="experiments/002_cognitive_warfare_and_asi/"
for p,h in files.items():
 x=p.split('/'); ext=p.rsplit('.',1)[-1]
 if p.startswith('atlas/') and len(x)>2:progs[x[1]].append(p)
 if ext in ('rs','lean','py'):
  groups[(ext,h)].append(p);roots[('/'.join(x[:min(3,len(x)-1)]),ext)]+=1
write('source-counts','root language files',[(a,b,n) for (a,b),n in sorted(roots.items())])
write('duplicates','language blob copies path',[(e,h,len(g),p) for (e,h),g in sorted(groups.items()) if len(g)>1 for p in g])
write('experiment-002','path blob matches_elsewhere',[(p,h,' | '.join(q for q in groups[e,h] if q!=p)) for (e,h),g in groups.items() for p in g if p.startswith(exp)])
names=['paper.md','paper_claim_ledger.md','paper_change_log.md','paper_lean_reference_map.yaml','paper_rust_reference_map.yaml']
write('atlas-programs','folder files lean rust python '+' '.join(names),[[k,len(g)]+[sum(p.endswith('.'+e) for p in g) for e in ['lean','rs','py']]+[sum(p.endswith('/'+n) for p in g) for n in names] for k,g in sorted(progs.items())])
dirs=sorted({p.rsplit('/',1)[0] for g in progs.values() for p in g if p.endswith(('/paper.md','claim_ledger.md','change_log.md','_monograph.md'))})
write('paper-candidates','folder '+' '.join(names)+' other_markers',[[d]+[int(d+'/'+n in files) for n in names]+[' | '.join(p.split('/')[-1] for p in progs[d.split('/')[1]] if p.rsplit('/',1)[0]==d and p.endswith(('claim_ledger.md','change_log.md','_monograph.md')) and p.split('/')[-1] not in names)] for d in dirs])
raw=git('show','HEAD:dag/derivation_dag.json');d=json.loads(raw);m=json.loads(git('show','HEAD:dag/v2/manifest.json'))
ids=[n['id'] for n in d['nodes']];keys=set(ids)
tax=[r['dag_id'] for r in csv.DictReader(git('show','HEAD:dag/taxonomy/dag_subjects.tsv').decode().splitlines(keepends=True),delimiter='\t')]
graph=graphlib.TopologicalSorter();missing=set()
for e in d['edges']:
 graph.add(e['to'],e['from']);missing.update({e['to'],e['from']}-keys)
try:list(graph.static_order());cycle=[]
except graphlib.CycleError as ex:cycle=ex.args[1]
gaps=[];counts=c.Counter()
def check(i,k,p):
 if isinstance(p,str) and p:
  counts[k]+=1
  if p not in files:gaps.append([i,k,p])
for n in d['nodes']:
 a=n.get('artifacts') or {}
 for k in ['lean_file','receipt_json']:check(n['id'],k,a.get(k))
 check(n['id'],'rust_module',n.get('rust_module'))
 for p in a.get('rust_checks') or []:check(n['id'],'rust_checks',p)
for n in d['lean_inventory']:
 for k in ['source','receipt']:check(n['module'],'inventory_'+k,n.get(k))
write('path-review','id field unmatched_literal',gaps)
write('taxonomy-review','id missing_from',[(k,'taxonomy') for k in sorted(keys-set(tax))]+[(k,'graph') for k in sorted(set(tax)-keys)])
report=dict(revision=rev,regular_files=len(files),ana_directories=sum(k.startswith('ANA-') for k in progs),candidate_folders=len(dirs),complete_five=sum(all(d+'/'+n in files for n in names) for d in dirs),source_stats={},nodes=len(ids),edges=len(d['edges']),duplicate_ids=len(ids)-len(keys),unknown_endpoints=sorted(missing),cycle_witness=cycle,taxonomy_rows=len(tax),taxonomy_id_difference=len(keys^set(tax)),shard_manifest=m['counts'],shard_input_hash_matches=hashlib.sha256(raw).hexdigest()==m['migrated_from_v1_sha256'],literal_checks=counts,unmatched_by_field=c.Counter(r[1] for r in gaps))
for ext in ['lean','rs','py']:
 g=[v for (e,h),v in groups.items() if e==ext]
 report['source_stats'][ext]=dict(paths=sum(map(len,g)),distinct_blobs=len(g),repeated_groups=sum(len(v)>1 for v in g),extra_paths=sum(len(v)-1 for v in g))
(out/'baseline.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report)[:1450])

a=exp+'code/rust/src/'
b=exp+'code/cognitive_warfare/'
def tree(prefix):return {p[len(prefix):]:h for p,h in files.items() if p.startswith(prefix) and p.endswith('.rs')}
left,right=tree(a),tree(b)
rows=[(p,left.get(p),right.get(p),'left_only' if p not in right else 'right_only' if p not in left else 'equal' if left[p]==right[p] else 'different') for p in sorted(left.keys()|right.keys())]
write('experiment-pairs','relative_path rust_src_blob cognitive_warfare_blob comparison',rows)
print(c.Counter(r[-1] for r in rows))
