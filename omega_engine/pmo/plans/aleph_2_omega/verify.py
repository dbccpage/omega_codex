"""Check the local pilot after applying patches. Run from repository root."""
import csv,hashlib,subprocess as sp,json,re,posixpath
from pathlib import Path
import yaml
def run(*a):return sp.check_output(a).decode()
def check(ok,msg):
 if not ok:raise ValueError(msg)
paths=set(run('git','ls-tree','-r','--name-only','HEAD').splitlines())
for file in ('dag/README.md','atlas/ANA-006-COGOPS/README.md'):
 s=Path(file).read_text()
 if file.startswith('dag/'):s=s.split('This directory contains')[0]
 count=0
 for link in re.findall(r'\]\(([^)]+)\)',s):
  if link.startswith(('http','#')):continue
  p=posixpath.normpath(posixpath.dirname(file)+'/'+link.split('#')[0])
  check(p in paths,p);count+=1
 print(file,count,'relative destinations checked in navigation scope')
base=Path('atlas/ANA-008-PROJ-OBS/000_projection_obstruction')
data=json.loads(Path('dag/derivation_dag.json').read_text())
n=next(n for n in data['nodes'] if n['id']=='TFQ-0600')
doc=next(Path('dag/derivations/03_finite_obstruction').glob('tfq_0600*.md')).read_text()
for lang in ['lean','rust']:
 d=yaml.safe_load((base/f'paper_{lang}_reference_map.yaml').read_text())
 check(d['title'] in (base/d['manuscript']).read_text(),'title')
 ledger=(base/d['ledger']).read_text()
 check([c['claim_id'] for c in d['claims']]==['A1','A2'],'pilot ids')
 for c in d['claims']:
  check('| '+c['claim_id']+' |' in ledger and c['derivation_row'] in doc,'ledger')
  check(c['dag_id']==n['id'] and not c['full_claim_covered'] and not c['production_bindings'],'scope')
 e=d['model_evidence'];p=Path(e['path'])
 if lang=='lean':
  check(e['path']==n['artifacts']['lean_file'],'Lean owner')
  check(hashlib.sha256(p.read_bytes()).hexdigest()==json.loads(Path(e['receipt']).read_text())['source_sha256'],'receipt')
  for decl in e['declarations']:check('theorem '+decl.split('.')[-1] in p.read_text() and decl in doc,decl)
 else:check(e['path'] in n['artifacts']['rust_checks'] and 'fn '+e['test'] in p.read_text(),'Rust fixture')
 print(lang,'pilot checked')
sp.run(['git','diff','--check'],check=True)
