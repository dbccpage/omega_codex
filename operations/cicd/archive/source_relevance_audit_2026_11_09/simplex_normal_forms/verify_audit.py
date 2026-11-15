"""Validate audit record shape, source coverage and copied byte provenance."""
from pathlib import Path
import hashlib
import json
import os
import audit_simplex

p = Path(__file__).resolve().parent
doc = json.loads((p/'review.json').read_text(encoding='utf-8'))
rows = doc['files']
assert len(rows) == doc['counts']['files']
assert len({r['relative_path'] for r in rows}) == len(rows)
assert sum(r['relevant'] for r in rows) == doc['counts']['relevant']
paths = set()
for base, dirs, files in os.walk(audit_simplex.SOURCE):
    dirs[:] = [d for d in dirs if d not in audit_simplex.EXCLUDE and not (Path(base)/d).is_symlink()]
    paths.update((Path(base)/f).relative_to(audit_simplex.SOURCE).as_posix() for f in files)
assert paths == {r['relative_path'] for r in rows}
for row in rows:
    assert type(row['relevant']) is int and row['relevant'] in (0, 1)
    assert ('summary' in row) == bool(row['relevant'])
    assert ('why_relevant' in row) == bool(row['relevant'])
    assert hashlib.sha256(Path(row['file']).read_bytes()).hexdigest() == row['sha256']
manifest = json.loads((p/'copy_manifest.json').read_text(encoding='utf-8'))
for entry in manifest['copies']:
    if entry['action'] == 'copied_verbatim_reference_only':
        assert hashlib.sha256((audit_simplex.OMEGA/entry['destination']).read_bytes()).hexdigest() == entry['sha256']
for name in ['proposed_epic.json', 'findings.json']:
    json.loads((p/name).read_text(encoding='utf-8'))
result = {'status':'passed','file_records':len(rows),'source_coverage_verified':True,'current_source_hashes_verified':True,'copy_hashes_verified':True,'record_shape_verified':True,'legacy_builds_or_tests_run':False}
(p/'validation.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result))
