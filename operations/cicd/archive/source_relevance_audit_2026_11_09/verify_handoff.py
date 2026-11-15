"""Portable integrity/shape check of the published review package, no legacy reads."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def main():
    manifest = json.loads((ROOT/'handoff_manifest.json').read_text(encoding='utf-8'))
    errors = []
    records = 0
    for entry in manifest['files']:
        path = (ROOT/entry['path']).resolve()
        if not path.is_relative_to(ROOT):
            errors.append('Path escapes package: '+entry['path'])
            continue
        raw = path.read_bytes()
        if len(raw) != entry['bytes'] or hashlib.sha256(raw).hexdigest() != entry['sha256']:
            errors.append('Hash or size mismatch: '+entry['path'])
        if path.suffix == '.json':
            json.loads(raw.decode('utf-8'))
    for name in ['simplex_normal_forms/review.json','anomalon_code/anomalon_lean4.json',
                 'anomalon_code/anomalon_rust.json','cognitive_documentation/review.json',
                 'libraries/coda_markdown.json','libraries/ana_library.json']:
        doc = json.loads((ROOT/name).read_text(encoding='utf-8'))
        for item in doc['files']:
            records += 1
            value = item.get('relevant')
            if type(value) is not int or value not in (0,1):
                errors.append('Invalid relevance in '+name)
            if value == 1 and (not item.get('summary') or not item.get('why_relevant')):
                errors.append('Missing positive summary in '+name)
            if value == 0 and ('summary' in item or 'why_relevant' in item):
                errors.append('Negative summary in '+name)
    print(json.dumps({'status':'FAIL' if errors else 'PASS',
                      'manifest_files':len(manifest['files']),
                      'source_records':records,'errors':errors,
                      'scope':'Package integrity and record shape only; not source or theorem validation.'}))
    if errors:
        raise SystemExit(1)

if __name__ == '__main__':
    main()
