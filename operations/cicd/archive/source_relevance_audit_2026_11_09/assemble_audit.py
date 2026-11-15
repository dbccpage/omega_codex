"""Assemble the audit index and independently validate file/copy records.

Uses Omega's standard-library-only Python environment. No legacy code executes.
"""
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
SOURCES = {
    'simplex_normal_forms': 'simplex_normal_forms/review.json',
    'anomalon_lean4': 'anomalon_code/anomalon_lean4.json',
    'anomalon_rust': 'anomalon_code/anomalon_rust.json',
    'cognitive_documentation': 'cognitive_documentation/review.json',
    'coda_markdown': 'libraries/coda_markdown.json',
    'ana_library': 'libraries/ana_library.json',
}

def read(name):
    return json.loads((ROOT / name).read_text(encoding='utf-8'))

def write(name, value):
    (ROOT / name).write_text(json.dumps(value, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')

def semantic(record):
    method = record.get('review_method', '')
    return any(term in method for term in ('semantic', 'excerpt_review', 'selected_sections_and_declaration_inventory'))

def location(record):
    return record.get('absolute_path') or record['file']

def digest(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024*1024), b''):
            h.update(block)
    return h.hexdigest()

def main():
    if (ROOT / 'normal_forms_close_review.json').exists():
        from apply_close_reviews import apply_reviews
        apply_reviews()
    errors = []
    index = []
    curated = []
    remaining_candidates = []
    hashed = {}
    count_bytes = 0
    for source, name in SOURCES.items():
        doc = read(name)
        records = doc['files']
        paths = set()
        methods = Counter()
        positives = negatives = 0
        for rec in records:
            path = location(rec)
            if path in paths:
                errors.append('Duplicate path within '+name+': '+path)
            paths.add(path)
            if type(rec.get('relevant')) is not int or rec['relevant'] not in (0, 1):
                errors.append('Missing binary relevance: '+path)
            if rec.get('relevant') == 1:
                positives += 1
                if not rec.get('summary') or not rec.get('why_relevant'):
                    errors.append('Positive missing description/reason: '+path)
            else:
                negatives += 1
                if 'summary' in rec or 'why_relevant' in rec:
                    errors.append('Negative has summary/reason: '+path)
            expected = rec.get('sha256')
            try:
                actual = digest(path)
                hashed[path] = actual
                count_bytes += Path(path).stat().st_size
                if actual != expected:
                    errors.append('Source hash mismatch: '+path)
            except OSError as exc:
                errors.append(str(exc))
            methods[rec.get('review_method', '(absent)')] += 1
            if semantic(rec) and rec.get('relevant') == 1:
                curated.append({'source_id':source, **rec})
            elif rec.get('relevant') == 1:
                remaining_candidates.append({'source_id':source,'file':path,'sha256':rec['sha256'],'review_method':rec['review_method'],'details_in':name})
        index.append({'source_id':source,'records_file':name,'file_records':len(records),'positive_candidates':positives,'not_selected':negatives,'review_methods':dict(methods),'semantically_reviewed_records':sum(semantic(r) for r in records),'exclusion_details_in':name})
    # Independent semantic library reviews are a separate layer, never silently
    # substituted for the reproducible automated screen.
    supplement_path = ROOT / 'libraries/semantic_reviews.json'
    if supplement_path.exists():
        supplement = read('libraries/semantic_reviews.json')
        records = supplement if isinstance(supplement,list) else supplement.get('reviews',supplement.get('files',[]))
        for rec in records:
            source = rec.get('source_id',rec.get('source'))
            rel = rec.get('file',rec.get('path'))
            if type(rec.get('relevant')) is not int or rec['relevant'] not in (0,1):
                errors.append('Semantic review missing binary relevance: '+str(rel))
            if rec.get('relevant') == 1 and (not rec.get('summary') or not rec.get('why_relevant')):
                errors.append('Semantic positive missing summary/reason: '+str(rel))
            if rec.get('relevant') == 0 and ('summary' in rec or 'why_relevant' in rec):
                errors.append('Semantic negative has summary/reason: '+str(rel))
            if source in ('coda_markdown','ana_library'):
                source_root = Path(read(SOURCES[source])['metadata']['source_root'])
                path = Path(rel) if Path(rel).is_absolute() else source_root / rel
                if digest(path) != rec['sha256']:
                    errors.append('Library semantic review hash mismatch: '+str(path))
                lines = path.read_text(encoding='utf-8').splitlines()
                extent = rec.get('semantic_review_extent',{})
                for span in extent.get('ranges',[]):
                    if not (1 <= span['start'] <= span['end'] <= len(lines)):
                        errors.append('Semantic line range out of bounds: '+str(path))
            else:
                errors.append('Unknown semantic library source: '+str(source))
            if rec.get('relevant') == 1:
                curated.append(rec)
        library_semantic_count = len(records)
        reviewed_library_paths = set()
        for rec in records:
            source = rec.get('source_id',rec.get('source'))
            source_root = Path(read(SOURCES[source])['metadata']['source_root'])
            rel = rec.get('file',rec.get('path'))
            reviewed_library_paths.add(str(source_root / rel))
        remaining_candidates = [r for r in remaining_candidates if r['file'] not in reviewed_library_paths]
    else:
        library_semantic_count = 0
    copies = read('simplex_normal_forms/copy_manifest.json')
    for rec in copies['copies']:
        target = REPO / rec['destination']
        original = Path(copies['source_root']) / rec['source_relative_path']
        if digest(target) != rec['sha256'] or digest(original) != rec['sha256']:
            errors.append('Copy hash mismatch: '+str(target))
    license_path = ROOT/'simplex_normal_forms/reference_copies/LICENSE'
    if digest(license_path) != copies['license_copy_sha256']:
        errors.append('Copied license mismatch')
    duplicate_doc = read('libraries/duplicates.json')
    coda_duplicate_groups = sum(any(x['source']=='coda_markdown' for x in group) and any(x['source']=='ana_library' for x in group) for group in duplicate_doc['groups'].values())
    for path in ROOT.rglob('*.json'):
        try:
            json.loads(path.read_text(encoding='utf-8'))
        except (ValueError,OSError) as exc:
            errors.append('JSON parse failed: '+str(path)+': '+str(exc))
    local_checks = []
    code_review = ROOT/'anomalon_code/close_review_round3.json'
    if code_review.exists():
        for rec in read('anomalon_code/close_review_round3.json').get('omega_owning_source_checks',[]):
            if digest(REPO/rec['path']) != rec['sha256']:
                errors.append('Omega owning source hash mismatch: '+rec['path'])
            local_checks.append(rec['path'])
    probe_name = 'omega_certificate_length_reproduction.json'
    if (ROOT/probe_name).exists():
        probe = read(probe_name)
        for path, expected in probe['source_hashes'].items():
            if digest(REPO/path) != expected:
                errors.append('Omega probe source hash mismatch: '+path)
            local_checks.append(path)
    write('curated_relevant_files.json', {'scope':'Agent semantic reviews at the stated full-file or excerpt extent; source assertions are not independently verified results. The complete automated screening records remain in the six source files.','files':curated})
    write('remaining_review_queue.json', {'scope':'Positive automated selections without a recorded semantic review. This excludes files already reviewed at an explicitly limited excerpt extent; it is not a count of fully validated sources. Duplicated library paths remain separate records.','count':len(remaining_candidates),'by_source':dict(Counter(r['source_id'] for r in remaining_candidates)),'files':remaining_candidates})
    write('audit_index.json', {
        'schema_version':'omega.source_audit_index.v1',
        'audit_date_local':'2026-11-09',
        'omega_baseline_revision':'23625844698e11754968b147eaed837790862152',
        'source_revisions':{'simplex_normal_forms':'e7320e8286ae761a2475ddbdccdfdd98ff9c75f8','anomalon':'159abc216f9e25d29409569a7c3c2b47da30019e','ana_library':None},
        'source_revision_evidence':'Read-only git rev-parse HEAD and git status --porcelain=v1 --untracked-files=no succeeded for both repositories; tracked status empty at audit start. Per-file hashes bind current bytes; untracked cleanliness was not checked.',
        'agent_execution':{'requested':'20 Opus agents for simplex and 20 Opus agents for remaining sources','available':'Four concurrent agents including root; Opus is not an exposed model','performed':'Three subagents plus root; one subagent subsequently reviewed a library shortlist. No friend contacted.'},
        'status':'complete_source_screen_and_selected_semantic_review; exhaustive_semantic_review_not_complete',
        'decision_semantics':{'1':'Selected for relevance under the stated review method; automated candidates require semantic confirmation.','0':'Not selected under that screening policy, not a deletion recommendation or proof of mathematical irrelevance.','summaries':'Descriptions and why_relevant are included only for positive records.'},
        'coverage_limits':['Dependency, Git metadata and cache directories listed by each source audit were not traversed. No claim to have read those files.','Binary and generated artifacts were hashed/inventoried, not semantically interpreted.','Every included text file was read for programmatic content screening; only explicitly marked full-file or section reviews received close agent reading.','Local literature transcriptions and their publication metadata were not externally verified.','No legacy project build, Lean proof check, axiom census, Rust test or scientific validation was performed for this source-discovery task.'],
        'total_file_records':sum(x['file_records'] for x in index),
        'sources':index,
        'separate_library_semantic_review_records':library_semantic_count,
        'curated_positive_records':len(curated),
        'normal_form_close_reviews':'normal_forms_close_review.json' if (ROOT / 'normal_forms_close_review.json').exists() else None,
        'remaining_review_queue':'remaining_review_queue.json',
        'bounded_current_omega_probe':probe_name if (ROOT/probe_name).exists() else None,
        'positive_candidates_awaiting_semantic_review':len(remaining_candidates),
        'library_byte_identical_cross_source_groups':coda_duplicate_groups,
        'entry_points':{'curated_relevance':'curated_relevant_files.json','epic':'epic.json','simplex_findings':'simplex_normal_forms/findings.json','copy_provenance':'simplex_normal_forms/copy_manifest.json','code_findings':'anomalon_code/recommendations.json','cognitive_findings':'cognitive_documentation/findings_and_proposals.json','library_screen_rules':'libraries/screen_summary.json','library_duplicate_paths':'libraries/duplicates.json','library_semantic_reviews':'libraries/semantic_reviews.json','validation':'validation.json'},
        'preservation':'Only new files under this audit directory; four simplex YAML references and source LICENSE copied verbatim. Existing Omega sources, history and manifests preserved. No commit, push, PR or merge.'
    })
    report = {'status':'PASS' if not errors else 'FAIL','checked_at_utc':datetime.now(timezone.utc).isoformat(),'source_file_hashes_checked':len(hashed),'bytes_rehashed':count_bytes,'source_read_errors_or_validation_errors':errors,'copied_yaml_files_checked':len(copies['copies']),'copied_license_checked':True,'all_six_source_json_records_have_binary_relevance':not errors,'summary_policy':'Positive has summary and why_relevant; zero has neither.','external_builds_or_tests_run':False}
    report['current_omega_source_hashes_checked'] = local_checks
    report['current_omega_probe_artifact'] = probe_name if (ROOT/probe_name).exists() else None
    write('validation.json',report)
    print(json.dumps({'validation':report,'counts':index,'curated':len(curated)}))
    if errors:
        raise SystemExit(1)

if __name__ == '__main__':
    main()
