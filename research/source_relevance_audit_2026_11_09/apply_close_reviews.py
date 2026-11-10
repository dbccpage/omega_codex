"""Apply hash-bound semantic decisions without discarding screening history."""
import collections
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGETS = {'simplex_normal_forms':'simplex_normal_forms/review.json',
           'anomalon_lean4':'anomalon_code/anomalon_lean4.json',
           'anomalon_rust':'anomalon_code/anomalon_rust.json'}
INPUTS = ['normal_form_standards_close_review_round2.json',
          'simplex_normal_forms/close_review_round2.json',
          'simplex_normal_forms/contracts_close_review_round2.json',
          'anomalon_code/close_review_round2.json',
          'schema_close_review_round3.json',
          'simplex_normal_forms/close_review_round3.json',
          'anomalon_code/close_review_round3.json',
          'anomalon_code/certificates_close_review_round3.json']

def apply_reviews():
    docs = {k:json.loads((ROOT/v).read_text(encoding='utf-8')) for k,v in TARGETS.items()}
    combined = []
    seen = set()
    for name in INPUTS:
        review_round = int(re.search(r'round(\d+)', name).group(1))
        doc = json.loads((ROOT/name).read_text(encoding='utf-8'))
        for review in doc['reviews']:
            source = review.get('source_id','simplex_normal_forms')
            rel = review['file'].replace('\\','/')
            key = (source,rel,review_round)
            if key in seen:
                raise ValueError('Overlapping review ownership: '+str(key))
            seen.add(key)
            target = docs[source]
            candidates = [r for r in target['files'] if r.get('relative_path',r.get('path')) == rel]
            if len(candidates) != 1:
                raise ValueError('Missing or ambiguous source record: '+str(key))
            record = candidates[0]
            path = record.get('absolute_path',record.get('file'))
            if hashlib.sha256(Path(path).read_bytes()).hexdigest() != review['sha256']:
                raise ValueError('Source changed: '+path)
            if type(review['relevant']) is not int or review['relevant'] not in (0,1):
                raise ValueError('Invalid relevance: '+str(key))
            if review['relevant'] == 1:
                assert review.get('summary') and review.get('why_relevant'), key
            else:
                assert 'summary' not in review and 'why_relevant' not in review, key
            combined.append(dict(review,source_id=source,review_file=name,review_round=review_round))
            if record.get('close_review_round',0) > review_round:
                continue
            if not record.get('close_review_round'):
                record['previous_assessment'] = {k:v for k,v in record.items() if k not in ('previous_assessment',)}
            elif record['close_review_round'] < review_round:
                record.setdefault('assessment_history', []).append({k:v for k,v in record.items() if k not in ('previous_assessment','assessment_history')})
            for k in ('summary','why_relevant'):
                record.pop(k,None)
            for k,v in review.items():
                if k not in ('file','source_id'):
                    record[k] = v
            record.update(close_review_round=review_round, close_review_source=name,
                          relevance_basis='Close source review; import decision is distinct from topical relevance.',
                          review_status='semantic_review_of_stated_extent')
    for source,doc in docs.items():
        files=doc['files']
        methods=dict(collections.Counter(r['review_method'] for r in files))
        yes=sum(r['relevant']==1 for r in files)
        doc['close_review_round2_counts']={'reviewed':sum(r.get('close_review_round')==2 for r in files),'relevant':yes,'not_selected':len(files)-yes,'review_methods':methods}
        doc['close_review_round3_counts']={'reviewed':sum(r.get('close_review_round')==3 for r in files),'relevant':yes,'not_selected':len(files)-yes,'review_methods':methods}
        if 'counts' in doc:
            doc['counts'].update(relevant=yes,not_selected=len(files)-yes,review_methods=methods)
            doc['counts']['complete_file_semantic_reviews'] = sum(any(s in r['review_method'] for s in ('complete_file','full_file','complete_contract')) for r in files)
        if 'coverage' in doc:
            doc['coverage'].update(relevant_candidates=yes,semantic_review_records=sum('semantic' in r['review_method'] or 'selected_sections_and_declaration_inventory' in r['review_method'] for r in files))
        (ROOT/TARGETS[source]).write_text(json.dumps(doc,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    (ROOT/'anomalon_code/coverage.json').write_text(json.dumps({key:docs[key]['coverage'] for key in ('anomalon_lean4','anomalon_rust')},indent=2)+'\n',encoding='utf-8')
    result={'scope':'Normal-form close review rounds 2 and 3; previous assessments retained in source JSON. Relevance 1 can support a negative import decision when a source supplies a useful counterexample or warning.',
            'review_count':len(combined),'import_decisions':dict(collections.Counter(r['import_decision'] for r in combined)),'reviews':combined}
    for review_round in (2,3):
        rows=[r for r in combined if r['review_round']==review_round]
        report=dict(result,scope=f'Close review round {review_round} only; exact reading extents and source hashes are recorded per file.',review_count=len(rows),import_decisions=dict(collections.Counter(r['import_decision'] for r in rows)),reviews=rows)
        (ROOT/f'normal_forms_close_review_round{review_round}.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    (ROOT/'normal_forms_close_review.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    return result

if __name__=='__main__':
    print(json.dumps({k:v for k,v in apply_reviews().items() if k!='reviews'}))
