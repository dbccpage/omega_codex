"""Reproducible, conservative discovery screen; not a paper validity review."""
import collections
import hashlib
import json
import os
from pathlib import Path
import re

OUT = Path(__file__).resolve().parent
ROOTS = {
    'coda_markdown': Path(r'C:\Users\a343o\source\repos\anomalon\omega_engine_library\coda_library\markdown'),
    'ana_library': Path(r'C:\.ana\library'),
}
RULES = {
    'normal_forms': (r'\b(?:normal forms?|canonical forms?|canonicali[sz]ation|confluen\w*|term rewriting)\b', 'Compare explicit equivalence relations, representative selection, and termination/confluence obligations for proposed normal forms.'),
    'quotient_observation': (r'\b(?:bisimulation|observational equivalence|behavioral equivalence|behavioural equivalence|quotient types?|non.identifiability|identifiability|indistinguishability)\b', 'Prior art for observation-relative quotients and non-identification; a bridge to the admitted Omega readout must be specified.'),
    'cochain_obstruction': (r'\b(?:discrete hodge|hodge decomposition|cochain complex(?:es)?|cohomological obstructions?|obstruction theory|holonomy|cocycles?)\b', 'Possible cochain, residual, or cycle-invariant methods for WDP; carrier, maps, coefficients, and norm remain explicit admissions.'),
    'formal_verification': (r'\b(?:lean 4|lean4|lean theorem prover|proof assistants?|dependent type theory|homotopy type theory|proof certificates?|proof.carrying|trusted kernel)\b', 'Possible methods for small checked slices and evidence receipts; this local transcription is not a checked proof.'),
    'finite_quantum': (r'\b(?:mutually unbiased bases|finite quantum|quantum contextuality|bell inequalities|bell inequality|chsh|tsirelson|kochen.specker|sign problem|stoquastic)\b', 'Potential later quantum or sign-obstruction comparison; no derivation from primitive difference follows from topical relevance.'),
    'symmetry_choice': (r'\b(?:torsors?|group actions?|equivariant|equivariance|symmetry breaking|choiceless|automorphism groups?)\b', 'Potential symmetry/choice comparison for relabeling-invariant constructions; an exact finite comparison task is still required.'),
}
COMPILED = {key: re.compile(pattern, re.I) for key, (pattern, _) in RULES.items()}
PROBES = {
    'normal_forms': ['normal form', 'canonical form', 'canonicaliz', 'canonicalis', 'confluen', 'term rewriting'],
    'quotient_observation': ['bisimulation', 'observational equivalence', 'behavioral equivalence', 'behavioural equivalence', 'quotient type', 'identifiability', 'indistinguishability'],
    'cochain_obstruction': ['discrete hodge', 'hodge decomposition', 'cochain complex', 'cohomological obstruction', 'obstruction theory', 'holonomy', 'cocycle'],
    'formal_verification': ['lean 4', 'lean4', 'lean theorem prover', 'proof assistant', 'dependent type theory', 'homotopy type theory', 'proof certificate', 'proof-carrying', 'trusted kernel'],
    'finite_quantum': ['mutually unbiased bases', 'finite quantum', 'quantum contextuality', 'bell inequalit', 'chsh', 'tsirelson', 'kochen', 'sign problem', 'stoquastic'],
    'symmetry_choice': ['torsor', 'group action', 'equivariant', 'equivariance', 'symmetry breaking', 'choiceless', 'automorphism group'],
}

def compact(s, limit=750):
    s = re.sub(r'\s+', ' ', s).strip()
    return s[:limit] + ('...' if len(s) > limit else '')

def identity_and_brief(text):
    text = text[:50000]
    title = re.search(r'^#\s+(.+)$', text, re.M)
    if not title:
        title = re.search(r'^title:[ \t]*(.+(?:\n[ \t]+[^\n]+)*)', text, re.M)
    title = compact(title.group(1)).strip('\"\'') if title else '(no title extracted)'
    brief = re.search(r'^## Research brief\s*\n(.*?)(?=\n## |\Z)', text, re.M | re.S)
    if not brief:
        brief = re.search(r'^(?:#{1,4}\s*)?(?:Abstract|ABSTRACT)\s*\n(.*?)(?=\n\s*#{1,4}\s|\n\s*(?:1\.?\s+Introduction|1\s*\nIntroduction)|\Z)', text, re.M | re.S)
    if brief:
        body = brief.group(1).strip()
    else:
        # Opening source text, excluding historical reader-edition boilerplate.
        marker = '~~~~text\n'
        raw = text.split(marker, 1)[-1]
        raw = re.sub(r'^---\s*\n.*?\n---\s*\n', '', raw, count=1, flags=re.S)
        body = raw[:9000]
    return title, body

def main():
    seen = {}
    duplicate_groups = collections.defaultdict(list)
    counts = {}
    candidates = []
    for source, root in ROOTS.items():
        records = []
        errors = []
        for base, dirs, files in os.walk(root, onerror=lambda e: errors.append(str(e))):
            dirs.sort()
            for name in sorted(files):
                path = Path(base) / name
                rel = path.relative_to(root).as_posix()
                record = {'source': source, 'file': rel, 'absolute_path': str(path), 'review_method': 'automated_full_content_topic_screen', 'decision_scope': 'discovery candidate under declared rules; no deletion recommendation', 'human_reviewed': False}
                try:
                    data = path.read_bytes()
                    digest = hashlib.sha256(data).hexdigest()
                    record.update(bytes=len(data), sha256=digest)
                    duplicate_groups[digest].append({'source':source,'file':rel})
                    if digest in seen:
                        extracted = seen[digest]
                        record['byte_identical_to'] = extracted['location']
                    else:
                        text = data.decode('utf-8-sig', errors='replace')
                        title, brief = identity_and_brief(text)
                        # Every byte is decoded and scanned. Selection requires evidence in
                        # title/abstract/opening, to avoid bibliography-only keyword matches.
                        lowered = text.lower()
                        full_hits = {k: any(probe in lowered for probe in probes) for k,probes in PROBES.items()}
                        focus = title + '\n' + brief
                        matches = {k: p.search(focus) for k,p in COMPILED.items() if full_hits[k]}
                        topics = [k for k,m in matches.items() if m]
                        evidence = []
                        for key in topics:
                            match = matches[key]
                            start, end = max(0,match.start()-120), min(len(focus),match.end()+200)
                            evidence.append({'topic':key,'matched_text':match.group(), 'excerpt':compact(focus[start:end],400), 'region':'title_or_abstract_or_opening'})
                        extracted = {'location':{'source':source,'file':rel}, 'title':title,'brief':brief,'topics':topics,'evidence':evidence,'full_text_topics':[k for k,v in full_hits.items() if v]}
                        seen[digest] = extracted
                    topics = extracted['topics']
                    # Library-wide historical tables contain quoted titles, not one source.
                    if name == 'library_relevance_matrix.md':
                        topics = ['formal_verification']
                    relevant = int(bool(topics))
                    record.update(relevant=relevant, relevant_label='yes' if relevant else 'no', relevance_basis='topic evidence in title/abstract/opening' if relevant else 'no declared relevance rule matched title/abstract/opening; provisional negative', full_text_topics=extracted['full_text_topics'])
                    if relevant:
                        record.update(title=extracted['title'], summary=compact(extracted['brief']), summary_method='extracted source abstract/opening, not independently validated', why_relevant=[RULES[k][1] for k in topics], topics=topics, content_evidence=extracted['evidence'])
                        if name == 'library_relevance_matrix.md':
                            record.update(summary='Historical Omega Engine library triage matrix, with old relevance scores, copy recommendations, and a claim of prior cleanup. Its scope and date differ from this Omega Codex audit.', why_relevant=['Discovery/provenance aid only. Existing scores and deletion advice were not adopted or executed.'])
                        candidates.append({k:record[k] for k in ['source','file','title','topics','bytes']})
                except (OSError, UnicodeError) as exc:
                    record.update(relevant=None,relevant_label='unassessed',review_method='read_failed',error=str(exc))
                    errors.append(str(path)+': '+str(exc))
                records.append(record)
                if len(records) % 250 == 0:
                    print(json.dumps({'progress_source':source,'files':len(records),'latest':rel}),flush=True)
        metadata = {'source_root':str(root),'source_revision':'159abc216f9e25d29409569a7c3c2b47da30019e' if source=='coda_markdown' else None,'revision_limit':'Anomalon tracked files clean at audit start; .ana is an unversioned library snapshot, hashes bind content.','files':len(records),'bytes':sum(r.get('bytes',0) for r in records),'positive_candidates':sum(r.get('relevant')==1 for r in records),'negative_screen_results':sum(r.get('relevant')==0 for r in records),'unassessed':sum(r.get('relevant') is None for r in records),'human_reviewed':0,'exclusions':[],'walk_errors':errors,'limits':['Full-content automated screening is not close reading, theorem verification, bibliographic verification, or a definitive negative relevance judgment.','Full text is scanned; title/abstract/opening evidence controls positive candidate selection. Bibliography-only matches are not enough.','No source was deleted or copied. Binary numeric relevance is a provisional discovery decision, not a file disposal recommendation.']}
        (OUT/(source+'.json')).write_text(json.dumps({'metadata':metadata,'files':records},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
        counts[source] = metadata
    duplicates = {k:v for k,v in duplicate_groups.items() if len(v)>1}
    (OUT/'duplicates.json').write_text(json.dumps({'method':'SHA256 equality across both requested roots; no deletion or canonical-copy preference','groups':duplicates},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    (OUT/'candidates.json').write_text(json.dumps(candidates,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    (OUT/'screen_summary.json').write_text(json.dumps({'sources':counts,'distinct_contents':len(seen),'duplicate_groups':len(duplicates),'rules':{k:{'focus_pattern':v[0],'full_text_probes':PROBES[k],'rationale':v[1]} for k,v in RULES.items()}},indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'sources':counts,'distinct_contents':len(seen),'duplicate_groups':len(duplicates)}))

if __name__ == '__main__':
    main()
