"""Read-only full-text screening; not a substitute for a semantic review."""
from pathlib import Path
import collections
import hashlib
import json
import os
import re
import shutil

SOURCE = Path(r'C:\Users\a343o\source\repos\simplex-normal-forms')
DEST = Path(__file__).resolve().parent
OMEGA = DEST.parents[2]
EXCLUDE = {'.git', '.lake', 'target', 'node_modules', '.venv', '__pycache__', '.pytest_cache'}
TEXT = {'.md', '.yaml', '.yml', '.json', '.jsonl', '.py', '.txt', '.sql', '.svg', '.toml', '.html', '.js', '.css', '.cjs', '.ipynb', '.lock', '.gitignore'}
MANUAL = {
 'contracts/nf.derivation.pdnf.yaml': ('Primitive Difference declaration: positive witness presence plus admitted irreflexivity forces distinct related terms; witness multiplicity is erased.', 'Matches PrimitiveDifference and OccurrenceLadder; a witness count remains an admitted datum, not a performed act.'),
 'contracts/nf.derivation.obnf.yaml': ('Obstruction Relativization declaration: collisions are tested against a named protected law, with admissible collisions distinguished from obstructions.', 'Matches Omega quotient/readout obstructions and prevents turning every identification into a defect.'),
 'contracts/nf.derivation.scnf.yaml': ('Separation Cost declaration requires a named measure, grammar, isomorphism relation, all minimizers, and explicit ties.', 'Directly supports the repository requirement to scope minima by task, alternatives and cost, while leaving the measure admitted.'),
 'contracts/nf.epistemic.odnf.yaml': ('Proposed Observer Distinguishability contract with measurement contexts, explicit equivalences, transport maps, and an unverified cochain obstruction template.', 'Useful comparison to MirrorNonIdentification and ZeroEquivalence; verification_status is absent and observer/cochain structure is additional admission.'),
 'contracts/nf.change.rational_quotient.yaml': ('Exact rational quotient canonicalizer specification: equivalence is difference in im(d0), representatives have zero pivot coordinates, and returned gauges must replay exactly.', 'A concrete candidate quotient normal form with soundness, idempotence, completeness and determinism laws; fixed ordering is admitted, and the referenced implementation/evidence is missing from this checkout.'),
 'contracts/nf.change.sign_switching.yaml': ('Binary graph switching canonicalizer specification: a fixed edge-order forest is zeroed by vertex gauges, retaining cycle and loop parities.', 'Connects finite obstruction, gauge normalization and holonomy to an explicit equivalence class; graph, order and gauge action are admitted, and referenced implementation/evidence is missing here.'),
 'normal_forms/contract_paths.py': ('Resolves canonical contract, index, standard and schema paths, selecting bundled resources when present.', 'Explains catalog provenance and package ownership; a new Omega audit should resolve actual canonical owners rather than use stale legacy relative paths.'),
}
PARTIAL = {'README.md', 'normal_forms/ir_kernel.py', 'normal_forms/catalog.py', 'contracts/_golden_nfs/standard.yaml', 'contracts/_golden_nfs/normal_form_definitions.yaml', 'contracts/_golden_nfs/normal_form_contract_schema.yaml', 'pyproject.toml', 'LICENSE'}
TOPICS = {
 'difference_and_witness': r'primitive difference|witnessed difference|irreflexiv|witness.map|admitted.cut',
 'quotient_and_observer': r'zero.equivalence|epistemic quotient|observer.distinguish|mirror.non.ident|canonicaliz|equivalence.class|quotient',
 'obstruction_and_gauge': r'obstruction|cochain|holonomy|sign.switch|gauge|boundary.nilpot|hodge',
 'evidence_and_claim_scope': r'loss.ledger|protected.law|axiom|proof.obligation|counterexample|idempotence|dependency.preservation',
}
PATTERNS = {k: re.compile(v, re.I) for k, v in TOPICS.items()}


def description(text, path):
    if path.suffix == '.py':
        m = re.search(r'(?s)(?:^|\n)(?:[rubfRUBF]*)(?:"""|\'\'\')(.*?)(?:"""|\'\'\')', text)
        if m:
            return 'Python module: ' + ' '.join(m.group(1).split())[:480]
        declarations = re.findall(r'^(?:class|def)\s+([A-Za-z_][A-Za-z_0-9]*)', text, re.M)
        return 'Python declarations: ' + ', '.join(declarations[:10])
    if path.suffix in {'.yaml', '.yml'}:
        name = re.search(r'^\s+name:\s*(.+)', text, re.M)
        anomaly = re.search(r'^\s+excludes_anomaly:\s*(.+)', text, re.M)
        return 'YAML specification' + (': '+name.group(1) if name else '') + ('; excludes anomaly: '+anomaly.group(1) if anomaly else '')
    headings = re.findall(r'^#{1,4}\s+(.+)', text, re.M)
    if headings:
        return 'Document sections: ' + '; '.join(headings[:6])[:650]
    if path.suffix == '.svg':
        visible = re.findall(r'<(?:title|text)[^>]*>([^<]+)', text)
        return 'SVG diagram labels: ' + '; '.join(visible[:8])[:500]
    clean = ' '.join(text.split())
    return path.suffix.lstrip('.').upper() + ' artifact, opening content: ' + clean[:350]


def main():
    DEST.mkdir(parents=True, exist_ok=True)
    records, excluded, errors = [], [], []
    for base, dirs, files in os.walk(SOURCE, onerror=lambda err: errors.append(str(err))):
        for name in sorted(set(dirs) & EXCLUDE):
            excluded.append(str((Path(base)/name).relative_to(SOURCE)).replace('\\','/'))
        dirs[:] = sorted(d for d in dirs if d not in EXCLUDE and not (Path(base)/d).is_symlink())
        for name in sorted(files):
            p = Path(base)/name
            rel = p.relative_to(SOURCE).as_posix()
            try:
                blob = p.read_bytes()
            except OSError as err:
                errors.append(str(err)); continue
            rec = {'file': str(p), 'relative_path': rel, 'size_bytes': len(blob), 'sha256': hashlib.sha256(blob).hexdigest(), 'relevant': 0, 'review_method': 'automated_binary_inventory', 'relevance_basis': 'Binary or packaged artifact not selected as a reconstruction source; visual contents not inspected.'}
            text = None
            if p.suffix.lower() in TEXT or not p.suffix:
                try:
                    text = blob.decode('utf-8-sig')
                except UnicodeDecodeError:
                    try: text = blob.decode('cp1252')
                    except UnicodeDecodeError: pass
            if text is not None:
                topics = [k for k, regex in PATTERNS.items() if regex.search(text)]
                operations = rel.startswith(('docs/verification/', 'web/', '.github/', 'overnight/', 'simplex_normal_forms.egg-info/')) or rel in {'render.yaml', '.gitignore'}
                strong = bool(topics) and not operations
                rec.update(relevant=int(strong), review_method='automated_full_text_topic_screen', relevance_basis='Content matches explicit Omega reconstruction topics.' if strong else 'No selected reconstruction topic, or application/deployment/build metadata outside the current reconstruction-source selection.')
                if strong:
                    evidence = []
                    for topic in topics:
                        match = PATTERNS[topic].search(text)
                        start, stop = max(0,match.start()-70), min(len(text),match.end()+180)
                        evidence.append({'topic':topic, 'excerpt':' '.join(text[start:stop].split())})
                    rec.update(summary=description(text,p), why_relevant='Candidate reference for '+', '.join(topics)+'. This is topic relevance, not validation of its claims or proof of a needed import.', evidence=evidence)
                if rel in PARTIAL:
                    rec['review_method'] += '_with_agent_excerpt_review'
                if rel in MANUAL:
                    rec.update(relevant=1, review_method='agent_semantic_review_of_complete_file', summary=MANUAL[rel][0], why_relevant=MANUAL[rel][1], relevance_basis='Complete file inspected against Omega contribution rules and existing module scope.')
            records.append(rec)
    records.sort(key=lambda x:x['relative_path'])
    # Byte identity is stronger than legacy index prose. Limit comparison to source-like
    # Omega files and prune this output so newly copied files cannot count as prior art.
    by_hash = collections.defaultdict(list)
    for base, dirs, files in os.walk(OMEGA):
        dirs[:] = [d for d in dirs if d not in EXCLUDE and not (Path(base)/d).is_relative_to(DEST.parent)]
        for name in files:
            p = Path(base)/name
            if p.suffix.lower() not in {'.yaml','.yml','.py','.md','.sql','.json','.toml'}: continue
            if p.stat().st_size > 2000000: continue
            by_hash[hashlib.sha256(p.read_bytes()).hexdigest()].append(p.relative_to(OMEGA).as_posix())
    for rec in records:
        existing = by_hash.get(rec['sha256'])
        if existing: rec['already_present_byte_identical'] = existing
    pin = (SOURCE/'.git/refs/heads/main').read_text().strip()
    selected = ['contracts/nf.change.rational_quotient.yaml','contracts/nf.change.sign_switching.yaml','contracts/_golden_nfs/standard.yaml','contracts/_golden_nfs/normal_form_contract_schema.yaml']
    copies = []
    for rel in selected:
        rec = next(r for r in records if r['relative_path']==rel)
        if rec.get('already_present_byte_identical'):
            copies.append({'source_relative_path':rel,'action':'reference_existing_identical','existing_paths':rec['already_present_byte_identical'],'sha256':rec['sha256']})
            continue
        target = DEST/'reference_copies'/rel
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(SOURCE/rel,target)
        assert hashlib.sha256(target.read_bytes()).hexdigest()==rec['sha256']
        copies.append({'source_relative_path':rel,'action':'copied_verbatim_reference_only','destination':target.relative_to(OMEGA).as_posix(),'sha256':rec['sha256']})
    license_target = DEST/'reference_copies/LICENSE'
    license_target.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(SOURCE/'LICENSE',license_target)
    metadata = {'schema_version':'omega.source_relevance_review.v1','source_root':str(SOURCE),'source_revision':pin,'revision_method':'read .git/HEAD and loose refs/heads/main; root agent independently confirmed with escalated read-only git rev-parse HEAD','working_tree_clean_status':'root agent confirmed git status --porcelain=v1 --untracked-files=no empty; untracked status not asserted; exact current working-tree bytes pinned by per-file SHA-256','review_scope':'Every included file was read for hashing; every decodable text file was screened in full. Only records marked agent_semantic_review_of_complete_file received complete-file semantic review. Other 1/0 values are preliminary topic selections, not final keep/delete decisions.','excluded_directory_names':sorted(EXCLUDE),'excluded_directories':excluded,'errors':errors,'counts':{'files':len(records),'relevant':sum(r['relevant'] for r in records),'not_selected':sum(1-r['relevant'] for r in records),'complete_file_semantic_reviews':sum(r['review_method']=='agent_semantic_review_of_complete_file' for r in records),'review_methods':dict(collections.Counter(r['review_method'] for r in records))}}
    (DEST/'review.json').write_text(json.dumps(dict(metadata,files=records),indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
    (DEST/'copy_manifest.json').write_text(json.dumps({'source_root':str(SOURCE),'source_revision':pin,'status':'reference_only_no_implementation_or_verification_adopted','license':{'LICENSE':'Apache-2.0 text','pyproject.toml':'MIT metadata','resolution':'inconsistent upstream; original LICENSE preserved; reconcile before redistribution'},'copies':copies,'license_copy_sha256':hashlib.sha256(license_target.read_bytes()).hexdigest(),'dependency_limits':['Contract schema_ref paths are preserved verbatim and can be stale.','Canonicalizer implementation code/bqnf_sign_evaluator.py, docs/normal_form_audit.md and code/tests/test_normal_form_laws.py referenced by the two contracts are absent from this source checkout.','Schema copy may be unnecessary where an identical Omega copy already exists; reference those paths instead.','No upstream tests, builds or validators were executed; catalog validator imports PyYAML, absent from the Omega standard-library-only dependency policy.']},indent=2)+'\n',encoding='utf-8')
    print(json.dumps(metadata['counts']))


if __name__=='__main__': main()
