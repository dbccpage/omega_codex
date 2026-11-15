"""Read-only inventory and conservative relevance screen; standard library only."""
from pathlib import Path
import collections
import hashlib
import json
import os
import re

ROOT = Path(r"C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\documentation")
OUT = Path(__file__).resolve().parent
EXCLUDED = {".git", ".lake", "target", "node_modules", ".venv", "__pycache__", ".pytest_cache"}
REVISION = "159abc216f9e25d29409569a7c3c2b47da30019e"
PATTERN = re.compile(r"normal.?form|canonical|quotient|obstruction|replay|provenance|refus|witness|equivalence|admission", re.I)

# Curated after inspecting the named documents or relevant sections/records.
# The values are review judgments, not a keyword-derived claim of correctness.
CURATED = {
    "difference_and_experience_manifesto.md": (
        "Proposed relational-engine synthesis covering law-relative obstruction, supplied/admitted/observed distinctions, commuting certification diagrams, independent replay, typed terminals, and faithful descent.",
        "Direct conceptual provenance for Omega's difference, quotient, symmetry and admission work; sections 2, 3, 6 and 8 suggest explicit contracts and replay obligations.",
        ["Its philosophical, consciousness, physical, and necessity claims are not established by this source audit.", "The self-reference/zero-news generalization and claims of minimality require separate assumptions and source verification.", "Do not adopt nature or external supply as unexplained primitive premises."],
        "semantic_document_read",
    ),
    "cognitive_obstruction_modeling.md": (
        "Proposed toy geometry of belief presheaves, restriction mismatch, projected error, connection curvature, and distributed audit covers; later sections apply it to cognition and governance.",
        "Contains candidate local/global compatibility and information-loss examples that can be recast as finite, explicitly typed countermodels for Omega's obstruction and quotient studies.",
        ["A restriction mismatch is not automatically a Cech 1-cocycle or a nonzero cohomology class; coefficient algebra, differential, cocycle and quotient conditions must be supplied.", "A connection curvature is not automatically prediction error; empirical interpretation and an observation map are absent.", "Do not import the unsupported cognitive, physiological or social claims as theorems."],
        "semantic_document_read",
    ),
    "mutation_bridge/mutation_bridge_report.json": (
        "Frozen finite mutation report for 20 Python files, 240 listed mutants, kill vectors, observational equivalence classes, duplicate test separation, probe disagreement and unit-price test-cover costs.",
        "A concrete finite observational-quotient and task-relative minimum-cover example; useful for specifying a normal-form claim together with carrier, comparison class, cost and countertraces.",
        ["Historical report inspected structurally and by selected entries; tests and mutants were not rerun.", "The report's summary records 129 killed and 111 surviving mutants; these are source-reported counts, not fresh execution evidence.", "Finite mutant equivalence does not establish semantic program equivalence or detector adequacy outside the listed carrier."],
        "semantic_selected_sections_and_structural_json_inspection",
    ),
    "mutation_bridge/frozen_files_manifest.json": (
        "Digest manifest selecting 20 Python files and their test files, with source-selection provenance and a stated finite mutation scope.",
        "Provenance dependency of the mutation report and a model for binding observational equivalence or normal-form receipts to exact source and test inputs.",
        ["Manifest is a historical selection, not proof that the selected files remain unchanged or that their tests are adequate.", "The manifest explains a discrepancy between an earlier Rust/Python path rule and the actual Python-only selection."],
        "semantic_selected_sections_and_structural_json_inspection",
    ),
    "basis_mathematics.jsonl": (
        "Mixed mathematics concept and document-preview JSONL corpus, including category, group and Hilbert-space entries; it also contains repeated identifiers and truncated definition strings.",
        "A discovery index for possible algebraic presentations and quantum-state assumptions; selected category and Hilbert-space entries overlap Omega's current comparison questions.",
        ["Not a theorem source: entries include ellipsized definitions and a preview claiming Godel proves consciousness transcends its substrate, which must not be inherited.", "Retain only as a pointer for source recovery; validate individual claims against owning mathematical sources before reconstruction."],
        "semantic_selected_jsonl_records",
    ),
    "basis_physics.jsonl": (
        "Mixed physics concept corpus including gauge invariance and a substantial Hilbert-space/cognition document embedded as a JSONL record.",
        "Selected gauge and Hilbert-space records help locate already-admitted physical structure and distinguish a mathematical representation from a proposed cognition analogy.",
        ["Semantic quantum or cognition analogy does not derive a Hilbert space from Genesis.", "Physics facts and external references were not independently verified; this is a discovery source only."],
        "semantic_selected_jsonl_records",
    ),
    "basis_unification_chain.jsonl": (
        "Small cross-domain graph linking triangle/simplex, qubit, quantum field, semantic field and belief-simplex records with named morphism edges.",
        "A compact legacy idea chain to audit for missing admissions; useful as a negative-control example for distinguishing asserted arrows from constructed maps and proven preservation.",
        ["The triangle-to-Bloch-sphere and many-qubits-to-field arrows are labels, not constructed equivalences or checked derivations.", "Claims of minimality omit task, comparison class and cost; no such minimum is accepted here."],
        "semantic_selected_jsonl_records",
    ),
    "special_access_programs/ana_002_actor_skill_binding_v1.0.yaml": (
        "Generated fictional actor/skill binding and unbound-skill index; includes normal-form developer/reviewer/tester, quotient-verifier and admission-hygiene skill names.",
        "A discovery pointer to potentially useful existing audit workflows, with an explicit distinction between competence and authorization.",
        ["The listed skills themselves were not loaded or audited here; the binding does not implement a normal form or grant authority.", "No actor biography or council apparatus is needed for Omega reconstruction."],
        "semantic_selected_sections",
    ),
}


def negative_basis(rel, text):
    if rel == ".gitkeep":
        return "Empty directory marker; no reconstruction or evidence content."
    if rel.startswith(("special_access_programs/", "bureaus/", "directorates/", "nkvd/")) or rel == "ccric_apparatus.yaml":
        return "Application-specific fictional actor, council or apparatus data; incidental witness/provenance vocabulary does not supply a mathematical normal form or needed Omega dependency."
    if rel.startswith("quarantine_offense_shaped/"):
        return "Quarantined application corpus and custody note; no direct dependency for the requested Genesis/normal-form study."
    if rel.startswith("basis_") or rel == "universal_morphisms.jsonl":
        return "General domain corpus or adjacency metadata without a selected concrete Omega reconstruction use in this conservative audit."
    if rel == "test_results.md":
        return "Application-specific simulated correlation report; it does not supply a normal form, a replayable derivation, or an established cognition/geometry bridge."
    return "Application-specific cognitive/governance material; no selected concrete dependency for the current Omega difference, quotient, obstruction or normal-form work."


def run():
    records, exclusions, errors = [], [], []
    for base, dirs, files in os.walk(ROOT, followlinks=False, onerror=lambda e: errors.append(str(e))):
        for name in sorted(dirs):
            if name in EXCLUDED:
                exclusions.append({"path": (Path(base)/name).relative_to(ROOT).as_posix(), "reason": "Environment, version-control, cache or build directory; not source-review scope."})
        dirs[:] = sorted(d for d in dirs if d not in EXCLUDED)
        for name in sorted(files):
            path = Path(base)/name
            rel = path.relative_to(ROOT).as_posix()
            try:
                data = path.read_bytes()
                text = data.decode("utf-8-sig")
            except (OSError, UnicodeError) as exc:
                errors.append({"path": rel, "error": str(exc)})
                continue
            lines = text.splitlines()
            hits = [{"line": i, "text": line.strip()[:280]} for i, line in enumerate(lines, 1) if PATTERN.search(line)]
            item = {
                "source": "anomalon_cognitive_documentation",
                "file": str(path), "path": rel,
                "source_revision": REVISION,
                "sha256": hashlib.sha256(data).hexdigest(),
                "bytes": len(data), "line_count": len(lines),
                "relevant": int(rel in CURATED),
                "review_method": "automated_full_content_screen",
                "full_content_decoded": True,
                "relevance_basis": negative_basis(rel, text),
                "keyword_hit_count": len(hits),
            }
            if path.suffix == ".jsonl":
                parsed, parse_errors, uids = 0, [], []
                for i, line in enumerate(lines, 1):
                    if not line.strip(): continue
                    try:
                        obj = json.loads(line)
                        parsed += 1
                        if isinstance(obj, dict) and obj.get("uid"):
                            uids.append(obj["uid"])
                    except ValueError as exc:
                        parse_errors.append({"line": i, "error": str(exc)})
                item["jsonl_structure"] = {"parsed_records": parsed, "parse_errors": parse_errors, "duplicate_uid_occurrences": len(uids)-len(set(uids))}
            elif path.suffix == ".json":
                try:
                    obj = json.loads(text)
                    item["json_structure"] = {"valid_json": True, "top_level_keys": list(obj) if isinstance(obj, dict) else None}
                except ValueError as exc:
                    item["json_structure"] = {"valid_json": False, "error": str(exc)}
            if rel in CURATED:
                summary, why, cautions, method = CURATED[rel]
                item.update(summary=summary, why_relevant=why, limitations=cautions, review_method=method, relevance_basis="Curated content-based relevance judgment; see why_relevant.", evidence=hits[:8])
            records.append(item)
    records.sort(key=lambda r:r["path"])
    counts = collections.Counter(r["relevant"] for r in records)
    report = {
        "schema_version": "omega.source_relevance_audit.v1",
        "source_root": str(ROOT),
        "source_revision": REVISION,
        "source_revision_evidence": "Read-only git rev-parse HEAD; command-scoped safe.directory; escalation required because sandbox git -C denied access.",
        "source_status_evidence": "Read-only git status --short -- omega_engine_cognitive_operations/documentation returned empty; this does not identify untracked/ignored file custody individually.",
        "scope": "All files encountered below source root after explicit environment/build exclusions, decoded and screened in full; selected documents/records semantically inspected. This is not a semantic reading of every file.",
        "decision_meaning": {"1": "Worth retaining as a source/reference candidate for a concrete Omega use, subject to per-record limits; not certification or an instruction to import.", "0": "Not selected as relevant to this bounded normal-form/reconstruction audit; not permission to delete and not a universal judgment of value."},
        "counts": {"files": len(records), "relevant": counts[1], "not_selected": counts[0], "bytes_read": sum(r["bytes"] for r in records), "curated_semantic_reviews": len(CURATED), "errors": len(errors)},
        "excluded_directory_names": sorted(EXCLUDED), "excluded_directories": exclusions,
        "errors": errors,
        "files": records,
    }
    (OUT/"review.json").write_text(json.dumps(report, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")
    (OUT/"relevant_files.json").write_text(json.dumps({"schema_version": report["schema_version"], "source_root": str(ROOT), "source_revision": REVISION, "scope": report["scope"], "files": [r for r in records if r["relevant"]]}, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")
    print(json.dumps(report["counts"]))


if __name__ == "__main__":
    run()
