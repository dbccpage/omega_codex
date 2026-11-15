"""Read-only source screening; no legacy source is executed or imported."""
from pathlib import Path
import collections
import hashlib
import json
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
ANOMALON = Path(r"C:\Users\a343o\source\repos\anomalon")
ROOTS = {"anomalon_lean4": ANOMALON / "lean4", "anomalon_rust": ANOMALON / "omega_engine/crates_rs"}
SKIP = {".git", ".lake", "target", "node_modules", ".venv", "__pycache__", ".pytest_cache"}
BUILD_EXT = {".hash", ".olean", ".ilean", ".trace", ".blob", ".o", ".obj", ".dll", ".exe"}
PATTERNS = {
    "normal_form": r"normal[ _-]?form|canonicali[sz]|smith_normal|canonical_pair",
    "quotient_descent": r"quotient|factor(?:ization|isation).{0,30}through|fiber.invarian|fibre.invarian|non.factor|lumpability",
    "cochain_obstruction": r"cochain|coboundary|cohomolog|homolog|hodge|holonomy|projection.leakage|projection.obstruction|cycle.circulation",
    "genesis_difference": r"primitive.difference|witnessed.difference|genesis|irreflexiv|shadow.collision|distinguishab",
    "evidence_replay": r"receipt.replay|replay.sound|checkProof|checkCountermodel|proof.certificate|countermodel.certificate|source.bound|source.hash|deterministic.replay|merkle",
    "finite_quantum_bridge": r"born.rule|gleason|complex.tensor|phase.blind|contextuality|entangle|mutually.unbiased|chsh|finite.quantum",
    "finite_structure": r"simplicial|boundary.operator|chain.complex|semiring|permutation.group|symmetric.group|torsor|operad",
}
RX = {k: re.compile(v, re.I) for k, v in PATTERNS.items()}
WHY = {
    "normal_form": "Candidate source for canonical representatives, normal-form contracts or normalization checks; a named normal form is not itself a uniqueness proof.",
    "quotient_descent": "Connects to Omega Codex's ZeroEquivalence and BehavioralQuotient questions: which observables and transitions survive an identification.",
    "cochain_obstruction": "Connects to the existing WitnessedDifference cochain, local/global obstruction and repair modules under explicitly supplied algebraic data.",
    "genesis_difference": "Connects to PrimitiveDifference, OccurrenceLadder, MirrorNonIdentification and the distinction between admitted relations and performed witnessing.",
    "evidence_replay": "Candidate for source-bound replay and certificate checking alongside AdmissionReplay; source reading does not establish an operational witness.",
    "finite_quantum_bridge": "Potential downstream finite quantum reconstruction reference; requires separate bridge assumptions and cannot discharge a Genesis-to-Hilbert gap merely by import.",
    "finite_structure": "Potential finite algebraic substrate for the repository's simplicial, group-action and cochain work; structure must be admitted explicitly.",
}
MANUAL = {
    "lean4/AntimorphicInvolution.lean": ("full_file_semantic_read", "Directed edge reversal involution and indexed path reversal; proves only the empty-path concatenation reversal case, then specializes admitted non-collapse and retraction hypotheses.", "Useful comparison to primitive symmetry and path transport, with precise proof boundaries. It does not prove general path reversal composition, construct an admissible stage lift or establish nonabelian torsion."),
    "omega_engine/crates_rs/omega_general_relativity/src/spectral_triple.rs": ("full_file_semantic_read", "Initial degree/label scaffold followed by an actual integer symmetric Dirac-matrix witness anticommuting with a declared diagonal chirality; shape, signs, symmetry and anticommutation are checked.", "Potential downstream finite graded-operator example, distinct from a reconstruction of a spectral triple from Genesis. Unlike the initial placeholder, its appended witness has concrete algebraic invariants; tests were not run."),
    "omega_engine/crates_rs/omega_category_theory/src/coend.rs": ("selected_sections_and_declaration_inventory", "Declared finite diagonal contributions and dinaturality witness data with union/find identification, input validation and dinaturality checking interfaces.", "Potential finite quotient-construction reference for category-level extensions. The declaration is about supplied finite data; general coend universality is not established by this audit."),
    "omega_engine/crates_rs/omega_contracts/src/contract_descriptors.rs": ("selected_sections_and_declaration_inventory", "Primitive mathematical descriptor/binding registry with formulas, domains, codomains, forbidden interpretations and dependency identifiers; declares mathematical_definition_wip and customer claims disabled.", "Useful claim-schema reference that distinguishes mathematical descriptions from runtime bindings. Registry entries alone are not mathematical witness verification or normalization algorithms."),
    "omega_engine/crates_rs/omega_quantum_physics/src/power_rule_outcomes.rs": ("selected_sections_and_declaration_inventory", "Exact rational power-law outcome normalization on supplied orthonormal contexts, with a finite search for context-dependent weights of shared rays and explicit invalid-input refusals.", "Direct downstream comparator for Born-rule/Parseval bridges; the file explicitly does not prove Gleason and covers real rational contexts rather than complex amplitudes."),
    "omega_engine/crates_rs/omega_solvers/src/cert_phi1_distribution.rs": ("selected_sections_and_declaration_inventory", "Exact rational distribution-sensitive ground-state bound certificate with source receipts, resource limits, positive-gap premise and explicit zero-load branch.", "Useful evidence-binding and premise-audit example for finite obstruction certificates; its supplied alpha is not independently certified as a graph Fiedler eigenvalue."),
    "omega_engine/crates_rs/omega_symbol_game/src/foundation/dda.rs": ("selected_sections_and_declaration_inventory", "Explicit structure delta and loss records with named projections and invariant checks around admitted difference events.", "Candidate comparison for loss and retention ledgers; named projection recomputation must stay separate from an endogenous acquired witness."),
    "omega_engine/crates_rs/omega_wdp/src/genesis_construction.rs": ("selected_sections_and_declaration_inventory", "Literal-seed event replay, bounded construction limits, comparison with a deduplicating Genesis source regime, and a separately requested incidence interpretation using geometry/homology owners.", "Direct reconciliation source for OccurrenceLadder and construction/replay boundaries; token spelling alone is explicitly insufficient to construct incidence cells."),
    "omega_engine/crates_rs/omega_wdp/src/examples/genesis_bell.rs": ("full_file_semantic_read", "Runs three declared preparation/protocol examples, certifies finite extension feasibility and prints local-extension or Farkas witnesses, prior differences and collision evidence.", "Relevant concrete downstream finite Bell experiment specification. Source scope is declared protocols and supplied preparation laws, with no quantum-realization claim; it was not executed here."),
    "omega_engine/crates_rs/omega_operads/src/operad_runtime.rs": ("selected_sections_and_declaration_inventory", "Bounded planar inventory wire parsing and runtime dispatch through the existing operad kernel normalization, with request schemas and input-permutation support.", "Potential normalization adapter reference rather than a standalone normalizer; depends on the existing sovereign kernel and supplied operation inventory."),
    "lean4/NormalFormsCore.lean": ("selected_sections_and_declaration_inventory", "Relational normal-form tags, BCNF/3NF Boolean checkers, BQNF route functions, extrema/quantile maintenance and observer freshness models. The scalar-maximum counterexample distinguishes [10,9] and [10,2] after deleting the maximum.", "Useful source of concrete report-insufficiency examples and routing contracts. Several route theorems evaluate supplied Boolean fields rather than deriving exactness; the cochain-named extrema function is a list pair, not a general cohomological result."),
    "lean4/research_programs/normal_forms/BQNF.lean": ("selected_sections_and_declaration_inventory", "Irreflexive witnessed-pair separation, integer triangular coboundaries and repairs, three-cycle circulation obstruction, scalar-mean insufficiency, SUM/COUNT extension and terminal routes.", "Combines finite quotient collisions with explicit repair-versus-extension boundaries. A candidate adapter must preserve its integer carrier and distinguish supplied extension availability from acquired witnessing."),
    "lean4/PrimitiveDifference.lean": ("selected_sections_and_declaration_inventory", "Residual zero-equivalence, its quotient, congruence requirements for value descent, factorization existence/uniqueness, paired readouts and local-green/global-red obstructions.", "Direct provenance comparison for Omega ZeroEquivalence and LocalGlobalObstruction. The legacy residual structure differs from Omega's initial bare irreflexive relation, so identical terminology must not imply identical assumptions."),
    "lean4/ShadowFactorization.lean": ("full_file_semantic_read", "Facade aliases for shadow collision blocking total decoding, quotient descent iff fiber invariance, persistence under coarsening, and the requirement that extra observations separate collisions.", "Strong comparison source for MirrorNonIdentification and observer adapter completeness. Explicitly excludes a target-coordinate projection tautology from constructive repair claims; wrapper aliases add no new proof strength."),
    "lean4/LggrNonFactorization.lean": ("full_file_semantic_read", "Wrapper aliases for a finite local-green/global-red collision, inability of its local dashboard quotient to carry a global classifier or defect, and undeclared-bridge-map refusal.", "Relevant to LocalGlobalObstruction and provenance boundaries. The file itself records unresolved LGGR package/import availability; this audit does not establish that it currently elaborates."),
    "lean4/research_programs/level_engine/MirrorPairs.lean": ("full_file_semantic_read", "Exact-rational complex-pair arithmetic with concrete positive and negative fixture verdicts for sum, product and conjugation.", "Useful finite readout fixture design for GaussianIntQuantumReadout; its decide theorems concern explicit fixtures rather than a general reconstruction of complex arithmetic."),
    "lean4/research_programs/level_engine/ClassOperations.lean": ("full_file_semantic_read", "Finite bit-mask cochains, coboundary reduction, quadratic edge operations, class preservation and naturality checks on declared finite complexes and selected fixtures.", "Potential finite counterexamples for higher simplicial cohomology operations. Quantification in fixture checks is bounded by declared maps and test cochains; fixture success is not an unrestricted naturality theorem."),
    "lean4/research_programs/wdp_reasoning/ExecutableReasoning.lean": ("selected_sections_and_declaration_inventory", "Finite Horn theory indices, replayable proof certificates and Boolean model certificates; checker soundness, proof/model binding, verdict exclusivity and graph reachability correspondence declarations.", "Potential source of a small reasoning-certificate normal-form proposal connected to AdmissionReplay. Interpretation into external worlds still needs an admitted interpretation and is distinct from a performed internal witness."),
    "omega_engine/crates_rs/omega_contracts/src/normal_forms.rs": ("selected_sections_and_declaration_inventory", "Serde normal-form contract identity, classification and envelope structs with AuthorityEffect::None defaults and AuthorityTagged integration.", "Useful schema interoperability reference for simplex contracts. Deserialization and metadata do not establish normalization, certification or authority."),
    "omega_engine/crates_rs/omega_linear_algebra/src/pair_table_canonical.rs": ("full_file_semantic_read", "Exact joint lexicographic canonicalization of square tables under the same vertex permutation, optional transported decoration, witnessing permutation and complete n! enumeration budget.", "Best executable normal-form candidate: it states task, comparison class, ordering and refusal boundary. Requires semiring matrices, permutation enumerator and push-forward dependencies; generic appended mutation smoke test does not verify canonicality."),
    "omega_engine/crates_rs/tests/omega_linear_algebra/pair_table_canonical.rs": ("selected_sections_and_declaration_inventory", "Regression cases for shared permutations across all tables, complete three-table orbit minima/witnesses, malformed inputs and insufficient enumeration budgets, followed by generic boundary scaffolding.", "Relevant companion evidence specification for joint table normalization; tests were inspected, not run, and generic boundary assertions are weaker than normalization mutation checks."),
    "omega_engine/crates_rs/omega_types/src/observer_quotient.rs": ("selected_sections_and_declaration_inventory", "Typed observer-quotient metadata carrying observer, carrier, relation, source quotient and replay hashes; constructor checks dimensions, nonzero hashes and carrier equality.", "Useful example of provenance binding limits: metadata consistency does not calculate or verify the represented equivalence relation. Keep it distinct from Omega's quotient theorems."),
    "omega_engine/crates_rs/omega_wdp/src/po000_projection_obstruction.rs": ("full_file_semantic_read", "Declared rational matrix projection problems, recomputable diagnostics and equality-bound receipts; private shape witness rejects nonsquare/mismatched matrices and state lengths.", "Direct source for a projection diagnostic receipt contract tied to the whole supplied problem. Explicitly disclaims finite-time exponential and operational quantum assertions."),
    "omega_engine/crates_rs/omega_wdp/src/genesis_refusal.rs": ("selected_sections_and_declaration_inventory", "Separate Genesis refusal comparison disciplines and events, refusal state carrying admitted data/tags/forms/instances, and a distinct finite constitution/represented-world model.", "Useful comparison to RetentionAndRefusal and OccurrenceLadder; the source says these are distinct supplied models, not extra toggles of one passage state."),
    "omega_engine/crates_rs/omega_homology/src/smith_normal_form.rs": ("selected_sections_and_declaration_inventory", "Integer Smith invariant-factor computation for rational boundary matrices with integer-entry checks and checked i128 arithmetic, plus torsion extraction interfaces.", "Candidate downstream integer-chain normal form beyond rational Betti ranks. Needs independent witness matrices and divisibility/chain checks before any certification claim; overflow and noninteger inputs are explicit refusal cases."),
}

MANUAL_NO = {
    "omega_engine/crates_rs/omega_number_theory/src/integer_factorization.rs": "Bounded integer prime factorisation is not quotient factorization. No current normal-form reconstruction dependency was established; previous selection was a lexical false positive.",
    "omega_engine/crates_rs/omega_linear_algebra/src/exact_field/test_support.rs": "Test-only small scalar implementations and deterministic generators. No concrete reuse requirement established for the proposed small standard-library normal-form slice.",
    "omega_engine/crates_rs/tests/omega_quantum_physics/channels/support.rs": "Channel-test matrix/packet constructors; the cochain term occurs in an imported support type. No independent normal-form algorithm or required reuse link identified.",
    "omega_engine/crates_rs/omega_mub/src/bin/mub6_smale_sentry.rs": "CLI quartet-system adapter; the previous normal-form hit was filesystem canonicalize, not mathematical canonicalization. No bounded Omega reconstruction dependency established.",
    "omega_engine/crates_rs/omega_engines/src/examples/benchmarks.rs": "Synthetic raw-versus-directed-search benchmark over candidate classes. Canonical-representative terminology alone does not establish a mathematical normal-form theorem or a currently needed implementation dependency.",
    "omega_engine/crates_rs/tests/omega_mub/test_target_b1_continuous_chaining.rs": "Specialized MUB continuation tests and AST float audit. Its imported cochain type alone is insufficient to select this large integration suite for the current bounded normal-form work; no tests executed.",
}


def semantic_prefix(text):
    # Keep substantive witnesses that sometimes occur AFTER an Origin marker.
    # Blank imports and generated provenance lines rather than truncating the file.
    # Retain line breaks so evidence line numbers still refer to the real source.
    lines = text.splitlines(keepends=True)
    in_use = False
    for i,line in enumerate(lines):
        stripped = line.strip()
        if re.match(r"(?:pub(?:\([^)]*\))?\s+)?use\s+", stripped):
            in_use = True
        drop = in_use or stripped.startswith(("// Origin:", "// Claim:", "// Scope Fence:", "// Mutation Accounting:")) or "fs::canonicalize" in stripped
        if drop:
            lines[i] = "\n" if line.endswith("\n") else ""
        if in_use and ";" in stripped:
            in_use = False
    return "".join(lines)


def extract(text):
    symbols = re.findall(r"(?m)^\s*(?:pub(?:\([^)]*\))?\s+)?(?:theorem|def|structure|inductive|fn|struct|enum|trait)\s+([\w.:]+)", text)
    docs = []
    for line in text.splitlines():
        clean = re.sub(r"^\s*(?://[/!]?|/[-*!]+|[-*!]+/|#)\s*", "", line).strip()
        if line.lstrip().startswith(("//!", "///", "# ")) and len(clean) > 15:
            docs.append(clean[:240])
        if len(docs) == 3:
            break
    return symbols[:12], docs


def main():
    summaries = {}
    for source_id, root in ROOTS.items():
        records = []
        excluded = []
        errors = []
        for base, dirs, files in os.walk(root, onerror=lambda e: errors.append(str(e))):
            for d in sorted(dirs):
                if d in SKIP:
                    excluded.append({"path": (Path(base)/d).relative_to(root).as_posix(), "reason": "tooling/cache/dependency directory; not traversed or classified"})
            dirs[:] = sorted(d for d in dirs if d not in SKIP)
            for name in sorted(files):
                p = Path(base)/name
                rel = p.relative_to(root).as_posix()
                fullrel = p.relative_to(ANOMALON).as_posix()
                record = {"source_id": source_id, "path": rel, "absolute_path": str(p), "relevant": 0,
                          "review_method": "automated_full_content_screen", "review_status": "screened_no_match", "review_batch": 1 + int(hashlib.sha256(rel.encode()).hexdigest()[:8],16)%20}
                try:
                    data = p.read_bytes()
                    record.update(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())
                    lean_output_tree = source_id == "anomalon_lean4" and any(part in {"b", "build"} for part in p.relative_to(root).parts[:-1])
                    if p.suffix.lower() in BUILD_EXT or lean_output_tree:
                        record.update(review_method="generated_artifact_identification_and_byte_hash", relevance_basis="Generated build/cache artifact rather than maintainable source; underlying source is classified separately.")
                    elif p.name in {"Cargo.lock", "lake-manifest.json"} or p.suffix.lower() == ".toml":
                        record.update(review_method="build_metadata_identification_and_byte_hash", relevance_basis="Build/dependency metadata is not selected solely for naming mathematical packages; exact reusable dependencies are recorded in recommendations for the manually inspected algorithms.")
                    else:
                        try:
                            text = data.decode("utf-8-sig")
                            if "\x00" in text:
                                raise UnicodeError("NUL-containing binary")
                        except UnicodeError:
                            record.update(review_method="binary_identification_and_byte_hash", relevance_basis="Binary/non-UTF8 artifact is not selected as a reconstruction source; not semantically inspected.")
                        else:
                            meaningful = semantic_prefix(text)
                            matches = {k: rx.search(meaningful) for k,rx in RX.items()}
                            categories = [k for k,v in matches.items() if v]
                            if categories or fullrel in MANUAL:
                                record.update(relevant=1, review_status="automated_candidate_requires_semantic_confirmation", relevance_basis="Content-based candidate selection, not theorem or implementation validation.", categories=categories)
                                syms, docs = extract(meaningful)
                                record["summary"] = "Automated content inventory. " + (" ".join(docs) if docs else "Definitions/declarations: " + ", ".join(syms) if syms else "Content includes the recorded mathematical or evidence terms.")
                                record["why_relevant"] = " ".join(WHY[k] for k in categories[:3])
                                record["evidence"] = [{"category": k, "line": meaningful[:matches[k].start()].count("\n")+1, "excerpt": meaningful.splitlines()[meaningful[:matches[k].start()].count("\n")].strip()[:260]} for k in categories[:5]]
                                record["declarations"] = syms
                                if p.suffix == ".lean":
                                    record["declared_imports"] = re.findall(r"(?m)^import\s+(.+)$", text)
                                    record["declared_axioms"] = re.findall(r"(?m)^\s*axiom\s+([^\s:(]+)",text)
                                    record["proof_gap_tokens"] = {token:len(re.findall(r"\b"+token+r"\b",text)) for token in ("sorry","admit")}
                                    record["axiom_dependency_check"] = "not performed; declaration scan cannot determine transitive theorem axiom dependencies"
                            else:
                                record["relevance_basis"] = "Full UTF-8 text screened; no declared target-topic match after excluding generic appended capacity/mutation boilerplate. Provisional no-selection, not a mathematical irrelevance proof."
                            if fullrel in MANUAL:
                                method, summary, why = MANUAL[fullrel]
                                record.update(review_method=method, review_status="semantic_review_of_stated_extent", summary=summary, why_relevant=why, relevance_basis="Explicit source reading and comparison with Omega module responsibilities; no build or runtime validation.")
                            if fullrel in MANUAL_NO:
                                record.update(relevant=0, review_method="selected_sections_and_declaration_inventory", review_status="semantic_review_of_stated_extent", relevance_basis=MANUAL_NO[fullrel])
                                for key in ("summary", "why_relevant", "categories", "evidence", "declarations"):
                                    record.pop(key,None)
                except OSError as exc:
                    record.update(review_method="read_failed", review_status="unreviewed_read_error", relevance_basis="No selection because source could not be read; relevance remains unresolved.", error=str(exc))
                    errors.append({"path": rel,"error":str(exc)})
                records.append(record)
        payload = {"schema_version":"omega.source_relevance_review.v1", "source_id":source_id, "root":str(root), "source_revision":"159abc216f9e25d29409569a7c3c2b47da30019e", "source_revision_evidence":"Root agent performed read-only git rev-parse and tracked-status check; HEAD also recovered directly from .git/HEAD and refs/heads/main.", "tracked_worktree_status":"clean at root-agent observation; untracked files not enumerated by git status", "decision_semantics":{"1":"Worth retaining as a reference/candidate under stated review extent; not necessarily import-ready.","0":"Not selected by this scoped screen; not permission to delete, and automated no-match may miss indirect relevance."}, "coverage":{"file_records":len(records),"relevant_candidates":sum(r["relevant"] for r in records),"semantic_review_records":sum(r["review_status"]=="semantic_review_of_stated_extent" for r in records),"excluded_directories":excluded,"read_errors":errors,"all_inventoried_files_hashed":all("sha256" in r for r in records),"excluded_directories_are_not_reviewed":True},"files":records}
        (HERE/(source_id+".json")).write_text(json.dumps(payload,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
        summaries[source_id]=payload["coverage"]
    (HERE/"coverage.json").write_text(json.dumps(summaries,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({k:{x:v[x] for x in ("file_records","relevant_candidates","semantic_review_records","all_inventoried_files_hashed")} for k,v in summaries.items()}))


if __name__ == "__main__":
    main()
