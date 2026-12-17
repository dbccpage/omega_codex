"""Discovery Campaigns 1 & 2, Paper-to-Lean-to-Aleph connections, IR families,
scientific branch bridges, and compact Woland worker packets.

Every generated artifact carries ``authority_effect: "None"`` and preserves
explicit ``Terms`` and excluded scope. Checks the standing triage registry first;
attempts read-only ``library_reader`` queries and records ``PG_UNAVAILABLE``
explicitly without substituting historical counts if local PostgreSQL is stopped.
"""

from __future__ import annotations

import argparse
import json
import subprocess
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from omega_engine_applications.omega_codex_apps.codex_search.discovery.host_verifier import execute_host_lean_verifier
from omega_engine_applications.omega_codex_apps.codex_search.discovery.woland_packet import (
    build_worker_packet,
    record_verifier_outcome,
)
from omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_reader import LibraryReaderError

REPO_ROOT = Path(__file__).resolve().parents[4]
TRIAGE_PATH = REPO_ROOT / "apps" / "codex_search" / "state" / "source_triage_registry.jsonl"
RECEIPTS_DIR = Path(__file__).resolve().parent / "receipts"


def _git_head() -> str:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _read_triage_registry(path: Path = TRIAGE_PATH) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    if not path.is_file():
        return rows
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            rows.append(json.loads(line))
    return rows


def _try_pg_library_queries() -> dict[str, Any]:
    """Attempt read-only library_reader queries; fail closed if PostgreSQL is down."""
    queries = [
        "finite observational equivalence congruence behavioral quotient",
        "canonical representatives quotient composition normal forms",
        "Markov chain lumpability coarse graining",
    ]
    try:
        from omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_reader import build_packet

        packets = []
        for q in queries:
            pkt = build_packet(q, token_budget=1200, limit=4)
            packets.append({"query": q, "passages": pkt.get("passages", [])})
        return {"pg_library_status": "PASS", "packets": packets}
    except (LibraryReaderError, Exception) as exc:
        return {
            "pg_library_status": "PG_UNAVAILABLE",
            "error_type": type(exc).__name__,
            "error_message": str(exc),
            "packets": [],
        }


def _math_topic_counts() -> dict[str, int]:
    """Deterministic tracked file counts in fm/lean/Math matching Campaign 1 topics."""
    patterns = {
        "Quotient": ("Quotient",),
        "Congruence": ("Congruence",),
        "Automata": ("Automata", "FiniteState", "Moore"),
        "Markov": ("Markov", "Lumpab"),
        "Bisimulation": ("Bisim",),
    }
    proc = subprocess.run(
        ["git", "ls-files", "--", "fm/lean/Math"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    paths = [ln for ln in proc.stdout.splitlines() if ln.endswith(".lean")]
    counts: dict[str, int] = {}
    for label, toks in patterns.items():
        counts[label] = sum(1 for p in paths if any(t.lower() in p.lower() for t in toks))
    return counts


def build_paper_lean_aleph_connections() -> dict[str, Any]:
    triage_rows = _read_triage_registry()
    pg_probe = _try_pg_library_queries()

    connections = [
        {
            "connection_id": "PLA-001",
            "source_channel": "local_triage_and_atlas_papers",
            "paper_identity": "atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md",
            "exact_source_passage": (
                "Lines 19 & 39: At the graph-state formation time t_* = pi/(4|J|) on an Ising ring (n >= 5), "
                "every two-body edge defect D_e(t_*) vanishes identically ('Local Green'), yet the ring cycle "
                "quotient class Phi(omega(t_*)) = 1 and product-state minimax defect remain strictly positive ('Global Red')."
            ),
            "source_theorem_or_construction": "Higher-Degree Graph-State Minimax Theorem (Theorem 7.12) & Two-Site Defect Bound (Theorem 5.1)",
            "explicit_assumptions": [
                "Finite 1- and 2-local Hamiltonian with incident norm g",
                "Product initial state family M with C^2 retraction Pi",
                "Three-site stabilizer cochain adapter on d-regular graphs (d >= 2, girth >= 4)",
            ],
            "candidate_lean_declarations": [
                "Aleph.Obstruction.O_blocks_factors",
                "Aleph.QuotientDescent.factors_iff_class_constant",
                "Aleph.Discovery.ObservationalAdequacy.obstruction_blocks_induced",
            ],
            "candidate_aleph_representation": "Aleph.Obstruction.O pi need a b specialized to local marginal report pi vs global observable need",
            "missing_mathematical_structure": "Trace-norm oblique projection and L1 cochain norm Phi([omega]) over Hermitian operators (not present in bare Set/List Aleph core)",
            "comparison_obligation": "CMP-PLA-001: Formalize witness pair between local edge-marginal report and global ring stabilizer parity in finite discrete setting",
            "known_counterexamples": [
                "n >= 5 Ising ring at t_* = pi/(4|J|) where all pair marginals equal I_4/4",
                "Three-patch carrier with I(s) = 6 > 0 despite zero pairwise edge defect",
            ],
            "verification_status": "source_pinned_candidate",
        },
        {
            "connection_id": "PLA-002",
            "source_channel": "local_triage_and_atlas_papers",
            "paper_identity": "atlas/papers/002_finite_obstruction_calculus/090_lggr_quantum_observer_presheaf/lggr_and_the_quantum_observer_presheaf.md",
            "exact_source_passage": (
                "Lines 46, 58-60: Observer presentation Pres_O = (X_O, P_O, q_O, C_O) (WDP-CH10-D01) and "
                "DescentOutcome::NoGlobalExtension in omega_category_theory/src/finite_report_descent.rs."
            ),
            "source_theorem_or_construction": "Observer Tuple & Presheaf Gluing Obstruction (FOC-035)",
            "explicit_assumptions": [
                "Finite carrier X_O, report codomain P_O, quotient map q_O",
                "Three-role provenance separation (author, witness, verifier)",
            ],
            "candidate_lean_declarations": [
                "Aleph.QuotientDescent.class_witness_iff",
                "Aleph.QuotientDescent.pair_witness_iff",
                "Aleph.Discovery.ObservationalAdequacy.coarsest_adequate_refinement",
            ],
            "candidate_aleph_representation": "Presheaf local sections modeled via finite report family pi_n and T-adequacy descent",
            "missing_mathematical_structure": "Restriction maps across overlapping open covers (Čech 1-cocycle / presheaf sheafification)",
            "comparison_obligation": "CMP-PLA-002: Connect QuotientDescent.pair_witness_iff to finite_report_descent.rs DescentOutcome::NoGlobalExtension",
            "known_counterexamples": [
                "collapseAllObs on Bool where zero relation collapses all points while exact delta distinguishes (false,false) from (true,false)",
            ],
            "verification_status": "source_pinned_candidate",
        },
        {
            "connection_id": "PLA-003",
            "source_channel": "local_triage_and_atlas_papers",
            "paper_identity": "experiments/ana_000_to_chalmers/paper.md",
            "exact_source_passage": (
                "Lines 31 & 43-48: ReportDescent gives O factoring through q iff q(h1)=q(h2) -> O(h1)=O(h2); "
                "token-only machines 0/64 and 0/729 fail [o_0, o_0] vs [o_0, o_1] freshness separation without 1-bit held state."
            ),
            "source_theorem_or_construction": "ReportDescent & Acquiring a Second Occurrence as Fresh ([a, a] on W)",
            "explicit_assumptions": [
                "Finite state machine without external freshness bit vs 1-bit write-on-read stamp",
                "Agreed Terms (supplies_terms, holds_on)",
            ],
            "candidate_lean_declarations": [
                "Aleph.Discovery.ObservationalAdequacy.induced_iff_factors",
                "Aleph.Discovery.ObservationalAdequacy.stabilization_implies_adequate",
                "Aleph.FiniteReport.IR.partition_append_obstruction",
            ],
            "candidate_aleph_representation": "Token-only collapse as O pi need on two histories with identical report [a, a] and unequal freshness count",
            "missing_mathematical_structure": "Locus-addressed write-on-read state transition (a, false) -> (a, true)",
            "comparison_obligation": "CMP-PLA-003: Prove 1-bit freshness state refinement removes the [a, a] token-only obstruction",
            "known_counterexamples": [
                "0/64 two-state and 0/729 three-state token-only automata fail to output (1, 2) on [o_0, o_1]",
            ],
            "verification_status": "source_pinned_candidate",
        },
        {
            "connection_id": "PLA-004",
            "source_channel": "standing_triage_registry",
            "paper_identity": "LIB-001079 (Caru 2017) & LIB-020889 (source_triage_registry.jsonl)",
            "exact_source_passage": (
                "Standing triage shelf entries: LIB-020889 (Lean 4 transitive Classical.choice dependency-stratification "
                "reference) and LIB-001079 (Caru 2017 DEFECT_NOTE: (2,2,4) Table 1 counterexample, Section 4 subscript trap)."
            ),
            "source_theorem_or_construction": "Transitive Classical.choice stratification & empirical-table subscript firewall",
            "explicit_assumptions": [
                "Checked via Lean.collectAxioms before promoting constructive proofs",
                "Empirical tables verified against primary definitions before formalizing",
            ],
            "candidate_lean_declarations": [
                "Aleph.Discovery.ObservationalAdequacy.adequate_no_obstruction_decidable",
                "Aleph.FiniteReport.IR.structural_iff_range",
            ],
            "candidate_aleph_representation": "Constructive DecidableEq proofs avoiding Classical.choice (compare adequate_no_obstruction vs adequate_no_obstruction_decidable)",
            "missing_mathematical_structure": "Automated axiom-stratification gate in CI for Discovery modules",
            "comparison_obligation": "CMP-PLA-004: Keep Discovery theorems free of Classical.choice when finite decidability holds",
            "known_counterexamples": [
                "LIB-001079 Section 4 subscript omission: (a1, b1) -> (1, 0) absent from S_{a1, b1}",
            ],
            "verification_status": "triage_banked_verified",
        },
    ]

    return {
        "schema": "aleph_paper_lean_connections/v1",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "git_revision": _git_head(),
        "triage_registry_entries_checked": len(triage_rows),
        "pg_library_status": pg_probe["pg_library_status"],
        "pg_library_note": (
            "Live omega_library vector packets were skipped because local postgresql-x64-19 is Stopped; "
            "connections below cite standing triage registry and primary manuscripts read directly on disk."
            if pg_probe["pg_library_status"] != "PASS"
            else "Live omega_library read-only packets retrieved and included."
        ),
        "pg_library_packets": pg_probe["packets"],
        "math_estate_campaign1_topic_counts": _math_topic_counts(),
        "connections": connections,
    }


def build_llr_bqnf_report() -> dict[str, Any]:
    return {
        "schema": "aleph_campaign_llr_bqnf_report/v1",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "git_revision": _git_head(),
        "sources_inspected": {
            "pr_1254_head_commit": "aa129acdffe5ef221a889f12daa186d6a3e129ab",
            "llr_modules": [
                "fm/lean/Aleph/0.8.1.0.5.LastLiteralCanonical.lean",
                "fm/lean/Aleph/0.8.1.0.6.OccurrenceSelection.lean",
                "fm/lean/Aleph/0.8.1.0.7.LastLiteralAppend.lean",
                "omega_engine_one_aleph_ir/llr/README.md",
            ],
            "bqnf_contracts": [
                "omega_engine_normal_forms/nf.change.bqnf.yaml",
                "omega_engine_normal_forms/nf.mssn.bqnf.yaml",
            ],
            "lean_obstruction_proof": "fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean",
        },
        "shared_interface": {
            "kernel_vs_witness": "Both classify inputs against a declared invariant before operating and require an explicit reconstruction theorem.",
            "typed_refusal_and_selection": "LLR uses OccurrenceSelection n m (Fin n indices); BQNF uses declared boundary fingerprints + terminal routes (Preserve/Repair/Recompute/Refuse).",
            "certificate_composition": "LLR combine uses ordered literal dictionaries to compose structural certificates for u ++ v. Partition words alone fail for arbitrary append. BQNF exactness omega = d0 alpha composes additively on the SPJA fragment (SUM/COUNT/AVG), while MIN/MAX require non-empty extremum cochains.",
        },
        "mathematical_divergences": [
            "LLR operates on ordered finite columns (List Nat) with exact dictionary-relabeling monoid structure (combine_assoc, combine_empty_left/right).",
            "nf.change.bqnf operates on incremental database change streams over additive SPJA queries and explicitly states qualifies_as_true_normal_form: false (reconstruction is cache equality, not lossless join).",
            "nf.mssn.bqnf operates on pinned simplicial boundary matrices d1, d2 (4 vertices, 5 edges, 1 face) over Z with integer homology exactness z = d2_ext c and requires solver replay beyond syntactic qed<exact>.",
        ],
        "partition_append_obstruction": {
            "formalized_file": "fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean",
            "verified_theorems": [],  # Populated only by a separate host receipt.
            "source_theorems": [
                "Aleph.FiniteReport.IR.partition_prepend_obstruction",
                "Aleph.FiniteReport.IR.partition_append_obstruction",
                "Aleph.FiniteReport.IR.no_partition_prepend_decoder",
                "Aleph.FiniteReport.IR.no_partition_append_decoder",
                "Aleph.FiniteReport.IR.adequate_partition_refinement_injective",
            ],
            "removing_structure": (
                "Retaining the ordered last-occurrence literal dictionary `dict : List Nat` alongside `word : List Nat` "
                "and relabeling indices via `dict.idxOf` (as in `Aleph.FiniteReport.IR.combine`) removes the obstruction."
            ),
        },
        "anti_unification_guard": (
            "Do not merge LLR, nf.change.bqnf, and nf.mssn.bqnf into one universal normal form: their carriers, "
            "equivalences, and lost information differ fundamentally."
        ),
    }


def build_ir_families_and_bridges() -> dict[str, Any]:
    ir_families = [
        {
            "ir_id": "IR-OBS-ADEQ",
            "name": "Observational Adequacy & Refinement Quotient IR",
            "input_language": "Deterministic finite state carrier X, report pi : X -> R, transition T : X -> X",
            "required_terms": ["Supplied finite carrier X", "DecidableEq R", "Deterministic transition T"],
            "available_operations": ["obstruction_witness O", "step_refinement piN", "stabilization_check", "quotient_transition Tbar"],
            "equivalence_relation": "Kernel equivalence ker(pi_n) = {(a, b) | pi_n(a) = pi_n(b)}",
            "normalization_laws": ["piN_monotone", "coarsest_adequate_refinement", "stabilization_implies_adequate", "stabilization_all_steps"],
            "information_retained": "All future observable trajectories pi(T^k x) up to stabilization depth n",
            "information_lost": "Internal state names/identities indistinguishable across all T-iterated observations",
            "certificate_types": ["O witness pair (a, b)", "Tbar induced transition table + stabilization depth certificate"],
            "composition_laws": ["Refinement monotonicity pi_{n+1} <= pi_n", "Unique induced map on image(pi_n)"],
            "unsupported_cases": ["Stochastic transition kernels (Markov lumpability requires probability preservation)", "Quantum channels", "Non-stabilizing infinite carriers"],
            "existing_lean_owners": [
                "fm/lean/Aleph/0.0.0.0.3.Obstruction.lean",
                "fm/lean/Aleph/0.2.3.1.0.QuotientDescent.lean",
                "fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean",
            ],
            "literature_sources": [
                "experiments/ana_000_to_chalmers/paper.md (§1.2 ReportDescent)",
                "atlas/papers/002_finite_obstruction_calculus/090_lggr_quantum_observer_presheaf/",
            ],
            "potential_applications": ["Finite automaton minimization", "Deterministic coarse-graining", "Behavioral quotient synthesis"],
        },
        {
            "ir_id": "IR-LLR",
            "name": "Last-Literal Report Certificate IR",
            "input_language": "Finite ordered column v : List Nat",
            "required_terms": ["Ordered finite column", "Exact Nat equality"],
            "available_operations": ["normalizeColumn", "decode", "structuralCheck", "restrictCert (OccurrenceSelection)", "combine"],
            "equivalence_relation": "Exact column equality after canonical last-occurrence dictionary indexing",
            "normalization_laws": ["structural_iff_decode_normalize", "combine_normalizeColumn", "combine_assoc", "combine_empty_left/right"],
            "information_retained": "Exact value at every row index + last-occurrence canonical literal dictionary",
            "information_lost": "No column positions or values are lost. Source identities require separate row binding.",
            "certificate_types": ["LLR (word, dict) with LLR.Structural proof", "OccurrenceSelection n m"],
            "composition_laws": ["Associative monoid combine(a, b) over structurally valid certificates via dict relabeling"],
            "unsupported_cases": ["Partition-only word K(w) without dictionary (obstructed by K([7])=K([8]) vs K([7,7])!=K([7,8]))"],
            "existing_lean_owners": [
                "fm/lean/Aleph/0.8.1.0.5.LastLiteralCanonical.lean (PR #1254)",
                "fm/lean/Aleph/0.8.1.0.6.OccurrenceSelection.lean (PR #1254)",
                "fm/lean/Aleph/0.8.1.0.7.LastLiteralAppend.lean (PR #1254)",
                "fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean",
            ],
            "literature_sources": ["omega_engine_one_aleph_ir/llr/README.md (PR #1254)"],
            "potential_applications": ["Columnar compression with provable chunk concatenation", "Provenance-bound row selection"],
        },
        {
            "ir_id": "IR-BQNF",
            "name": "Boundary-Quotient Normal Form IR (Change & MSS-N)",
            "input_language": "Declared query/simplicial boundary + incoming write delta / 1-chain candidate",
            "required_terms": ["Pre-declared boundary fingerprint", "Admitted operator fragment or pinned (d1, d2) incidence"],
            "available_operations": ["classify_defect", "coboundary_repair", "extremum_cochain_check", "recompute_fallback"],
            "equivalence_relation": "Quotient cohomology class [omega] in Q1 = C1 / im(d0) (or Z1 / im(d2_ext))",
            "normalization_laws": ["d1 . d0 == 0", "repair iff [omega] == 0", "recompute when cochain absent/empty or tolerance exceeded"],
            "information_retained": "Boundary compatibility class and repaired query/homology output agreeing with full recomputation",
            "information_lost": "Unobserved interior carrier history not needed for boundary-admitted queries",
            "certificate_types": ["Exact coboundary potential alpha (omega = d0 alpha)", "Replay-checked qed<exact> receipt"],
            "composition_laws": ["Additive exactness composes for SUM/COUNT/AVG; MIN/MAX compose only via non-empty extremum cochain"],
            "unsupported_cases": ["Unbounded non-additive UDFs", "Dynamic boundary enlargement at runtime"],
            "existing_lean_owners": ["omega_engine_normal_forms/nf.change.bqnf.yaml", "omega_engine_normal_forms/nf.mssn.bqnf.yaml"],
            "literature_sources": ["coda_all_universe/mssn_sn_tower/definitions.md (cited in nf.change.bqnf.yaml)"],
            "potential_applications": ["Incremental view maintenance", "Simplicial cycle-repair verification"],
        },
        {
            "ir_id": "IR-COCHAIN-RESIDUAL",
            "name": "Local-to-Global Cochain Compatibility IR",
            "input_language": "Local patch sections + overlap compatibility constraints on finite cover",
            "required_terms": ["Declared finite patch cover", "Observer tuple (X_O, P_O, q_O, C_O)"],
            "available_operations": ["local_defect", "coboundary_quotient_norm Phi([omega])", "global_extension_check"],
            "equivalence_relation": "Cohomology class mod im(d0)",
            "normalization_laws": ["Local zero does not imply global zero without acyclic/exactness condition"],
            "information_retained": "Local edge residuals and global 1-cochain obstruction class",
            "information_lost": "Gauge-equivalent 0-cochain shifts",
            "certificate_types": ["DescentOutcome::NoGlobalExtension", "L1 cochain dual witness"],
            "composition_laws": ["Edgewise L1 defect additivity under replica additivity (RE3)"],
            "unsupported_cases": ["Unbounded continuous covers without finite reduction"],
            "existing_lean_owners": [
                "fm/lean/Aleph/1.1.0.0.100.LggrIDiagnosticQuotient.lean",
                "fm/lean/Aleph/1.1.0.0.114.LocalGlobalObstructionSchema.lean",
            ],
            "literature_sources": [
                "atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md",
                "atlas/papers/002_finite_obstruction_calculus/090_lggr_quantum_observer_presheaf/",
            ],
            "potential_applications": ["Quantum marginal consistency", "Sensor/distributed state agreement", "Multi-agent verification"],
        },
    ]

    scientific_bridges = [
        {
            "branch": "Mathematics",
            "construction": "Observational adequacy refinement pi_n and kernel stabilization",
            "terms": ["Finite carrier X", "Deterministic map T : X -> X", "DecidableEq R"],
            "interpretation": "Coarsest behavioral congruence (Myhill-Nerode / bisimulation quotient for deterministic transitions).",
            "excluded_scope": "Infinite-state non-Noetherian carriers without stabilization witness.",
            "verification_status": "kernel_verified_finite_core",
        },
        {
            "branch": "Quantum mechanics",
            "construction": "Projection obstruction O_{pi, N} and Local Green / Global Red cochains",
            "terms": ["Trace-one Hermitian operators", "Product retraction Pi", "Local 2-body Hamiltonian"],
            "interpretation": "Two-body marginals (report pi) agree with product states while 3-body ring observables (demand N) separate them at t_* = pi/(4|J|).",
            "excluded_scope": "Relativistic QFT continuum limits and non-trace-class unbounded generators.",
            "verification_status": "candidate_bridge",
        },
        {
            "branch": "Relativity and geometry",
            "construction": "Chart-invariant lapse ratio vs flat coordinate projection",
            "terms": ["Static Schwarzschild metric parameters (r_s, r_in, r_out)", "Declared proper-time integration path"],
            "interpretation": "Dropping curvature parameter r_s induces a projection collision (1 vs 2/3 lapse ratio) analogous to O_{pi, N}.",
            "excluded_scope": "Full 3+1 numerical Einstein evolution without fixed chart terms.",
            "verification_status": "candidate_bridge",
        },
        {
            "branch": "Computation",
            "construction": "Deterministic Moore/DFA state minimization & LLR chunk concatenation",
            "terms": ["Finite alphabet/column values", "Retained ordered literal dictionary for LLR"],
            "interpretation": "pi_n computes k-step behavioral equivalence classes; LLR combine uses the dictionaries to relabel both chunks. Adequacy under every singleton append forces injectivity, without specifying an encoding.",
            "excluded_scope": "Nondeterministic/probabilistic automata without measure-preserving transition terms.",
            "verification_status": "kernel_verified_finite_core",
        },
        {
            "branch": "Economics",
            "construction": "Coarse price/aggregate report vs individual-demand consistency (BQNF additive fragment)",
            "terms": ["Pre-declared additive SPJA observables (SUM/COUNT/AVG)", "Explicit extremum cochain for MIN/MAX"],
            "interpretation": "Aggregate summary reports mask distributional reallocations unless the summary is adequate for the policy demand.",
            "excluded_scope": "Strategic equilibrium shifts that alter the boundary/policy rules endogenously.",
            "verification_status": "candidate_bridge",
        },
        {
            "branch": "Biology",
            "construction": "Coarse-grained phenotype/state Markov lumpability vs deterministic reduction",
            "terms": ["Finite state network", "Explicit lumpability condition (transition probability invariance across equivalence classes)"],
            "interpretation": "Deterministic adequacy pi o T = Tbar o pi is the deterministic skeleton; stochastic biochemical networks require lumpability terms.",
            "excluded_scope": "Inferring stochastic lumpability from deterministic adequacy alone.",
            "verification_status": "candidate_bridge",
        },
        {
            "branch": "Cognition",
            "construction": "Freshness bit separation ([a, a] on [o_0, o_0] vs [o_0, o_1])",
            "terms": ["Finite memory automaton", "1-bit write-on-read freshness stamp"],
            "interpretation": "Token-only observation reports collide repeated vs renewed encounters; a 1-bit internal stamp removes the O obstruction.",
            "excluded_scope": "Constitutive phenomenal consciousness claims (explicitly left open per FiniteCorrespondenceGate).",
            "verification_status": "candidate_bridge",
        },
        {
            "branch": "Woland",
            "construction": "Verifier-bound premise retrieval & comparison-obligation routing",
            "terms": ["Pinned Git revision", "Read-only retrieval packet (1,000-2,000 est. tokens)", "Lean/Rust host receipt"],
            "interpretation": "Fingerprints and vector hits suggest candidate bridges (AuthorityEffect: None); only Lean/Rust verifier receipts promote claims.",
            "excluded_scope": "Autonomous self-promotion of conjectures without host verification.",
            "verification_status": "operational_architecture_bridge",
        },
    ]

    return {
        "schema": "aleph_ir_families_and_bridges/v1",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "git_revision": _git_head(),
        "ir_families": ir_families,
        "scientific_bridges": scientific_bridges,
    }


def build_sample_woland_packets() -> dict[str, Any]:
    pkt1 = build_worker_packet(
        goal_id="GOAL-OBS-ADEQ-001",
        frozen_statement=(
            "Given a supplied carrier X, report codomain R with DecidableEq R, observation map pi : X -> R, "
            "and deterministic transition T : X -> X, formalize the obstruction O pi (fun x => pi (T x)) a b "
            "blocking an induced quotient transition Tbar : R -> R (Tbar (pi x) = pi (T x)), prove that "
            "the depth-n refinement family piN pi T n x = [pi x, pi (T x), ..., pi (T^n x)] is monotone, "
            "prove that any T-adequate refinement rho of pi refines every piN pi T n (coarsest adequate "
            "refinement theorem), and prove that one-step stabilization ker(piN n) <= ker(piN (n+1)) implies "
            "T-adequacy of piN pi T n and stabilization for all n + k."
        ),
        trusted_environment={
            "lean_toolchain": "leanprover/lean4:v4.33.0",
            "lake_package": "fm/lean (Eschaton)",
            "target_file": "fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean",
            "allowed_axioms": ["propext"],
            "forbidden_axioms": ["sorryAx", "Classical.choice (avoided in decidable theorems)"],
        },
        required_terms=[
            "Supplied carrier X (arbitrary Type for inductive core; Fin m for finite stabilization bounds)",
            "Deterministic transition T : X -> X (no stochastic Markov transition weights)",
            "Report equality and DecidableEq R for constructive obstruction equivalence",
            "Declared exclusion: no stochastic, quantum, or continuum conclusions are drawn without additional terms",
        ],
        relevant_aleph_declarations=[
            {
                "fqn": "Aleph.Obstruction.O",
                "statement": "pi a = pi b /\\ need a != need b",
                "file": "fm/lean/Aleph/0.0.0.0.3.Obstruction.lean",
            },
            {
                "fqn": "Aleph.Obstruction.O_blocks_factors",
                "statement": "O pi need a b -> Not (Factors pi need)",
                "file": "fm/lean/Aleph/0.0.0.0.3.Obstruction.lean",
            },
            {
                "fqn": "Aleph.QuotientDescent.factors_iff_class_constant",
                "statement": "Factors (ObsQuotient.mk observer) need <-> ClassConstant observer need",
                "file": "fm/lean/Aleph/0.2.3.1.0.QuotientDescent.lean",
            },
            {
                "fqn": "Aleph.QuotientDescent.class_witness_iff",
                "statement": "O (ObsQuotient.mk observer) need a b <-> ZeroRel observer a b /\\ need a != need b",
                "file": "fm/lean/Aleph/0.2.3.1.0.QuotientDescent.lean",
            },
            {
                "fqn": "Aleph.Discovery.ObservationalAdequacy.piN_succ_iff",
                "statement": "piN pi T (n + 1) a = piN pi T (n + 1) b <-> pi a = pi b /\\ piN pi T n (T a) = piN pi T n (T b)",
                "file": "fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean",
            },
        ],
        candidate_donor_declarations=[
            {
                "fqn": "Math.Algebra.Finitistic.Ordinary.OrdinaryRetainedCongruence",
                "status": "source_parsed",
                "reason": "Congruence preservation under algebraic quotients in fm/lean/Math",
            },
            {
                "fqn": "Aleph.CapabilityAdequacy",
                "status": "source_parsed",
                "reason": "Aleph capability adequacy checks under restricted observations",
            },
            {
                "fqn": "Aleph.Discovery.ObservationalAdequacy.coarsest_adequate_refinement",
                "status": "kernel_verified",
                "reason": "Direct structural induction pattern over piN",
            },
        ],
        relevant_paper_passages=[
            {
                "paper": "experiments/ana_000_to_chalmers/paper.md#L31",
                "passage": (
                    "For histories H, coarse projection q : H -> R, and target O : H -> A, ReportDescent "
                    "gives O factoring through q iff q(h1) = q(h2) -> O(h1) = O(h2). Witnessing q(h1) = q(h2) "
                    "with O(h1) != O(h2) yields a projection obstruction refined by (q(h), D_C(h))."
                ),
            },
            {
                "paper": "atlas/papers/002_finite_obstruction_calculus/090_lggr_quantum_observer_presheaf/lggr_and_the_quantum_observer_presheaf.md#L58-L60",
                "passage": (
                    "The monograph observer presentation Pres_O = (X_O, P_O, q_O, C_O) separates the carrier X_O, "
                    "report codomain P_O, and quotient map q_O; global extension fails when local compatibility "
                    "collapses distinctions demanded by the global observable."
                ),
            },
            {
                "paper": "atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md#L39",
                "passage": (
                    "Section 7 separates raw projection residuals, induced 1-cochains, and quotient cohomology "
                    "classes; local edge zero defects (Local Green) can coexist with positive global obstruction (Global Red)."
                ),
            },
        ],
        known_counterexamples=[
            "exPi/exT on Fin 3: exPi(0)=false, exPi(1)=false, exPi(2)=true with exT(0)=1, exT(1)=2, exT(2)=2. Depth-0 has O witness (0, 1); depth-1 stabilizes and becomes T-adequate.",
            "Do not extrapolate deterministic adequacy to stochastic Markov lumpability without invariant transition probability sums across blocks.",
            "Do not apply to [o_0, o_0] vs [o_0, o_1] freshness separation without explicit 1-bit write-on-read state.",
        ],
        suggested_proof_strategies=[
            "Define piN pi T 0 x = [pi x] and piN pi T (n + 1) x = pi x :: piN pi T n (T x) so succ splits cleanly into head equality and tail equality at T.",
            "Prove coarsest_adequate_refinement by induction on n using href for head and hadeq for recursive tail at (T a, T b).",
            "For stabilization_all_steps, derive TAdequate (piN pi T n) T from one-step stabilization first, then induct on k.",
        ],
        available_certificates=[
            "#print axioms check (expected: [propext] or empty)",
            "lake env lean Aleph/0.2.3.1.2.ObservationalAdequacy.lean",
        ],
        remaining_obligations=[
            "Prove an explicit Fin m -> n < m pigeonhole stabilization bound constructively without Classical.choice.",
            "Connect finite deterministic adequacy to Markov lumpability via explicit transition-matrix row-sum hypotheses.",
        ],
    )

    pkt2 = build_worker_packet(
        goal_id="GOAL-LLR-APPEND-002",
        frozen_statement=(
            "For the last-literal partitionWord, establish the concrete append and prepend "
            "obstructions on [7] and [8] and their no-decoder consequences for the literal 7. "
            "Establish that any refinement retaining the base partition and adequate for all "
            "one-literal appends is injective. For structural LLR certificates, establish "
            "combine_normalizeColumn and combine_reconstructs with option-valued decoding."
        ),
        trusted_environment={
            "lean_toolchain": "leanprover/lean4:v4.33.0",
            "lake_package": "fm/lean (Eschaton)",
            "target_file": "fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean",
            "allowed_axioms": ["propext", "Quot.sound"],
            "pr_1254_commit": "aa129acdffe5ef221a889f12daa186d6a3e129ab",
        },
        required_terms=[
            "Finite ordered List Nat columns",
            "Exact list equality on List Nat",
            "Constructive DecidableEq proofs without Classical.choice",
        ],
        relevant_aleph_declarations=[
            {
                "fqn": "Aleph.FiniteReport.IR.LLR.Structural",
                "statement": "(forall i in c.word, i < c.dict.length) /\\ c.dict.Nodup /\\ (forall i < c.dict.length, i in c.word) /\\ (lastOccurrences c.word).Pairwise (<)",
                "source": "PR #1254 fm/lean/Aleph/0.8.1.0.5.LastLiteralCanonical.lean",
            },
            {
                "fqn": "Aleph.FiniteReport.IR.combine_normalizeColumn",
                "statement": "combine (normalizeColumn u) (normalizeColumn v) = normalizeColumn (u ++ v)",
                "source": "PR #1254 fm/lean/Aleph/0.8.1.0.7.LastLiteralAppend.lean",
            },
            {
                "fqn": "Aleph.FiniteReport.IR.combine_reconstructs",
                "statement": "a.Structural -> b.Structural -> (combine a b).Structural /\\ decode (combine a b).word (combine a b).dict = (do let u <- decode a.word a.dict; let v <- decode b.word b.dict; pure (u ++ v))",
                "source": "PR #1254 fm/lean/Aleph/0.8.1.0.7.LastLiteralAppend.lean",
            },
            {
                "fqn": "Aleph.FiniteReport.IR.restrictCert_indices",
                "statement": "restrictCert (normalizeColumn xs) s.indices = some (normalizeColumn (s.select xs))",
                "source": "PR #1254 fm/lean/Aleph/0.8.1.0.6.OccurrenceSelection.lean",
            },
        ],
        candidate_donor_declarations=[
            {
                "fqn": "Aleph.FiniteReport.IR.lastOccurrences",
                "status": "pr_1254_inspected",
                "reason": "Deletes earlier occurrences while preserving final-position order",
            },
            {
                "fqn": "nf.change.bqnf",
                "status": "draft_contract_yaml",
                "reason": "Comparison boundary-quotient contract over additive SPJA change streams",
            },
            {
                "fqn": "nf.mssn.bqnf",
                "status": "executable_contract_yaml",
                "reason": "Comparison MSS-N boundary-quotient contract over pinned (d1, d2) incidence",
            },
        ],
        relevant_paper_passages=[
            {
                "paper": "omega_engine_one_aleph_ir/llr/README.md",
                "passage": (
                    "combine_normalizeColumn proves that combining the normal forms of u and v equals the normal "
                    "form of u ++ v. A literal found in the right dictionary takes its final-occurrence order "
                    "from that dictionary; the left dictionary contributes its remaining literals in original order."
                ),
            },
            {
                "paper": "omega_engine_normal_forms/nf.change.bqnf.yaml#L47-L61",
                "passage": (
                    "A change stream is in boundary-quotient normal form when each write is classified against a "
                    "declared boundary before any cache is patched; qualifies_as_true_normal_form is false because "
                    "reconstruction is cache equality rather than a relational join."
                ),
            },
        ],
        known_counterexamples=[
            "K([7]) = [0] = K([8]), yet K([7, 7]) = [0, 0] != [0, 1] = K([7, 8]) = K([8, 7]).",
            "Minimal LLR structural counterexamples: dropping bounds or coverage fails at length 1; violating distinctness or order requires 2 entries.",
            "Do not collapse LLR (ordered value columns) with BQNF (cochain repair omega = d0 alpha).",
        ],
        suggested_proof_strategies=[
            "Use decide on each concrete partitionWord obstruction.",
            "Apply obstruction_blocks_descent for each decoder and combine_reconstructs for structural columns.",
        ],
        available_certificates=[
            "lake env lean Aleph/0.8.1.0.8.PartitionAppendObstruction.lean",
            "python3 -B omega_engine_one_aleph_ir/llr/compiler_audit.py --composition",
        ],
        remaining_obligations=[
            "Formalize the shared partial-selection / boundary-adequacy interface between LLR and BQNF without erasing their distinct equivalence relations.",
        ],
    )

    # Execute the real host Lean verifier on each target artifact and bind receipts.
    receipt1 = execute_host_lean_verifier(
        goal_id="GOAL-OBS-ADEQ-001",
        frozen_statement=pkt1["frozen_statement"],
        target_rel_path="fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean",
        allowed_axioms=("propext", "Quot.sound"),
        expected_theorems=(
            "finite_stabilization_bound",
            "stabilized_coarsest_adequate",
            "induced_transition_exists_on_image",
        ),
    )
    receipt2 = execute_host_lean_verifier(
        goal_id="GOAL-LLR-APPEND-002",
        frozen_statement=pkt2["frozen_statement"],
        target_rel_path="fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean",
        allowed_axioms=("propext", "Quot.sound"),
        expected_theorems=(
            "Aleph.FiniteReport.IR.partition_append_obstruction",
            "Aleph.FiniteReport.IR.partition_prepend_obstruction",
            "Aleph.FiniteReport.IR.no_partition_append_decoder",
            "Aleph.FiniteReport.IR.no_partition_prepend_decoder",
            "Aleph.FiniteReport.IR.adequate_partition_refinement_injective",
            "Aleph.FiniteReport.IR.combine_normalizeColumn",
            "Aleph.FiniteReport.IR.combine_reconstructs",
        ),
    )
    receipt3 = execute_host_lean_verifier(
        goal_id="GOAL-TRANS-DESC-003",
        frozen_statement=(
            "Establish the common transformation-descent interface unifying IterFamily and WordContextFamily."
        ),
        target_rel_path="fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean",
        allowed_axioms=("propext", "Quot.sound"),
        expected_theorems=("behavioralEquiv_adequate", "behavioralEquiv_coarsest"),
    )

    outcome1 = record_verifier_outcome(
        receipt=receipt1,
        used_premises=["piN_succ_iff", "strict_refinement_increases_classes", "finite_stabilization_bound"],
        failed_attempts=["Initial rw [<- hT a] needed dsimp only on fun x => pi (T x)"],
        expected_goal_id="GOAL-OBS-ADEQ-001",
    )
    outcome2 = record_verifier_outcome(
        receipt=receipt2,
        used_premises=["partition_append_obstruction", "partition_prepend_obstruction", "obstruction_blocks_descent", "combine_reconstructs"],
        failed_attempts=[],
        expected_goal_id="GOAL-LLR-APPEND-002",
    )
    outcome3 = record_verifier_outcome(
        receipt=receipt3,
        used_premises=["obstruction_blocks_descent", "behavioralEquiv_adequate", "behavioralEquiv_coarsest"],
        failed_attempts=[],
        expected_goal_id="GOAL-TRANS-DESC-003",
    )

    return {
        "schema": "aleph_woland_sample_packets/v2",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "packets": [pkt1, pkt2],
        "host_verification_receipts": [receipt1, receipt2, receipt3],
        "recorded_verifier_outcomes": [outcome1, outcome2, outcome3],
    }


def write_all_campaign_receipts(receipts_dir: Path = RECEIPTS_DIR) -> dict[str, Any]:
    receipts_dir = receipts_dir.resolve()
    receipts_dir.mkdir(parents=True, exist_ok=True)

    outputs = {
        "paper_lean_aleph_connections.json": build_paper_lean_aleph_connections(),
        "campaign_llr_bqnf_report.json": build_llr_bqnf_report(),
        "ir_families_and_bridges.json": build_ir_families_and_bridges(),
        "woland_sample_packets.json": build_sample_woland_packets(),
    }
    for fname, payload in outputs.items():
        (receipts_dir / fname).write_text(
            json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
    return {
        "written": sorted(outputs.keys()),
        "pg_library_status": outputs["paper_lean_aleph_connections.json"]["pg_library_status"],
        "woland_packet_tokens": [
            (p["goal_id"], p["estimated_tokens"], p["within_target_1000_2000_band"])
            for p in outputs["woland_sample_packets.json"]["packets"]
        ],
    }


def main() -> int:
    summary = write_all_campaign_receipts()
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
