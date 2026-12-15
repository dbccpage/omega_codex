"""Pure domain services for AND-OR proof routes, least support closure, and obligation outcomes.

AuthorityEffect: None.

Implements the DAG v2 G1 semantic core:
- Joint premises within one route are AND-required; distinct routes to the same target are OR-alternatives.
- Support within a snapshot is the least fixed-point closure of reviewed terminal bases under applicable
  reviewed routes, so unseeded cycles never support themselves.
- Active terms are tracked per supporting route with explicit rule-level transport and discharge,
  preventing cross-route term contamination and leaked temporary hypotheses.
- Retraction recomputes closure cleanly; losing the last known route yields UNSUPPORTED_IN_SNAPSHOT
  rather than claiming falsehood or non-derivability.
- Obligation closure outcomes are criterion-sensitive and distinguish positive proof, decisive negative
  refutation, partial progress, conditional status, historical record, and open obligations.
"""

from __future__ import annotations

import csv
from dataclasses import dataclass
from enum import Enum
import io
import json
from typing import Any, Mapping, Sequence


class CorrespondenceStatus(str, Enum):
    MATCHED = "MATCHED"
    MISMATCH = "MISMATCH"
    STALE = "STALE"
    UNREVIEWED = "UNREVIEWED"


class SupportStatus(str, Enum):
    SUPPORTED_TERMINAL_BASE = "SUPPORTED_TERMINAL_BASE"
    SUPPORTED_BY_ROUTE = "SUPPORTED_BY_ROUTE"
    UNSUPPORTED_IN_SNAPSHOT = "UNSUPPORTED_IN_SNAPSHOT"
    BLOCKED_CORRESPONDENCE = "BLOCKED_CORRESPONDENCE"


class ObligationOutcomeKind(str, Enum):
    POSITIVE_PROOF = "POSITIVE_PROOF"
    DECISIVE_NEGATIVE_REFUTATION = "DECISIVE_NEGATIVE_REFUTATION"
    PARTIAL_PROGRESS = "PARTIAL_PROGRESS"
    CONDITIONAL_ON_TERMS = "CONDITIONAL_ON_TERMS"
    HISTORICAL_RECORD_ONLY = "HISTORICAL_RECORD_ONLY"
    OPEN = "OPEN"


@dataclass(frozen=True)
class TerminalBase:
    """Reviewed terminal basis node (e.g., supplied host terms or reviewed axiom-free base)."""

    node_id: str
    supplied_terms: tuple[str, ...] = ()
    reviewed: bool = True
    correspondence_status: CorrespondenceStatus = CorrespondenceStatus.MATCHED


@dataclass(frozen=True)
class ProofRoute:
    """One deductive route whose `premise_ids` are jointly required (AND)."""

    route_id: str
    target_id: str
    premise_ids: tuple[str, ...]
    rule_id: str = "deductive_step"
    supplied_terms: tuple[str, ...] = ()
    ambient_terms: tuple[str, ...] = ()
    discharged_terms: tuple[str, ...] = ()
    correspondence_status: CorrespondenceStatus = CorrespondenceStatus.MATCHED
    composition_witness_valid: bool = True
    reviewed: bool = True
    source_edition: str = ""


@dataclass(frozen=True)
class SupportingRouteWitness:
    """Resolved active route supporting `target_id` with its exact remaining terms."""

    route_id: str
    target_id: str
    premise_ids: tuple[str, ...]
    rule_id: str
    remaining_terms: tuple[str, ...]
    discharged_terms: tuple[str, ...]


@dataclass(frozen=True)
class NodeSupportResult:
    """Least-closure support verdict for one claim node in one snapshot."""

    node_id: str
    status: SupportStatus
    supporting_routes: tuple[SupportingRouteWitness, ...]
    blocked_route_ids: tuple[str, ...]
    active_terms_by_route: dict[str, tuple[str, ...]]


@dataclass(frozen=True)
class SupportClosureReport:
    """Snapshot-scoped least fixed-point support closure over terminal bases and routes."""

    snapshot_id: str
    nodes: dict[str, NodeSupportResult]
    iterations: int

    def is_supported(self, node_id: str) -> bool:
        entry = self.nodes.get(node_id)
        if entry is None:
            return False
        return entry.status in (
            SupportStatus.SUPPORTED_TERMINAL_BASE,
            SupportStatus.SUPPORTED_BY_ROUTE,
        )

    def remaining_terms(self, node_id: str, route_id: str | None = None) -> tuple[str, ...]:
        entry = self.nodes.get(node_id)
        if entry is None or not entry.active_terms_by_route:
            return ()
        if route_id is not None:
            return entry.active_terms_by_route.get(route_id, ())
        first_key = next(iter(entry.active_terms_by_route))
        return entry.active_terms_by_route[first_key]


def _normalize_terms(items: Sequence[str]) -> tuple[str, ...]:
    seen: list[str] = []
    for raw in items:
        clean = str(raw).strip()
        if clean and clean not in seen:
            seen.append(clean)
    return tuple(seen)


def compute_least_support_closure(
    *,
    snapshot_id: str,
    terminal_bases: Sequence[TerminalBase],
    routes: Sequence[ProofRoute],
    retracted_nodes: frozenset[str] = frozenset(),
    retracted_routes: frozenset[str] = frozenset(),
) -> SupportClosureReport:
    """Compute least fixed-point support closure over reviewed bases and AND-OR routes.

    Properties:
    - Unseeded cycles never enter the supported set.
    - All `premise_ids` in a single `ProofRoute` must be supported (AND).
    - Separate routes to the same `target_id` are alternatives (OR).
    - Active terms are tracked per route and subtract `discharged_terms` without
      contaminating sibling routes.
    - Retraction removes nodes/routes prior to recomputation; a claim whose last
      route fails transitions to UNSUPPORTED_IN_SNAPSHOT (never false/refuted).
    """
    all_node_ids: set[str] = set()
    base_terms: dict[str, tuple[str, ...]] = {}
    blocked_correspondence_nodes: set[str] = set()

    for base in terminal_bases:
        all_node_ids.add(base.node_id)
        if base.node_id in retracted_nodes:
            continue
        if not base.reviewed:
            continue
        if base.correspondence_status != CorrespondenceStatus.MATCHED:
            blocked_correspondence_nodes.add(base.node_id)
            continue
        base_terms[base.node_id] = _normalize_terms(base.supplied_terms)

    active_routes: list[ProofRoute] = []
    blocked_routes_by_target: dict[str, list[str]] = {}
    for route in routes:
        all_node_ids.add(route.target_id)
        for pid in route.premise_ids:
            all_node_ids.add(pid)
        if route.route_id in retracted_routes or route.target_id in retracted_nodes:
            continue
        if not route.reviewed or not route.composition_witness_valid:
            continue
        if route.correspondence_status != CorrespondenceStatus.MATCHED:
            blocked_routes_by_target.setdefault(route.target_id, []).append(route.route_id)
            continue
        active_routes.append(route)

    # Map node_id -> list of (route_id, remaining_terms, witness)
    supported_terms: dict[str, dict[str, tuple[str, ...]]] = {
        nid: {"__terminal_base__": terms} for nid, terms in base_terms.items()
    }
    witnesses_by_node: dict[str, dict[str, SupportingRouteWitness]] = {}

    iterations = 0
    changed = True
    while changed:
        changed = False
        iterations += 1
        for route in active_routes:
            if not route.premise_ids:
                continue
            if any(pid in retracted_nodes or pid not in supported_terms for pid in route.premise_ids):
                continue
            # Pick deterministic minimal-term supporting witness from each joint premise
            combined_terms: list[str] = []
            for pid in route.premise_ids:
                premise_term_sets = supported_terms[pid]
                best_terms = min(premise_term_sets.values(), key=lambda t: (len(t), t))
                for t in best_terms:
                    if t not in combined_terms:
                        combined_terms.append(t)
            for t in route.supplied_terms:
                clean = str(t).strip()
                if clean and clean not in combined_terms:
                    combined_terms.append(clean)
            for t in route.ambient_terms:
                clean = str(t).strip()
                if clean and clean not in combined_terms:
                    combined_terms.append(clean)
            discharged = set(_normalize_terms(route.discharged_terms))
            remaining = tuple(t for t in combined_terms if t not in discharged)

            target_map = supported_terms.setdefault(route.target_id, {})
            prev = target_map.get(route.route_id)
            if prev != remaining:
                target_map[route.route_id] = remaining
                witnesses_by_node.setdefault(route.target_id, {})[route.route_id] = SupportingRouteWitness(
                    route_id=route.route_id,
                    target_id=route.target_id,
                    premise_ids=route.premise_ids,
                    rule_id=route.rule_id,
                    remaining_terms=remaining,
                    discharged_terms=tuple(sorted(discharged)),
                )
                changed = True

    results: dict[str, NodeSupportResult] = {}
    for nid in sorted(all_node_ids):
        blocked_ids = tuple(sorted(set(blocked_routes_by_target.get(nid, ()))))
        if nid in base_terms:
            route_wits = tuple(
                witnesses_by_node[nid][rid] for rid in sorted(witnesses_by_node.get(nid, {}))
            )
            results[nid] = NodeSupportResult(
                node_id=nid,
                status=SupportStatus.SUPPORTED_TERMINAL_BASE,
                supporting_routes=route_wits,
                blocked_route_ids=blocked_ids,
                active_terms_by_route=dict(sorted(supported_terms[nid].items())),
            )
        elif nid in supported_terms:
            route_wits = tuple(
                witnesses_by_node[nid][rid] for rid in sorted(witnesses_by_node.get(nid, {}))
            )
            results[nid] = NodeSupportResult(
                node_id=nid,
                status=SupportStatus.SUPPORTED_BY_ROUTE,
                supporting_routes=route_wits,
                blocked_route_ids=blocked_ids,
                active_terms_by_route=dict(sorted(supported_terms[nid].items())),
            )
        elif nid in blocked_correspondence_nodes or blocked_ids:
            results[nid] = NodeSupportResult(
                node_id=nid,
                status=SupportStatus.BLOCKED_CORRESPONDENCE,
                supporting_routes=(),
                blocked_route_ids=blocked_ids,
                active_terms_by_route={},
            )
        else:
            results[nid] = NodeSupportResult(
                node_id=nid,
                status=SupportStatus.UNSUPPORTED_IN_SNAPSHOT,
                supporting_routes=(),
                blocked_route_ids=blocked_ids,
                active_terms_by_route={},
            )

    return SupportClosureReport(
        snapshot_id=snapshot_id,
        nodes=results,
        iterations=iterations,
    )


def parse_tfqm_routes_tsv(tsv_text: str) -> tuple[list[TerminalBase], list[ProofRoute]]:
    """Parse `atlas/reconstruction_tfqm.tsv` into terminal bases and multi-input AND-OR ProofRoutes."""
    bases: list[TerminalBase] = []
    routes: list[ProofRoute] = []
    reader = csv.DictReader(io.StringIO(tsv_text), delimiter="\t")
    for row in reader:
        rec_type = (row.get("type") or "").strip()
        rec_id = (row.get("id") or "").strip()
        status = (row.get("status") or "").strip()
        edition = (row.get("source_revision") or "").strip()
        if not rec_id:
            continue
        if rec_type == "node":
            if status in ("ADMITTED_PRIMITIVE", "DEFINITION", "PROVED_LEAN", "PROVED_RUST"):
                bases.append(
                    TerminalBase(
                        node_id=rec_id,
                        supplied_terms=(f"tfqm:{rec_id}",),
                        reviewed=True,
                        correspondence_status=CorrespondenceStatus.MATCHED,
                    )
                )
        elif rec_type == "route":
            raw_inputs = (row.get("joint_inputs") or "").strip()
            output_id = (row.get("output") or "").strip()
            if not raw_inputs or not output_id:
                continue
            try:
                parsed = json.loads(raw_inputs)
            except json.JSONDecodeError:
                parsed = [x.strip() for x in raw_inputs.split(",") if x.strip()]
            if not isinstance(parsed, list):
                continue
            premises = tuple(str(x).strip() for x in parsed if str(x).strip())
            if not premises:
                continue
            reviewed = status in ("DERIVED_LEAN", "DERIVED_RUST", "PROVED_LEAN", "VERIFIED")
            routes.append(
                ProofRoute(
                    route_id=rec_id,
                    target_id=output_id,
                    premise_ids=premises,
                    rule_id=f"tfqm_route:{status}",
                    supplied_terms=(),
                    correspondence_status=CorrespondenceStatus.MATCHED if reviewed else CorrespondenceStatus.UNREVIEWED,
                    composition_witness_valid=reviewed,
                    reviewed=reviewed,
                    source_edition=edition,
                )
            )
    return bases, routes


@dataclass(frozen=True)
class ObligationEvidenceRecord:
    """One recorded research outcome against an explicit criterion."""

    evidence_id: str
    criterion_id: str
    outcome_kind: ObligationOutcomeKind
    summary: str
    countermodel: str = ""
    remaining_terms: tuple[str, ...] = ()
    obstructed_inference: str = ""
    source_edition: str = ""


@dataclass(frozen=True)
class CriterionClosureEvaluation:
    """Criterion-sensitive obligation closure judgment (separating refutation from positive proof)."""

    obligation_id: str
    criterion_id: str
    outcome_kind: ObligationOutcomeKind
    criterion_satisfied: bool
    is_positive_proof: bool
    is_decisive_refutation: bool
    remaining_obligation_note: str
    matched_evidence_ids: tuple[str, ...]


def evaluate_obligation_outcome(
    *,
    obligation_id: str,
    criterion_id: str,
    evidence_records: Sequence[ObligationEvidenceRecord],
    default_remaining_note: str = "No matching reviewed evidence satisfies this criterion.",
) -> CriterionClosureEvaluation:
    """Evaluate obligation closure strictly against `criterion_id`.

    A decisive negative counterexample completes a refutation criterion without
    being promoted to a positive proof of an obstructed bridge criterion.
    """
    matching = [ev for ev in evidence_records if ev.criterion_id == criterion_id]
    if not matching:
        return CriterionClosureEvaluation(
            obligation_id=obligation_id,
            criterion_id=criterion_id,
            outcome_kind=ObligationOutcomeKind.OPEN,
            criterion_satisfied=False,
            is_positive_proof=False,
            is_decisive_refutation=False,
            remaining_obligation_note=default_remaining_note,
            matched_evidence_ids=(),
        )

    by_priority = (
        ObligationOutcomeKind.POSITIVE_PROOF,
        ObligationOutcomeKind.DECISIVE_NEGATIVE_REFUTATION,
        ObligationOutcomeKind.CONDITIONAL_ON_TERMS,
        ObligationOutcomeKind.PARTIAL_PROGRESS,
        ObligationOutcomeKind.HISTORICAL_RECORD_ONLY,
        ObligationOutcomeKind.OPEN,
    )
    selected_kind = ObligationOutcomeKind.OPEN
    for kind in by_priority:
        if any(ev.outcome_kind == kind for ev in matching):
            selected_kind = kind
            break

    matched_ids = tuple(ev.evidence_id for ev in matching)
    if selected_kind == ObligationOutcomeKind.POSITIVE_PROOF:
        return CriterionClosureEvaluation(
            obligation_id=obligation_id,
            criterion_id=criterion_id,
            outcome_kind=selected_kind,
            criterion_satisfied=True,
            is_positive_proof=True,
            is_decisive_refutation=False,
            remaining_obligation_note="",
            matched_evidence_ids=matched_ids,
        )
    if selected_kind == ObligationOutcomeKind.DECISIVE_NEGATIVE_REFUTATION:
        obstructed = "; ".join(
            ev.obstructed_inference for ev in matching if ev.obstructed_inference
        ) or "Counterexample obstructs the tested inference; positive bridge remains separate."
        return CriterionClosureEvaluation(
            obligation_id=obligation_id,
            criterion_id=criterion_id,
            outcome_kind=selected_kind,
            criterion_satisfied=True,
            is_positive_proof=False,
            is_decisive_refutation=True,
            remaining_obligation_note=obstructed,
            matched_evidence_ids=matched_ids,
        )
    note = "; ".join(ev.summary for ev in matching if ev.summary) or default_remaining_note
    return CriterionClosureEvaluation(
        obligation_id=obligation_id,
        criterion_id=criterion_id,
        outcome_kind=selected_kind,
        criterion_satisfied=False,
        is_positive_proof=False,
        is_decisive_refutation=False,
        remaining_obligation_note=note,
        matched_evidence_ids=matched_ids,
    )


def summarize_edge_gate_statuses(edges: Mapping[str, Mapping[str, Any]]) -> dict[str, int]:
    """Count exact per-edge gate_status values for a selected edition."""
    counts: dict[str, int] = {}
    for edge in edges.values():
        status = str(edge.get("gate_status", "UNKNOWN")).strip() or "UNKNOWN"
        counts[status] = counts.get(status, 0) + 1
    return dict(sorted(counts.items()))


__all__ = [
    "CorrespondenceStatus",
    "CriterionClosureEvaluation",
    "NodeSupportResult",
    "ObligationEvidenceRecord",
    "ObligationOutcomeKind",
    "ProofRoute",
    "SupportClosureReport",
    "SupportStatus",
    "SupportingRouteWitness",
    "TerminalBase",
    "compute_least_support_closure",
    "evaluate_obligation_outcome",
    "parse_tfqm_routes_tsv",
    "summarize_edge_gate_statuses",
]
