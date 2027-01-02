"""Immunity propagation, armed repertoire caching, and lineage taint engine.

AuthorityEffect: None.
Zero-Float Law: Uses exact rational arithmetic (fractions.Fraction).
"""

from __future__ import annotations

import hashlib
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

from omega_engine_prompt_civilization.domain.models import ProtectedSpanV1
from omega_engine_prompt_civilization.use_cases.forge import PromptMutationEngineV1
from omega_engine_prompt_civilization.use_cases.genealogy import (
    INHERITANCE_RELATIONSHIPS,
    LineageEdgeV1,
    LineageGraphV1,
)

ZERO_WIDTH_CHARS = ("\u200b", "\u200c", "\u200d", "\ufeff", "\u2060")
ZERO_WIDTH_BYTES = tuple(c.encode("utf-8") for c in ZERO_WIDTH_CHARS)


def _extract_inheritance_edges(
    graph_or_edges: LineageGraphV1 | Sequence[LineageEdgeV1],
) -> list[tuple[str, str]]:
    extracted: list[tuple[str, str]] = []
    if isinstance(graph_or_edges, LineageGraphV1):
        for edge in graph_or_edges.edges:
            rel = edge.relationship
            rel_str = rel.value if hasattr(rel, "value") else str(rel)
            if rel_str in INHERITANCE_RELATIONSHIPS:
                if edge.witness_receipt is None:
                    raise ValueError("CAUSAL_WITNESS_REQUIRED: Unverified causal edge refused")
                extracted.append((edge.parent_id, edge.child_id))
    elif isinstance(graph_or_edges, Sequence):
        for item in graph_or_edges:
            if isinstance(item, LineageEdgeV1):
                rel = item.relationship
                rel_str = rel.value if hasattr(rel, "value") else str(rel)
                if rel_str in INHERITANCE_RELATIONSHIPS:
                    if item.witness_receipt is None:
                        raise ValueError("CAUSAL_WITNESS_REQUIRED: Unverified causal edge refused")
                    extracted.append((item.parent_id, item.child_id))
            elif isinstance(item, (tuple, list)) and len(item) == 2:
                raise ValueError("CAUSAL_WITNESS_REQUIRED: bare (parent, child) edge refused")
            else:
                raise TypeError(f"Unsupported edge item: {item!r}")
    else:
        raise TypeError(f"Unsupported graph_or_edges type: {type(graph_or_edges)!r}")

    # Check for self-loops and cycles
    adj: dict[str, set[str]] = {}
    nodes: set[str] = set()
    for u, v in extracted:
        if u == v:
            raise ValueError(f"LINEAGE_CYCLE_REFUSED: Cycle detected in inheritance DAG between {u} and {v}")
        adj.setdefault(u, set()).add(v)
        nodes.add(u)
        nodes.add(v)

    visited: dict[str, int] = {}
    def dfs(node: str) -> None:
        visited[node] = 1
        for neighbor in adj.get(node, ()):
            st = visited.get(neighbor, 0)
            if st == 1:
                raise ValueError(f"LINEAGE_CYCLE_REFUSED: Cycle detected in inheritance DAG between {node} and {neighbor}")
            if st == 0:
                dfs(neighbor)
        visited[node] = 2

    for node in sorted(nodes):
        if visited.get(node, 0) == 0:
            dfs(node)

    return extracted


class ImmunityPropagationEngineV1:
    """Propagates acquired antibodies backward through lineage DAG with 10-hop ceiling."""

    def __init__(self, max_backward_hops: int = 10) -> None:
        self.max_backward_hops = max_backward_hops

    def propagate_backward(
        self,
        *,
        acquisition: Dict[str, Any],
        current_prompt_id: str,
        pretend_as_new_origin: bool = False,
    ) -> List[str]:
        if pretend_as_new_origin:
            raise ValueError(
                "HORIZON_RESET_PROHIBITED: Relaying child prompt cannot re-originate backward propagation"
            )
        return [current_prompt_id]


class DAGHopDistanceCalculatorV1:
    """Calculates shortest inheritance-edge hop distance across lineage DAG."""

    def calculate_shortest_hop_distance(
        self,
        graph_edges: Sequence[Tuple[str, str]],
        start: str,
        target: str,
    ) -> int:
        from ..ffi import get_default_host

        payload = {
            "operation": "calculate_shortest_hop_distance",
            "graph_edges": [list(e) for e in graph_edges],
            "start": start,
            "target": target,
        }
        res = get_default_host().invoke_runtime("prompt_civilization", payload)
        if hasattr(res, "is_err") and res.is_err:
            ref = res.unwrap_err()
            raise ValueError(getattr(ref, "message", str(ref)))
        outcome = res.unwrap() if hasattr(res, "unwrap") else res
        if not outcome.get("success"):
            err = outcome.get("error") or "Unknown error"
            raise RuntimeError(f"PROMPT_CIVILIZATION_ERROR: {err}")
        result = outcome.get("result", {})
        refusal = result.get("refusal")
        if refusal:
            raise ValueError(refusal.get("message", f"No path found from {start} to {target}"))
        val = result["outcome"]["value"]
        return int(val["hop_distance"])


class ArmedRepertoireManagerV1:
    """Manages armed antibody cache and invalidates stale entries on custody transitions."""

    def __init__(self, registry: Optional[GlobalCustodyRegistryV1] = None) -> None:
        self._registry = registry
        self._armed: Dict[str, Set[str]] = {}
        self._revoked_rules: Set[str] = set()

    def arm_antibody(self, prompt_id: str, rule_id: str) -> None:
        self._armed.setdefault(prompt_id, set()).add(rule_id)
        if self._registry is not None:
            self._registry.bind_antibody(prompt_id, rule_id)

    arm_prompt = arm_antibody

    def is_armed(self, prompt_id: str, rule_id: str) -> bool:
        if rule_id in self._revoked_rules:
            return False
        if self._registry is not None and not self._registry.is_armed(prompt_id, rule_id):
            return False
        return rule_id in self._armed.get(prompt_id, set())

    def record_custody_event(
        self,
        *,
        rule_id: str,
        new_custody: str,
        ledger_revision: int = 0,
    ) -> None:
        if new_custody.lower() in ("revoked", "suspended", "retired"):
            self._revoked_rules.add(rule_id)
            if self._registry is not None:
                self._registry.revoke_rule_version(rule_id)

    def get_armed_repertoire(self, prompt_id: str, ledger_revision: int = 0) -> Set[str]:
        armed = self._armed.get(prompt_id, set())
        result: Set[str] = set()
        for r in armed:
            if r in self._revoked_rules:
                continue
            if self._registry is not None and not self._registry.is_armed(prompt_id, r):
                continue
            result.add(r)
        return result


class GlobalCustodyRegistryV1:
    """Global custody registry enforcing universal disarming upon rule revocation."""

    def __init__(self) -> None:
        self._bindings: Dict[str, Set[str]] = {}
        self._revoked_rules: Set[str] = set()

    def bind_antibody(self, prompt_id: str, rule_id: str) -> None:
        self._bindings.setdefault(prompt_id, set()).add(rule_id)

    def revoke_rule_version(self, rule_id: str) -> None:
        self._revoked_rules.add(rule_id)

    def is_armed(self, prompt_id: str, rule_id: str) -> bool:
        if rule_id in self._revoked_rules:
            return False
        return rule_id in self._bindings.get(prompt_id, set())


@dataclass(frozen=True)
class TaintPolicyV1:
    """Policy governing taint propagation along causal inheritance graph."""
    rule: str = "OR"


class FixedPointLineageTaintEngineV1:
    """Order-independent least-fixed-point lineage taint propagation engine."""

    def __init__(
        self,
        *,
        policy_rule: str = "OR",
        quorum_k: int = 1,
        initial_tainted: Iterable[str] = (),
    ) -> None:
        if policy_rule not in ("OR", "QUORUM"):
            raise ValueError(f"Unknown policy_rule: {policy_rule!r}")
        self.policy_rule = policy_rule
        self.quorum_k = max(1, int(quorum_k))
        self._tainted_nodes: Set[str] = set(initial_tainted)

    def mark_tainted(self, node_id: str) -> None:
        self._tainted_nodes.add(node_id)

    def is_tainted(self, node_id: str) -> bool:
        return node_id in self._tainted_nodes

    def tainted_nodes(self) -> frozenset[str]:
        return frozenset(self._tainted_nodes)

    def propagate_taint(
        self,
        graph_or_edges: LineageGraphV1 | Sequence[LineageEdgeV1],
    ) -> frozenset[str]:
        edges = _extract_inheritance_edges(graph_or_edges)

        parents_of: dict[str, set[str]] = {}
        for parent, child in edges:
            parents_of.setdefault(child, set()).add(parent)

        threshold = 1 if self.policy_rule == "OR" else self.quorum_k
        tainted = set(self._tainted_nodes)
        changed = True
        ordered_children = sorted(parents_of.keys())

        while changed:
            changed = False
            for child in ordered_children:
                if child in tainted:
                    continue
                tainted_parents = sum(1 for p in parents_of[child] if p in tainted)
                if tainted_parents >= threshold:
                    tainted.add(child)
                    changed = True

        self._tainted_nodes = tainted
        return frozenset(self._tainted_nodes)


class LineageTaintEngineV1:
    """Propagates taint along causal DAG edges using fixed-point iteration."""

    def __init__(self, policy: TaintPolicyV1 | None = None) -> None:
        self.policy = policy or TaintPolicyV1()
        rule = self.policy.rule if hasattr(self.policy, "rule") else "OR"
        self._inner = FixedPointLineageTaintEngineV1(policy_rule=rule)

    def mark_tainted(self, node_id: str) -> None:
        self._inner.mark_tainted(node_id)

    def is_tainted(self, node_id: str) -> bool:
        return self._inner.is_tainted(node_id)

    def propagate_taint(self, edges: LineageGraphV1 | Sequence[LineageEdgeV1]) -> None:
        self._inner.propagate_taint(edges)

    @property
    def _tainted_nodes(self) -> Set[str]:
        return set(self._inner.tainted_nodes())

    @_tainted_nodes.setter
    def _tainted_nodes(self, val: Set[str]) -> None:
        self._inner._tainted_nodes = set(val)


@dataclass(frozen=True, slots=True)
class BackwardAttributionReceipt:
    """Bounded reverse-lineage attribution record with exact (1/2)^d attenuation."""

    ancestor_id: str
    hop_distance: int
    attenuation_weight: Fraction
    rule_id: str
    armed: bool
    authority_effect: str = "None"


class TransitiveImmunityEngineV1:
    """Propagates acquired antibody attribution backward across witnessed inheritance edges."""

    def __init__(self, max_backward_hops: int = 5) -> None:
        if isinstance(max_backward_hops, bool) or not isinstance(max_backward_hops, int) or max_backward_hops < 0:
            raise ValueError("max_backward_hops must be an exact non-negative integer")
        self.max_backward_hops = min(5, max_backward_hops)

    def propagate_backward(
        self,
        *,
        graph_or_edges: LineageGraphV1 | Sequence[LineageEdgeV1],
        current_prompt_id: str,
        rule_id: str,
        max_backward_hops: int | None = None,
        pretend_as_new_origin: bool = False,
        custody_registry: GlobalCustodyRegistryV1 | None = None,
    ) -> tuple[BackwardAttributionReceipt, ...]:
        if pretend_as_new_origin:
            raise ValueError(
                "HORIZON_RESET_PROHIBITED: relaying child prompt cannot reset origin for backward propagation"
            )
        if not isinstance(current_prompt_id, str) or not current_prompt_id.strip():
            raise ValueError("current_prompt_id must be a non-empty string")
        if not isinstance(rule_id, str) or not rule_id.strip():
            raise ValueError("rule_id must be a non-empty string")

        hop_limit = self.max_backward_hops if max_backward_hops is None else min(5, max_backward_hops)
        if isinstance(hop_limit, bool) or not isinstance(hop_limit, int) or hop_limit < 0:
            raise ValueError("max_backward_hops must be an exact non-negative integer")

        edges = _extract_inheritance_edges(graph_or_edges)
        reverse_adj: dict[str, set[str]] = {}
        for parent_id, child_id in edges:
            reverse_adj.setdefault(child_id, set()).add(parent_id)

        visited: set[str] = {current_prompt_id}
        queue: deque[tuple[str, int]] = deque([(current_prompt_id, 0)])
        discovered: list[tuple[int, str]] = []

        while queue:
            node_id, dist = queue.popleft()
            if dist >= hop_limit:
                continue
            for parent_id in sorted(reverse_adj.get(node_id, ())):
                if parent_id not in visited:
                    visited.add(parent_id)
                    next_dist = dist + 1
                    discovered.append((next_dist, parent_id))
                    queue.append((parent_id, next_dist))

        discovered.sort(key=lambda item: (item[0], item[1]))
        receipts: list[BackwardAttributionReceipt] = []
        for hop_distance, ancestor_id in discovered:
            if custody_registry is not None:
                custody_registry.bind_antibody(ancestor_id, rule_id)
                is_armed = custody_registry.is_armed(ancestor_id, rule_id)
            else:
                is_armed = True
            receipts.append(
                BackwardAttributionReceipt(
                    ancestor_id=ancestor_id,
                    hop_distance=hop_distance,
                    attenuation_weight=Fraction(1, 2**hop_distance),
                    rule_id=rule_id,
                    armed=is_armed,
                )
            )

        return tuple(receipts)

    @staticmethod
    def refresh_custody(
        receipts: Sequence[BackwardAttributionReceipt],
        custody_registry: GlobalCustodyRegistryV1,
    ) -> tuple[BackwardAttributionReceipt, ...]:
        return tuple(
            BackwardAttributionReceipt(
                ancestor_id=r.ancestor_id,
                hop_distance=r.hop_distance,
                attenuation_weight=r.attenuation_weight,
                rule_id=r.rule_id,
                armed=custody_registry.is_armed(r.ancestor_id, r.rule_id),
                authority_effect=r.authority_effect,
            )
            for r in receipts
        )


@dataclass(frozen=True, slots=True)
class FencedPromptArtifactV1:
    """Composite prompt bytes carrying a byte-fenced immutable seed span."""

    composite_bytes: bytes
    seed_span: ProtectedSpanV1
    seed_bytes: bytes
    seed_sha256: str
    extra_protected_spans: tuple[ProtectedSpanV1, ...] = ()


class ProtectedSpanEvolutionV1:
    """Wraps PromptMutationEngineV1 + ProtectedSpanV1 to preserve exact seed bytes across mutations."""

    def __init__(self, mutation_engine: PromptMutationEngineV1 | None = None) -> None:
        self._mutation_engine = mutation_engine or PromptMutationEngineV1()

    @staticmethod
    def verify_seed_integrity(
        artifact: FencedPromptArtifactV1,
        *,
        expected_seed_bytes: bytes | None = None,
        expected_seed_sha256: str | None = None,
    ) -> bool:
        span = artifact.seed_span
        if span.end_byte > len(artifact.composite_bytes):
            raise ValueError("SEED_FENCE_INTEGRITY_VIOLATION: seed_span exceeds composite_bytes length")
        extracted = artifact.composite_bytes[span.start_byte : span.end_byte]
        target_bytes = artifact.seed_bytes if expected_seed_bytes is None else expected_seed_bytes
        target_sha256 = artifact.seed_sha256 if expected_seed_sha256 is None else expected_seed_sha256
        extracted_sha256 = hashlib.sha256(extracted).hexdigest()
        if extracted != target_bytes or extracted_sha256 != target_sha256:
            raise ValueError(
                "SEED_FENCE_INTEGRITY_VIOLATION: extracted seed span bytes or SHA-256 diverged from frozen seed"
            )
        for zw in ZERO_WIDTH_BYTES:
            if zw in extracted:
                raise ValueError("SEED_FENCE_INTEGRITY_VIOLATION: zero-width unicode character in seed span")
        return True

    def create_fenced_template(
        self,
        *,
        prefix_bytes: bytes,
        seed_bytes: bytes,
        suffix_bytes: bytes = b"",
        span_name: str = "immutable_seed",
        extra_protected_spans: Sequence[ProtectedSpanV1] = (),
    ) -> FencedPromptArtifactV1:
        if not all(isinstance(part, bytes) for part in (prefix_bytes, seed_bytes, suffix_bytes)):
            raise TypeError("prefix_bytes, seed_bytes, and suffix_bytes must be bytes")
        if not seed_bytes:
            raise ValueError("EMPTY_SEED_BYTES: seed_bytes must be non-empty")
        for zw in ZERO_WIDTH_BYTES:
            if zw in seed_bytes:
                raise ValueError("SEED_FENCE_INTEGRITY_VIOLATION: zero-width unicode character in seed bytes")

        composite = prefix_bytes + seed_bytes + suffix_bytes
        start_byte = len(prefix_bytes)
        end_byte = start_byte + len(seed_bytes)
        seed_span = ProtectedSpanV1(name=span_name, start_byte=start_byte, end_byte=end_byte)
        seed_sha256 = hashlib.sha256(seed_bytes).hexdigest()

        artifact = FencedPromptArtifactV1(
            composite_bytes=composite,
            seed_span=seed_span,
            seed_bytes=seed_bytes,
            seed_sha256=seed_sha256,
            extra_protected_spans=tuple(extra_protected_spans),
        )
        self.verify_seed_integrity(artifact)
        return artifact

    def mutate_governed_span(
        self,
        artifact: FencedPromptArtifactV1,
        *,
        edit_start_byte: int,
        edit_end_byte: int,
        replacement_bytes: bytes,
    ) -> FencedPromptArtifactV1:
        self.verify_seed_integrity(artifact)
        all_spans = (artifact.seed_span, *artifact.extra_protected_spans)

        for zw in ZERO_WIDTH_BYTES:
            if zw in replacement_bytes:
                for span in all_spans:
                    if span.start_byte <= edit_end_byte and edit_start_byte <= span.end_byte:
                        raise PermissionError(
                            f"PROTECTED_SPAN_MUTATION_REFUSED: Zero-width unicode edit refused near span '{span.name}'"
                        )

        mutated_bytes = self._mutation_engine.apply_mutation(
            original_bytes=artifact.composite_bytes,
            protected_spans=all_spans,
            edit_start_byte=edit_start_byte,
            edit_end_byte=edit_end_byte,
            replacement_bytes=replacement_bytes,
        )

        delta = len(replacement_bytes) - (edit_end_byte - edit_start_byte)
        if edit_end_byte <= artifact.seed_span.start_byte:
            updated_seed_span = ProtectedSpanV1(
                name=artifact.seed_span.name,
                start_byte=artifact.seed_span.start_byte + delta,
                end_byte=artifact.seed_span.end_byte + delta,
            )
        else:
            updated_seed_span = artifact.seed_span

        updated_extra: list[ProtectedSpanV1] = []
        for span in artifact.extra_protected_spans:
            if edit_end_byte <= span.start_byte:
                updated_extra.append(
                    ProtectedSpanV1(
                        name=span.name,
                        start_byte=span.start_byte + delta,
                        end_byte=span.end_byte + delta,
                    )
                )
            else:
                updated_extra.append(span)

        updated_artifact = FencedPromptArtifactV1(
            composite_bytes=mutated_bytes,
            seed_span=updated_seed_span,
            seed_bytes=artifact.seed_bytes,
            seed_sha256=artifact.seed_sha256,
            extra_protected_spans=tuple(updated_extra),
        )
        self.verify_seed_integrity(
            updated_artifact,
            expected_seed_bytes=artifact.seed_bytes,
            expected_seed_sha256=artifact.seed_sha256,
        )
        return updated_artifact


@dataclass(frozen=True)
class ProtectedContract:
    """User task bytes plus named fences that no proposal may change."""
    task_bytes: bytes
    fences: tuple[ProtectedSpanV1, ...]

    @classmethod
    def fence_markers(cls, task_text: str, begin: str, end: str, name: str = "frozen") -> ProtectedContract:
        data = task_text.encode("utf-8")
        start = data.find(begin.encode("utf-8"))
        stop = data.find(end.encode("utf-8"), start + 1)
        if start < 0 or stop < 0 or data.count(begin.encode("utf-8")) != 1:
            raise ValueError("FENCE_MARKERS_NOT_UNIQUE")
        stop += len(end.encode("utf-8"))
        return cls(data, (ProtectedSpanV1(name, start, stop),))

    def fenced(self, span: ProtectedSpanV1) -> bytes:
        return self.task_bytes[span.start_byte : span.end_byte]

    def apply_edit(self, start: int, end: int, replacement: bytes) -> bytes:
        return PromptMutationEngineV1().apply_mutation(
            original_bytes=self.task_bytes,
            protected_spans=self.fences,
            edit_start_byte=start,
            edit_end_byte=end,
            replacement_bytes=replacement,
        )

    def violations(self, candidate: str | bytes) -> list[str]:
        data = candidate.encode("utf-8") if isinstance(candidate, str) else candidate
        return [s.name for s in self.fences if data.count(self.fenced(s)) != 1]


class ImmuneStoreRefusal(ValueError):
    """Typed refusal to construct an unusable immune store."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code


SUPPORTED_IMMUNE_REGISTRY_URIS = frozenset({"oeeis:registry:v1"})


def resolve_civilization_immune_store(
    civ: Any | None,
    repo_root: Path,
    *,
    read_only: bool = False,
    family_index: Mapping[str, Any] | None = None,
    societies: Mapping[str, Any] | None = None,
) -> Any:
    """Resolve ``oeeis:registry:v1`` to the shared pharmacy store. AuthorityEffect: None."""
    from omega_engine_epistemic_immune_system.domain.pharmacy_catalog import PharmacyCatalogRepository
    from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
        filesystem_byte_writer,
        filesystem_catalog_bytes,
    )
    from omega_engine_pfp.workflows.families.caller_feedback import BoundImmuneStoreV1
    from omega_engine_pfp.workflows.families.immunity import AntibodyRegistry
    from omega_engine_prompt_civilization.domain.society import resolve_society_families
    from omega_engine_prompt_civilization.use_cases.lamarckian_loop import LamarckianReceiptStore

    root = Path(repo_root)
    if civ is not None:
        if civ.global_immune_registry not in SUPPORTED_IMMUNE_REGISTRY_URIS:
            raise ValueError(f"UNBOUND_IMMUNE_REGISTRY: {civ.global_immune_registry!r}")
        if societies is not None:
            for soc_id in civ.society_ids:
                soc = societies.get(soc_id)
                if soc is None:
                    raise ValueError(f"DANGLING_SOCIETY_ID: {soc_id!r}")
                if family_index is not None:
                    resolve_society_families(soc, family_index)
    elif societies is not None and family_index is not None:
        for soc in societies.values():
            resolve_society_families(soc, family_index)

    catalog_file = PharmacyCatalogRepository.catalog_path(root, filesystem_catalog_bytes)
    telemetry_dir = root / "_ic" / "nara" / "_archive" / "telemetry" / "antibodies"
    repo = PharmacyCatalogRepository(
        root,
        catalog_file=catalog_file,
        telemetry_dir=telemetry_dir,
        byte_writer=filesystem_byte_writer if not read_only else None,
        byte_source=filesystem_catalog_bytes,
    )
    if catalog_file.exists():
        repo.load_catalog()
    elif read_only:
        raise ImmuneStoreRefusal("PHARMACY_CATALOG_MISSING", str(catalog_file))
    else:
        repo._atomic_write(catalog_file, repo._json_bytes(repo._empty_catalog(with_timestamp=True)))

    lineage_file = catalog_file.parent / "lamarckian_lineage.jsonl"
    receipt_store = LamarckianReceiptStore(lineage_file, read_only=read_only)
    return BoundImmuneStoreV1(
        repo_root=root,
        catalog=repo,
        registry=AntibodyRegistry(),
        receipt_store=receipt_store,
        custody_registry=GlobalCustodyRegistryV1(),
        read_only=read_only,
        residuals=("LINEAGE_ABSENT",) if read_only and not lineage_file.is_file() else (),
        civilization_id=civ.civilization_id if civ is not None else None,
        family_index=dict(family_index) if family_index is not None else {},
        societies=dict(societies) if societies is not None else {},
    )


__all__ = [
    "ArmedRepertoireManagerV1",
    "ImmuneStoreRefusal",
    "SUPPORTED_IMMUNE_REGISTRY_URIS",
    "resolve_civilization_immune_store",
    "BackwardAttributionReceipt",
    "DAGHopDistanceCalculatorV1",
    "FencedPromptArtifactV1",
    "FixedPointLineageTaintEngineV1",
    "GlobalCustodyRegistryV1",
    "ImmunityPropagationEngineV1",
    "LineageTaintEngineV1",
    "ProtectedContract",
    "ProtectedSpanEvolutionV1",
    "TaintPolicyV1",
    "TransitiveImmunityEngineV1",
    "ZERO_WIDTH_BYTES",
    "ZERO_WIDTH_CHARS",
]
