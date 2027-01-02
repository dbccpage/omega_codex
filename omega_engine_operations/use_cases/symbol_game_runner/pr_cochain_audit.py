"""Native evaluation of the declared changed-Python dependency carrier.

This projection is not a whole-repository dependency or behavioral proof.
Unresolved imports are outside its carrier. Syntax errors and detected layer
defects remain residuals even when a gauge could remove their cochain weight.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path
from typing import Mapping

from omega_engine.moscow.symbol_game.domain.ast_cochain.ast_dependency_complex import DependencyComplexBuilder
from omega_engine.moscow.symbol_game.domain.ast_cochain.ast_source_parser import PythonSourceParser

from omega_engine.moscow.symbol_game.domain.ports.exact_ports import ExactFunctionalPort
from omega_engine.moscow.symbol_game.domain.ports.pfp_math_port import PfpMathPort, get_pfp_math_port


def _bind_pfp_math_port() -> PfpMathPort:
    """The registered native builder; the default adapter registers on import."""
    try:
        return get_pfp_math_port()
    except RuntimeError:
        from omega_engine.moscow.symbol_game.infrastructure.adapters import rust_pfp_math  # noqa: F401

        return get_pfp_math_port()


def audit_sources(
    sources: Mapping[str, str],
    diff_text: str,
    functional: ExactFunctionalPort,
    target_dir: Path | None,
    layer_rules: Mapping[str, int] | None = None,
) -> dict:
    if not sources:
        raise ValueError("SOURCE_CARRIER_REQUIRED: no changed Python source supplied")
    if len(sources) > 256 or sum(len(s.encode("utf-8")) for s in sources.values()) > 2_000_000:
        raise ValueError("SOURCE_CARRIER_BUDGET_EXCEEDED")
    parsed = PythonSourceParser().parse(sources)
    if parsed.syntax_defects:
        raise ValueError(
            "SOURCE_SYNTAX_REFUSED: " + "; ".join(d.description for d in parsed.syntax_defects)
        )
    builder = DependencyComplexBuilder(layer_rules, port=_bind_pfp_math_port())
    # Bound dense matrix allocation before the builder materializes it. Source
    # byte limits alone do not bound the quadratic/cubic dependency carrier.
    edges = []
    for source, targets in parsed.imports.items():
        for target in targets:
            resolved = builder.resolve_target_module(target, parsed.modules)
            if resolved is not None and resolved != source:
                edges.append((source, resolved))
    edge_count = len(edges) or max(1, len(parsed.modules) - 1)
    if edge_count * len(parsed.modules) > 4096:
        raise ValueError("SOURCE_GEOMETRY_BUDGET_EXCEEDED")
    edge_set = set(edges)
    face_count = 0
    for u, v in edges:
        for v2, w in edges:
            if v2 == v and (u, w) in edge_set:
                face_count += 1
                if face_count * edge_count > 4096:
                    raise ValueError("SOURCE_GEOMETRY_BUDGET_EXCEEDED")
    complex_ = builder.build(parsed)

    # The native builder answers exact rationals; syntax sources are refused above.
    def exact(values):
        return [Fraction(str(value)) for value in values]

    receipt = functional.evaluate(
        [exact(row) for row in complex_.d0],
        [exact(row) for row in complex_.d1],
        exact(complex_.omega),
    )
    resolved = receipt.diagnostic_class == "ExactRepair" and not complex_.defect_descriptions
    evidence = {
        "schema": "omega.changed-python-cochain-audit.v1",
        "scope": "changed Python sources; only dependencies resolved within that declared carrier",
        "diff_sha256": hashlib.sha256(diff_text.encode("utf-8")).hexdigest(),
        "sources": {
            name: hashlib.sha256(source.encode("utf-8")).hexdigest()
            for name, source in sorted(sources.items())
        },
        "modules": list(complex_.modules),
        "synthetic_zero_weight_carrier": not edges,
        "edges": list(complex_.edges),
        "faces": list(complex_.faces),
        "defects": list(complex_.defect_descriptions),
        "input_digest": receipt.input_digest,
        "phi1": str(receipt.phi1),
        "gamma2": str(receipt.gamma2),
        "diagnostic_class": receipt.diagnostic_class,
        "second_stage_repairs": receipt.second_stage_repairs,
        "authority_effect": "None",
    }
    encoded = json.dumps(evidence, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(encoded).hexdigest()
    trace = None
    if target_dir is not None:
        target_dir.mkdir(parents=True, exist_ok=True)
        trace = target_dir / f"cochain-{digest}.json"
        trace.write_bytes(encoded)
    return {
        "terminal_status": "EXACT_REPAIR" if resolved else "OPEN_RESIDUAL",
        "rounds_completed": 1,
        "evidence_sha256": digest,
        "uns_trace_path": str(trace) if trace else None,
        "scope": evidence["scope"],
        "evidence": evidence,
        "authority_effect": "None",
    }
