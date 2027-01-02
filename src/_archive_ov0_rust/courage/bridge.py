"""
Rust FFI Bridge — All Python-to-Rust wrappers in one module.

Every function here is a THIN ADAPTER over anomalon_core (Rust via PyO3).
No business logic. No fallbacks. Rust is the law.

All Rust imports are LAZY — anomalon_core is only loaded when a function
is actually called, not at module import time. This prevents import-time
crashes when the Rust extension isn't built.
"""

from __future__ import annotations

import json
import logging
from dataclasses import dataclass
from typing import Any

_log = logging.getLogger(__name__)


# ============================================================================
# Lazy Rust Import Helper
# ============================================================================

def _rust():
    """Lazy-load anomalon_core. Crashes loudly if missing."""
    import anomalon_core  # type: ignore[import-untyped]
    return anomalon_core


# ============================================================================
# Prompt Geometry — perceive, rs_out_prompt
# ============================================================================


def perceive(prompt: str):
    """Omega's perception function. Delegates to Rust."""
    return _rust().perceive(prompt)


def rs_out_prompt(prompt: str) -> str:
    """Generate optimal LLM injection format. Delegates to Rust."""
    return _rust().rs_out_prompt(prompt)


def rs_out_prompt_verbose(prompt: str) -> str:
    """Generate verbose injection for debugging. Delegates to Rust."""
    return _rust().rs_out_prompt_verbose(prompt)


def measure_volume(geometry) -> float:
    """Conformal volume measure. Stub until Rust Lambda-059."""
    return geometry.coherence * geometry.decidability


# ============================================================================
# Prompt Forge / Sieve / Master
# ============================================================================


def get_prompt_forge():
    """Lazy accessor for the Rust PromptForge."""
    return _rust().PromptForge


def get_epistemic_sieve():
    """Lazy accessor for the Rust EpistemicSieve."""
    return _rust().EpistemicSieve


def get_master():
    """Lazy accessor for the Rust Master."""
    return _rust().Master


class EpistemicTraceBridge:
    """Stub retained for DiamondPress compatibility."""

    def persist(self, data: str) -> None:  # noqa: ARG002
        pass


# ============================================================================
# Thermodynamic Gate — evaluate_tier
# ============================================================================

_gate_instance = None


def evaluate_tier(
    domain: str = "",
    complexity: float = 0.5,
    economic_fitness: float = 1.0,
) -> int:
    """Evaluate thermodynamic tier for a problem. Rust only.

    Returns tier number (0-3). Higher tier = more expensive pipeline.
    """
    global _gate_instance
    if _gate_instance is None:
        _gate_instance = _rust().ThermodynamicGate()

    tier = _gate_instance.evaluate(complexity, economic_fitness)
    _log.info(
        "gate_0_tier_decision: tier=%d domain=%s complexity=%.2f",
        tier, domain, complexity,
    )
    return tier


# ============================================================================
# Domain Router — evaluate_domain, MasterVerdict
# ============================================================================


@dataclass(frozen=True, slots=True)
class MasterVerdict:
    """Python representation of the Rust MasterVerdict struct."""
    is_globally_valid: bool
    tear_magnitude: float
    obstruction_type: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "is_globally_valid": self.is_globally_valid,
            "tear_magnitude": self.tear_magnitude,
            "obstruction_type": self.obstruction_type,
        }


def evaluate_domain(
    domain: str, params: dict[str, float] | None = None
) -> MasterVerdict:
    """Evaluate a domain through the Master Functor. Rust only."""
    if params is None:
        params = {}

    normalized = domain.strip().lower()
    if not normalized:
        return MasterVerdict(
            is_globally_valid=False,
            tear_magnitude=1.0,
            obstruction_type="invalid_domain",
        )

    json_str = _rust().evaluate_domain(normalized, params)
    data = json.loads(json_str)
    return MasterVerdict(
        is_globally_valid=data["is_globally_valid"],
        tear_magnitude=data["tear_magnitude"],
        obstruction_type=data["obstruction_type"],
    )

# ============================================================================
# Categorical Router — re-exported from bridges/categorical.py
# ============================================================================
from anomalon_kernel.courage.bridges.categorical import (  # noqa: F401
    KERNEL_LAMBDA_REGISTRY,
    CategoricalClassifier,
    CategoricalDomain,
    CategoricalOp,
    CategoricalSignature,
    KernelRouter,
    OmegaGeometry,
    Tier,
)

# ============================================================================
# AutoP Compiler Bridge — atp_lex, atp_parse, atp_check, atp_compile
# ============================================================================


def atp_lex(source: str) -> list[dict]:
    """Tokenize .atp source into a list of spanned token dicts.

    Each dict: {"token": <variant>, "span": [start, end]}.
    """
    raw = _rust().atp_lex(source)
    return json.loads(raw)


def atp_parse(source: str) -> dict:
    """Parse .atp source into a Topological AST dict.

    Returns the full AtpModule as a JSON-deserialized dict.
    Raises SyntaxError on parse failure.
    """
    raw = _rust().atp_parse(source)
    return json.loads(raw)


def atp_check(source: str) -> dict:
    """Lex, parse, and boundary-check .atp source end-to-end.

    Returns dict with keys: h1_tears, h2_tears, verdict, obstructions.
    Raises SyntaxError on parse failure.
    """
    raw = _rust().atp_check(source)
    return json.loads(raw)


def atp_compile(source: str) -> str:
    """Lex, parse, check, and compile .atp source to Python code.

    Returns generated Python source string.
    Raises RuntimeError if verification fails (non-Diamond verdict).
    Raises SyntaxError on parse failure.
    """
    return _rust().atp_compile(source)


# ============================================================================
# Convenience
# ============================================================================


def is_rust_available() -> bool:
    """Check if anomalon_core is importable."""
    try:
        _rust()
        return True
    except ImportError:
        return False


# ============================================================================
# Reasoning Graph — score_reasoning_graph (STORY-301-006)
# ============================================================================


def score_reasoning_graph(graph_json: str) -> str:
    """Score a ReasoningGraph via Rust L1 obstruction.

    Falls back to the Python heuristic scorer when Rust is unavailable.

    Args:
        graph_json: JSON string from ``ReasoningGraph.to_dict()`` + ``json.dumps()``.

    Returns:
        JSON string of the scored graph.
    """
    try:
        return _rust().score_reasoning_graph(graph_json)
    except (ImportError, AttributeError):
        from anomalon_kernel.courage.bridges.reasoning_graph import ReasoningGraph

        g = ReasoningGraph.from_dict(json.loads(graph_json))
        g.score_all_nodes()
        return json.dumps(g.to_dict())
