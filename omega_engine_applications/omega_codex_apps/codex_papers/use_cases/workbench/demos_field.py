"""Exact repair, residual projection, and context exposure demos.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Iterable, Optional

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop.result import Refusal, Result

from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.models import DemoCase, DemoReport
from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.ports import SourceLoaderPort
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.workbench.demo_support import (
    _dataclass_outcome,
    _run_loaded,
)


def demo_exact_repair(loader: Optional[SourceLoaderPort] = None) -> Result[DemoReport, Refusal]:
    """Run an exact and a cycle-inconsistent finite repair fixture."""

    def build(module: Any) -> Iterable[DemoCase]:
        edges = [("a", "b"), ("b", "c"), ("c", "a")]
        solver = module.ExactRepairSolver(["a", "b", "c"], edges)
        exact = solver.solve(
            {
                ("a", "b"): Fraction(1),
                ("b", "c"): Fraction(2),
                ("c", "a"): Fraction(-3),
            }
        )
        incompatible = solver.solve(
            {
                ("a", "b"): Fraction(1),
                ("b", "c"): Fraction(1),
                ("c", "a"): Fraction(1),
            }
        )
        return (
            DemoCase(
                "exact-triangle",
                "A zero-circulation declared triangle fixture returns an exact local repair.",
                _dataclass_outcome(exact, success=exact.success),
            ),
            DemoCase(
                "nonzero-curl-near-miss",
                "A cycle-inconsistent fixture is refused rather than silently repaired.",
                _dataclass_outcome(incompatible, success=incompatible.success),
            ),
        )

    return _run_loaded(
        "E",
        "DDA exact repair",
        "E",
        "Exact rational behavior for two declared three-vertex inputs only.",
        build,
        ("The demo does not infer repairability for a different carrier or input.",),
        loader,
    )


def demo_residual_projection(
    loader: Optional[SourceLoaderPort] = None,
) -> Result[DemoReport, Refusal]:
    """Run exact-tension and retained-circulation projection fixtures."""

    def build(module: Any) -> Iterable[DemoCase]:
        edges = [("a", "b"), ("b", "c"), ("c", "a")]
        projector = module.ResidualProjector(edges)
        tension = projector.project(
            {
                ("a", "b"): Fraction(2),
                ("b", "c"): Fraction(-2),
                ("c", "a"): Fraction(0),
            }
        )
        circulation = projector.project(
            {
                ("a", "b"): Fraction(1),
                ("b", "c"): Fraction(2),
                ("c", "a"): Fraction(3),
            }
        )
        return (
            DemoCase(
                "zero-circulation",
                "The declared cycle fixture reports no retained mean circulation.",
                _dataclass_outcome(tension, status=tension.status),
            ),
            DemoCase(
                "retained-circulation",
                "A nonzero mean circulation stays explicit in the local output.",
                _dataclass_outcome(circulation, status=circulation.status),
            ),
        )

    return _run_loaded(
        "R",
        "DDA residual projection",
        "R",
        "Exact rational decomposition on the fixed ordered three-cycle only.",
        build,
        ("Residual terminology is local to the source operation and its fixture.",),
        loader,
    )


def demo_context_exposure(
    loader: Optional[SourceLoaderPort] = None,
) -> Result[DemoReport, Refusal]:
    """Partition a small ambient edge field into a window and its boundary."""

    def build(module: Any) -> Iterable[DemoCase]:
        edges = [("a", "b"), ("b", "c"), ("c", "d"), ("d", "a"), ("a", "c")]
        extractor = module.ContextWindowExtractor(edges)
        receipt = extractor.expose(
            {"a", "b", "c"},
            {
                ("a", "b"): Fraction(1),
                ("b", "c"): Fraction(2),
                ("c", "d"): Fraction(3),
                ("d", "a"): Fraction(4),
                ("a", "c"): Fraction(5),
            },
        )
        return (
            DemoCase(
                "three-vertex-window",
                "Edges internal to the named window and its straddling boundary are separated.",
                _dataclass_outcome(receipt, status=receipt.status),
            ),
        )

    return _run_loaded(
        "C",
        "DDA context exposure",
        "C",
        "A finite edge partition for one explicit window and one ambient cochain.",
        build,
        loader=loader,
    )


__all__ = ["demo_context_exposure", "demo_exact_repair", "demo_residual_projection"]
