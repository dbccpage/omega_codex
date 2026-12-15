"""Typed refusal and terminalization demos.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Iterable, Optional

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop.result import Refusal, Result

from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.models import DemoCase, DemoReport
from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.ports import SourceLoaderPort
from omega_engine_applications.omega_codex_apps.codex_papers.use_cases.workbench.demo_support import _dataclass_outcome, _run_loaded


def demo_typed_refusal(loader: Optional[SourceLoaderPort] = None) -> Result[DemoReport, Refusal]:
    """Show an accepted request alongside two fail-closed refusal fixtures."""

    def build(module: Any) -> Iterable[DemoCase]:
        gate = module.TypedRefusalGate({"local-locus"}, {"witness-001"})
        accepted = gate.evaluate(
            module.OperationRequest(
                op_letter="E",
                locus="local-locus",
                witness="witness-001",
                cost=Fraction(1),
                payload={"fixture": "accepted"},
            ),
            remaining_budget=Fraction(2),
        )
        no_witness = gate.evaluate(
            module.OperationRequest(
                op_letter="E",
                locus="local-locus",
                witness=None,
                cost=Fraction(1),
                payload={"fixture": "no-witness"},
            ),
            remaining_budget=Fraction(2),
        )
        over_budget = gate.evaluate(
            module.OperationRequest(
                op_letter="E",
                locus="local-locus",
                witness="witness-001",
                cost=Fraction(3),
                payload={"fixture": "over-budget"},
            ),
            remaining_budget=Fraction(2),
        )
        return (
            DemoCase(
                "grounded-witnessed-budgeted",
                "A request satisfying the fixture's three checks receives no refusal receipt.",
                {"decision": "ACCEPTED_FOR_LOCAL_FIXTURE", "refusal_receipt": accepted},
            ),
            DemoCase(
                "missing-witness-near-miss",
                "An unwitnessed request produces a typed refusal receipt.",
                _dataclass_outcome(no_witness, refusal_code=no_witness.refusal_code),
            ),
            DemoCase(
                "budget-near-miss",
                "A request above the supplied budget produces a typed refusal receipt.",
                _dataclass_outcome(over_budget, refusal_code=over_budget.refusal_code),
            ),
        )

    return _run_loaded(
        "M",
        "DDA typed refusal",
        "M",
        "Fail-closed checks over the fixed locus, witness, and budget fixtures.",
        build,
        ("The local acceptance branch authorizes no external action.",),
        loader,
    )


def demo_terminalization(loader: Optional[SourceLoaderPort] = None) -> Result[DemoReport, Refusal]:
    """Show continuation, zero-residual terminalization, and stagnation terminalization."""

    def build(module: Any) -> Iterable[DemoCase]:
        evaluator = module.TerminalizationEvaluator(progress_lookback=3)
        continuing = evaluator.evaluate(
            residual_norm=Fraction(2),
            remaining_budget=Fraction(5),
            residual_history=[Fraction(6), Fraction(4), Fraction(2)],
        )
        zero = evaluator.evaluate(
            residual_norm=Fraction(0),
            remaining_budget=Fraction(5),
            residual_history=[Fraction(2), Fraction(0)],
        )
        stagnant = evaluator.evaluate(
            residual_norm=Fraction(3),
            remaining_budget=Fraction(5),
            residual_history=[Fraction(3), Fraction(3), Fraction(3)],
        )
        return (
            DemoCase(
                "decreasing-residual-history",
                "A decreasing fixture history remains eligible to continue under this evaluator.",
                _dataclass_outcome(continuing, verdict=continuing.verdict),
            ),
            DemoCase(
                "zero-residual",
                "A zero finite residual yields the source's local terminal verdict.",
                _dataclass_outcome(zero, verdict=zero.verdict),
            ),
            DemoCase(
                "stagnant-history-near-miss",
                "A non-decreasing fixture window halts rather than claiming progress.",
                _dataclass_outcome(stagnant, verdict=stagnant.verdict),
            ),
        )

    return _run_loaded(
        "T",
        "DDA terminalization",
        "T",
        "Continuation control over three finite residual histories only.",
        build,
        ("A local terminal verdict is not a theorem-level terminal result.",),
        loader,
    )


__all__ = ["demo_terminalization", "demo_typed_refusal"]
