"""Boundary-Quotient Normal Form (BQNF) decisions for change events.

AuthorityEffect: None.

The decision runs in the native host action `bqnf_evaluate`
(`omega_solvers::cert_normal_forms::bqnf`). Amounts are exact: integers,
`Fraction`s or exact decimal text; repair amounts come back as `Fraction`. A
float amount is refused (`ValueError`), where the retired Python evaluator
computed in floats. The verdict never authorizes.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, Optional

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

from ..exact.native import NativeRefusal, invoke

ACTION = "bqnf_evaluate"
_AMOUNTS = ("delta_sum", "new_sum", "new_mean", "delta_revenue")


@dataclass(frozen=True)
class BqnfBoundary:
    """Declared query boundary for incremental change maintenance."""

    relations: tuple[str, ...] = ()
    attributes: tuple[str, ...] = ()
    predicates: tuple[str, ...] = ()
    groups: tuple[str, ...] = ()
    aggregates: tuple[str, ...] = ()
    retained_structure: tuple[str, ...] = ()

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> BqnfBoundary:
        return cls(
            relations=tuple(data.get("relations", ())),
            attributes=tuple(data.get("attributes", ())),
            predicates=tuple(data.get("predicates", ())),
            groups=tuple(data.get("groups", ())),
            aggregates=tuple(data.get("aggregates", ())),
            retained_structure=tuple(data.get("retained_structure", ())),
        )


@dataclass(frozen=True)
class BqnfCdcEvent:
    """CDC write event containing operation type and before/after images."""

    op: str
    relation: str
    old: Optional[Dict[str, Any]] = None
    new: Optional[Dict[str, Any]] = None

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> BqnfCdcEvent:
        return cls(
            op=str(data.get("op", "UPDATE")).upper(),
            relation=str(data.get("relation", "")),
            old=data.get("old"),
            new=data.get("new"),
        )


@dataclass(frozen=True)
class BqnfEvaluationResult:
    """Result of BQNF change evaluation against declared boundary."""

    normal_form: str
    decision: str
    terminal_route: str
    obstruction_class: str
    repair: Optional[Dict[str, Any]]
    evidence_sufficient: bool
    certified: bool
    authorized: bool = False
    reason: Optional[str] = None

    def to_dict(self) -> Dict[str, Any]:
        res: Dict[str, Any] = {
            "normal_form": self.normal_form,
            "decision": self.decision,
            "terminal_route": self.terminal_route,
            "obstruction_class": self.obstruction_class,
            "repair": self.repair,
            "evidence_sufficient": self.evidence_sufficient,
            "certified": self.certified,
            "authorized": self.authorized,
        }
        if self.reason is not None:
            res["reason"] = self.reason
        return res


def _wire(value: Any) -> Any:
    if isinstance(value, bool) or value is None or isinstance(value, (int, str)):
        return value
    if isinstance(value, float):
        return {"float": repr(value)}
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, dict):
        return {str(k): _wire(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_wire(v) for v in value]
    return str(value)


def _result(wire: Dict[str, Any]) -> BqnfEvaluationResult:
    repair = wire.get("repair")
    if isinstance(repair, dict):
        repair = {k: Fraction(v) if k in _AMOUNTS else v for k, v in repair.items()}
    return BqnfEvaluationResult(
        normal_form=wire["normal_form"],
        decision=wire["decision"],
        terminal_route=wire["terminal_route"],
        obstruction_class=wire["obstruction_class"],
        repair=repair if isinstance(repair, dict) else None,
        evidence_sufficient=wire["evidence_sufficient"],
        certified=wire["certified"],
        authorized=False,
        reason=wire.get("reason"),
    )


class BqnfValidator:
    """Evaluates CDC events against declared BQNF boundaries."""

    @classmethod
    def evaluate(
        cls,
        boundary: BqnfBoundary,
        event: BqnfCdcEvent,
        initial_state: Optional[Dict[str, Any]] = None,
    ) -> BqnfEvaluationResult:
        """Evaluate a CDC event against a boundary, returning typed evaluation result."""
        payload = {
            "boundary": {
                "relations": [str(x) for x in boundary.relations],
                "attributes": [str(x) for x in boundary.attributes],
                "predicates": [str(x) for x in boundary.predicates],
                "groups": [str(x) for x in boundary.groups],
                "aggregates": [str(x) for x in boundary.aggregates],
                "retained_structure": [str(x) for x in boundary.retained_structure],
            },
            "event": {
                "op": event.op,
                "relation": event.relation,
                "old": _wire(event.old or {}),
                "new": _wire(event.new or {}),
            },
            "initial_state": _wire(initial_state) if initial_state is not None else None,
        }
        try:
            return _result(invoke(ACTION, payload))
        except NativeRefusal as refusal:
            raise ValueError(refusal.message) from refusal

    @classmethod
    def evaluate_result(
        cls,
        boundary: BqnfBoundary,
        event: BqnfCdcEvent,
        initial_state: Optional[Dict[str, Any]] = None,
    ) -> Result[BqnfEvaluationResult, Refusal]:
        """Return a typed refusal when malformed values cannot be evaluated."""
        try:
            return Ok(cls.evaluate(boundary, event, initial_state))
        except (IndexError, KeyError, TypeError, ValueError) as exc:
            return Err(Refusal("BQNF_EVALUATION_REFUSED", str(exc), "bqnf.evaluate"))

    @classmethod
    def evaluate_case(cls, case: Dict[str, Any]) -> Dict[str, Any]:
        """Entrypoint compatible with dictionary case representations."""
        boundary = BqnfBoundary.from_dict(case.get("boundary", {}))
        event = BqnfCdcEvent.from_dict(case.get("event", {}))
        initial_state = case.get("initial_state")
        res = cls.evaluate(boundary, event, initial_state)
        return res.to_dict()
