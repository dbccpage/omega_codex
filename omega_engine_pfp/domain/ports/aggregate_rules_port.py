"""Port for the native run-root decision rules. AuthorityEffect: None.

The code-change and LLM-turn packet types validate their own wire shape. What
an evaluation decides (refusals, open obstructions, attempt disposition,
terminal status) is decided by the Rust host actions of the
``pfp_aggregates`` family. This module holds the port and the binding; the
adapter in ``omega_engine_pfp.infrastructure.native_aggregate_rules``
registers itself when it is imported.

An unbound or failing host is ``NativeAggregateRulesUnavailable``. There is no
Python fallback.
"""

from __future__ import annotations

from importlib import import_module
from typing import Any, Mapping, Protocol

from omega_engine_pfp.domain.errors.exceptions import RefusalError

#: The adapter module bound when no port has been registered.
DEFAULT_ADAPTER = "omega_engine_pfp.infrastructure.native_aggregate_rules"


class NativeAggregateRulesUnavailable(RefusalError):
    """The native decision rules could not be reached or answered malformed."""

    code = "NATIVE_AGGREGATE_RULES_UNAVAILABLE"


class AggregateRulesPort(Protocol):
    def decide(self, action: str, request: Mapping[str, Any]) -> Mapping[str, Any]:
        """Answer one ``pfp_aggregates`` action for one flat request."""


_bound: list[AggregateRulesPort] = []


def register_aggregate_rules(port: AggregateRulesPort | None) -> None:
    """Bind ``port``; ``None`` clears the binding."""
    _bound.clear()
    if port is not None:
        _bound.append(port)


def aggregate_rules() -> AggregateRulesPort:
    """The bound port, binding the default adapter on first use."""
    if not _bound:
        import_module(DEFAULT_ADAPTER)
    if not _bound:
        raise NativeAggregateRulesUnavailable("no native aggregate rules adapter is bound")
    return _bound[0]


def decide(action: str, request: Mapping[str, Any]) -> Mapping[str, Any]:
    return aggregate_rules().decide(action, request)
