"""Compatibility names for retired matrix transport and historical reports.

Current matrix sends use the canonical PFP boundary and shared accounting. This
module cannot acquire credentials, send model requests, or enforce a live budget.
AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass, field
from typing import Any, NoReturn

from omega_engine_woland.infrastructure.live_openrouter_transport import (
    DEFAULT_ROUTED_MODEL,
    LiveOpenRouterSymbolGameTransport,
)


@dataclass(frozen=True)
class MatrixTurnRecord:
    """Historical report row; not current provider or budget authority."""

    call_index: int
    model: str
    prompt_tokens: int
    completion_tokens: int
    total_tokens: int
    cost_usd: float
    elapsed_s: float
    status_code: int
    authority_effect: str = "None"


@dataclass
class MatrixAccountingLedger:
    """Observational legacy report totals, never a live budget controller."""

    total_calls: int = 0
    prompt_tokens: int = 0
    completion_tokens: int = 0
    total_tokens: int = 0
    total_cost_usd: float = 0.0
    records: list[MatrixTurnRecord] = field(default_factory=list)
    errors: list[dict[str, Any]] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        """Preserve the existing report serialization format."""
        return {
            "authority_effect": "None",
            "total_calls": self.total_calls,
            "prompt_tokens": self.prompt_tokens,
            "completion_tokens": self.completion_tokens,
            "total_tokens": self.total_tokens,
            "total_cost_usd": round(self.total_cost_usd, 6),
            "records_count": len(self.records),
            "errors_count": len(self.errors),
        }


class WolandMatrixTransportAdapter:
    """Retired raw callable, retained only to refuse old integrations explicitly.

    Use ``synthesis_matrix.run_matrix(..., gateways=...)`` or
    ``call_model(..., gateway=...)`` with the existing accounted PFP gateway.
    Historical report dataclasses above remain readable without live dispatch.
    """

    def __init__(
        self,
        transport: LiveOpenRouterSymbolGameTransport | None = None,
        *,
        model: str = DEFAULT_ROUTED_MODEL,
        api_key: str | None = None,
        max_cost_usd: float | None = None,
        max_calls: int | None = None,
        timeout: float = 45.0,
    ) -> None:
        self._refuse()

    def __call__(
        self,
        url: str,
        headers: Mapping[str, str],
        payload: Mapping[str, Any],
        timeout: float,
    ) -> tuple[int, str]:
        self._refuse()

    @staticmethod
    def _refuse() -> NoReturn:
        from omega_engine_pfp.infrastructure.synthesis_matrix import RunnerRefusal

        raise RunnerRefusal(
            "WOLAND_MATRIX_TRANSPORT_RETIRED",
            "use synthesis_matrix with an accounted PFP gateway; raw transports are retired",
        )


__all__ = [
    "MatrixAccountingLedger",
    "MatrixTurnRecord",
    "WolandMatrixTransportAdapter",
]
