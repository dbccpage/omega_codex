"""Native adapter for the PFP MSS-N tower port. AuthorityEffect: None.

Sends requests to the Rust host actions `pfp_tower_parse`, `pfp_tower_stages`
and `pfp_sn_stage_checks` and returns their decoded answers. It decides
nothing: a missing host, a transport refusal, a native error or a malformed
answer raises `PfpTowerUnavailable`.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from typing import Any

from ...domain.ports.pfp_tower_port import PfpTowerPort, PfpTowerUnavailable


class RustPfpTowerAdapter(PfpTowerPort):
    def __init__(self, host: Any | None = None) -> None:
        self._host = host
        self._stages: tuple[Mapping[str, Any], ...] | None = None

    def _call(self, action: str, payload: Mapping[str, Any]) -> Mapping[str, Any]:
        try:
            if self._host is None:
                from ...ffi import get_default_host

                self._host = get_default_host()
            outcome = self._host.invoke_runtime(action, dict(payload))
        except Exception as error:  # the host could not be started at all
            raise PfpTowerUnavailable(f"{action}: {type(error).__name__}: {error}") from error
        if getattr(outcome, "is_err", False):
            refusal = outcome.unwrap_err()
            raise PfpTowerUnavailable(
                f"{action}: {getattr(refusal, 'code', 'REFUSED')}: {getattr(refusal, 'message', refusal)}"
            )
        value = outcome.unwrap() if hasattr(outcome, "unwrap") else outcome
        if not isinstance(value, Mapping) or value.get("success") is not True:
            error = value.get("error") if isinstance(value, Mapping) else value
            raise PfpTowerUnavailable(f"{action}: {error}")
        result = value.get("result")
        if not isinstance(result, Mapping):
            raise PfpTowerUnavailable(f"{action}: the host answered without a result")
        return result

    def parse(self, text: str, profile: str, level: int | None = None) -> Mapping[str, Any]:
        payload: dict[str, Any] = {"text": text, "profile": profile}
        if level is not None:
            payload["level"] = level
        return self._call("pfp_tower_parse", payload)

    def stages(self) -> Sequence[Mapping[str, Any]]:
        if self._stages is None:
            rows = self._call("pfp_tower_stages", {}).get("stages")
            if not isinstance(rows, list):
                raise PfpTowerUnavailable("pfp_tower_stages: stages must be a list")
            self._stages = tuple(rows)
        return self._stages

    def sn_checks(self, separation: tuple[str, str] | None = None) -> Mapping[str, Any]:
        payload: dict[str, Any] = {}
        if separation is not None:
            payload["separation"] = list(separation)
        return self._call("pfp_sn_stage_checks", payload)


__all__ = ["RustPfpTowerAdapter"]
