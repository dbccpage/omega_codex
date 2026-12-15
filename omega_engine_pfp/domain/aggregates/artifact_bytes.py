"""Deterministic JSON bytes for content-addressed PFP artifacts.

AuthorityEffect: None.

Moved unchanged from the retired ``research_claim`` aggregate, whose run-root
lifecycle had no live caller. The code-change, LLM-turn and prompt-artifact
writers address their stored JSON with these bytes.
"""

from __future__ import annotations

import json
from typing import Any, Mapping

from omega_engine_pfp.domain.validation import _fail


def _require_exact_dict(value: Any, label: str) -> dict[str, Any]:
    if type(value) is not dict or any(type(key) is not str for key in value):
        _fail(f"{label} must be an exact string-keyed object")
    return value


def canonical_json_artifact_bytes(value: Mapping[str, Any]) -> bytes:
    """Encode a primitive artifact deterministically for content addressing."""
    primitive = _require_exact_dict(value, "JSON artifact")
    return (
        json.dumps(
            primitive,
            ensure_ascii=False,
            allow_nan=False,
            separators=(",", ":"),
            sort_keys=True,
        )
        + "\n"
    ).encode("utf-8")


__all__ = ["canonical_json_artifact_bytes"]
