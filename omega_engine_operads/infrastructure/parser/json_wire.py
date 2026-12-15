"""Strict JSON parser for wire data boundaries.

Enforces:
1. Exact string input types.
2. Rejection of duplicate JSON keys.
3. Rejection of non-finite numbers (NaN, Infinity).
"""

from __future__ import annotations

import json
from typing import Any


import math


def _exact_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def _reject_constant(value: str) -> None:
    raise ValueError(f"non-finite JSON number is forbidden: {value}")


def _parse_finite_float(value: str) -> float:
    result = float(value)
    if not math.isfinite(result):
        raise ValueError(f"non-finite JSON number or float overflow is forbidden: {value}")
    return result


def loads_strict_json(text: str) -> Any:
    if type(text) is not str:
        raise TypeError("JSON input must be an exact string")
    return json.loads(
        text,
        object_pairs_hook=_exact_object,
        parse_constant=_reject_constant,
        parse_float=_parse_finite_float,
    )


__all__ = ["loads_strict_json"]
