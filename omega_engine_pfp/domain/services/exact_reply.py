"""Versioned exact scalar answers for caller-bound PFP turns.

AuthorityEffect: None. These profiles select wire parsing and do not establish
mathematical acceptance. Retained reply bytes are never normalized.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

EXACT_REPLY_NAMESPACE = "urn:omega:pfp:exact-reply:"
EXACT_REPLY_VERSION = 1
MIN_INTEGER = -(2**63)
MAX_INTEGER = 2**63 - 1
_STATUS_VALUES = ("CHECK_PASSED", "CHECK_FAILED", "REFUSED", "HOLD")


def exact_reply_schema(kind: str, *, version: int = EXACT_REPLY_VERSION) -> dict[str, Any]:
    if type(version) is not int or version != EXACT_REPLY_VERSION:
        raise ValueError("EXACT_REPLY_PROFILE_UNSUPPORTED")
    shapes: dict[str, dict[str, Any]] = {
        "integer": {"type": "integer", "minimum": MIN_INTEGER, "maximum": MAX_INTEGER},
        "rational": {"type": "string", "pattern": r"^-?[0-9]+(?:/[1-9][0-9]*)?$"},
        "string": {"type": "string"},
        "status": {"type": "string", "enum": list(_STATUS_VALUES)},
    }
    if kind not in shapes:
        raise ValueError("EXACT_REPLY_KIND_UNSUPPORTED")
    return {"$id": f"{EXACT_REPLY_NAMESPACE}v{version}:{kind}", **shapes[kind]}


def exact_reply_profile(schema: Any) -> str | None:
    if type(schema) is not dict:
        return None
    properties = schema.get("properties")
    answer = properties.get("answer", schema) if type(properties) is dict else schema
    if type(answer) is not dict:
        return None
    identity = answer.get("$id")
    if type(identity) is not str or not identity.startswith(EXACT_REPLY_NAMESPACE):
        return None
    components = identity.removeprefix(EXACT_REPLY_NAMESPACE).split(":")
    if len(components) != 2 or components[0] != "v1":
        raise ValueError("EXACT_REPLY_PROFILE_UNSUPPORTED")
    kind = components[1]
    if answer != exact_reply_schema(kind):
        raise ValueError("EXACT_REPLY_SCHEMA_MISMATCH")
    return kind


def normalize_exact_answer(kind: str | None, answer: Any) -> Any:
    if kind == "rational":
        return str(Fraction(answer))
    return answer
