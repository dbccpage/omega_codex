from __future__ import annotations

from typing import Annotated, Literal
from pydantic import Field, TypeAdapter, model_validator
from .typed_capabilities_v1 import StrictWire, canonical_bytes
from ..domain.anti_skills.json_wire import loads_strict_json

OPERATIONS = {
    "glossa.scan_hype_prose": (("paper",), "hits", "prose"),
    "glossa.scan_hype_code": (("code",), "hits", "code"),
    "glossa.merge_hits": (("hits", "hits"), "hits", "merge"),
    "glossa.propose_replacements": (("hits",), "suggestions", "replacements"),
    "glossa.report": (("suggestions",), "audit", "report"),
}
COLOURS = {
    "paper": "Paper",
    "code": "Code",
    "hits": "Audit",
    "suggestions": "Audit",
    "audit": "Audit",
}
LEGACY_COLOURS = {**COLOURS, "hits": "Audit.hype_hits", "suggestions": "Audit.lint_diff"}
GUARD = "glossa.refuse_missing_claim_envelope"
EFFECTS = frozenset({"read_subject", "emit_finding"})
_DOCS = dict[Annotated[str, Field(min_length=1, max_length=512)], str]


def validate_value(kind, value):
    from .claim_hygiene_v1_ports_binding import PORTS

    raw = canonical_bytes(value)
    if len(raw) > 2 * 1024 * 1024:
        raise ValueError("HYGIENE_VALUE_TOO_LARGE")
    result = PORTS[kind].validate_python(value, strict=True)
    return PORTS[kind].dump_python(result, mode="json")


def parse_operation(raw):
    from .hygiene_operation_v1 import HygieneOperationV1

    return HygieneOperationV1.model_validate_json(
        canonical_bytes(loads_strict_json(raw.decode("utf8")))
    )
