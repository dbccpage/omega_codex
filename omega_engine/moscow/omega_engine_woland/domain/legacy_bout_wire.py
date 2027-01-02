"""Read-only decoding of Woland bout records written before the 2026-11-12 rename.

Jeremy's ruling (2026-11-12, option A): the engine never calls its own result
"authorized". New records say ``CHECK_PASSED``, ``ABLATED_WOULD_PASS_CHECK``,
``is_check_passed`` and ``check_evidence``. Records written earlier keep their
original bytes and digests. This module reads them; it never rewrites them.

- A receipt is classified by its field names and status: ``pre-rename`` or
  ``current``. A record that mixes both wires is refused (``MIXED_BOUT_WIRE``).
- A ``pre-rename`` receipt is translated into a current value object for reading
  only. The original bytes and their SHA-256 travel with it unchanged.
- The live outcome wire moved from ``bout-outcome.v1`` to ``bout-outcome.v2`` with
  the rename. A live v1 outcome comes from a native binary built before the rename
  and is refused, not translated: that is a stale build, not history.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, fields
from typing import Any, Mapping

from .models import WolandBoutReceiptV1

OUTCOME_SCHEMA_V1 = "omega.woland.bout-outcome.v1"
OUTCOME_SCHEMA = "omega.woland.bout-outcome.v2"
PRE_RENAME = "pre-rename"
CURRENT = "current"

#: Status values and field names of the pre-rename wire, mapped to the current ones.
PRE_RENAME_STATUSES = {
    "AUTHORIZED": "CHECK_PASSED",
    "ABLATED_WOULD_AUTHORIZE": "ABLATED_WOULD_PASS_CHECK",
}
PRE_RENAME_FIELDS = {
    "authorization_evidence": "check_evidence",
    "is_authorized": "is_check_passed",
}


def bout_wire(record: Mapping[str, Any]) -> str:
    """Classify a receipt or outcome record as ``pre-rename`` or ``current``."""
    status = record.get("status")
    if "status" in record and type(status) is not str:
        raise ValueError("BOUT_STATUS_INVALID: status must be a string")
    old = any(name in record for name in PRE_RENAME_FIELDS) or (
        status in PRE_RENAME_STATUSES)
    new = any(name in record for name in PRE_RENAME_FIELDS.values()) or (
        status in PRE_RENAME_STATUSES.values())
    if old and new:
        raise ValueError("MIXED_BOUT_WIRE: a record carries both pre-rename and current names")
    return PRE_RENAME if old else CURRENT


def current_view(record: Mapping[str, Any]) -> dict[str, Any]:
    """A current-names copy of ``record``; the input is not modified."""
    if bout_wire(record) == CURRENT:
        return dict(record)
    view = {PRE_RENAME_FIELDS.get(key, key): value for key, value in record.items()}
    status = view.get("status")
    if status in PRE_RENAME_STATUSES:
        view["status"] = PRE_RENAME_STATUSES[status]
    return view


@dataclass(frozen=True)
class HistoricalBoutReceipt:
    """A receipt as read, with the exact bytes it was read from."""

    wire: str
    original_bytes: bytes
    original_sha256: str
    receipt: WolandBoutReceiptV1
    #: Keys in the original record that the value object does not model. They are
    #: kept only in ``original_bytes``.
    unmodelled_keys: tuple[str, ...]


def _reject_float(text: str) -> Any:
    raise ValueError(f"FLOAT_REFUSED: {text}")


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    record: dict[str, Any] = {}
    for key, value in pairs:
        if key in record:
            raise ValueError(f"DUPLICATE_RECEIPT_KEY: {key}")
        record[key] = value
    return record


def read_bout_receipt(raw: bytes) -> HistoricalBoutReceipt:
    """Read a stored ``receipt.json`` of either wire without changing its bytes."""
    record = json.loads(raw.decode("utf-8"), parse_float=_reject_float,
                        parse_constant=_reject_float, object_pairs_hook=_unique_object)
    if type(record) is not dict:
        raise ValueError("RECEIPT_NOT_OBJECT: a bout receipt is a JSON object")
    wire = bout_wire(record)
    view = current_view(record)
    names = {item.name for item in fields(WolandBoutReceiptV1)}
    values = {key: value for key, value in view.items() if key in names}
    if "authorization_blockers" in values:
        values["authorization_blockers"] = tuple(values["authorization_blockers"])
    receipt = WolandBoutReceiptV1(**values)
    return HistoricalBoutReceipt(
        wire=wire, original_bytes=bytes(raw),
        original_sha256=hashlib.sha256(raw).hexdigest(), receipt=receipt,
        unmodelled_keys=tuple(sorted(
            key for key in record if PRE_RENAME_FIELDS.get(key, key) not in names)))


def admit_live_outcome_schema(outcome: Mapping[str, Any]) -> None:
    """Refuse a live outcome that is not on the current wire."""
    schema = outcome.get("schema_version")
    if schema == OUTCOME_SCHEMA_V1:
        raise ValueError("WOLAND_NATIVE_OUTCOME_STALE: bout-outcome.v1 comes from a native "
                         "binary built before the CHECK_PASSED rename; rebuild it")
    if schema != OUTCOME_SCHEMA:
        raise ValueError(f"WOLAND_NATIVE_OUTCOME_SCHEMA: unexpected schema {schema!r}")
    if bout_wire(outcome) != CURRENT:
        raise ValueError("WOLAND_NATIVE_OUTCOME_SCHEMA: a v2 outcome carries pre-rename names")
