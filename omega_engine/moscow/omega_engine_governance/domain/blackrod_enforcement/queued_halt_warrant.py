"""One-task queued-halt request and host mandate values. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import json
import math
import re
from dataclasses import dataclass, fields
from datetime import datetime, timedelta

from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

QUEUED_HALT_ACTION = "CANCEL_QUEUED_TASK"
REQUEST_SCHEMA = "oegov-queued-halt-request-v1"
MANDATE_SCHEMA = "oegov-queued-halt-mandate-v1"
MAX_CANONICAL_BYTES = 262144
_IDENTIFIER = re.compile(r"[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\Z")
_SCOPED_IDENTIFIER = re.compile(r"[A-Za-z0-9][A-Za-z0-9._:/-]{0,254}\Z")
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")
_SIGNATURE = re.compile(r"[0-9a-f]{64}\Z")
_HEAD = re.compile(r"[0-9a-f]{40}\Z")
_TIME = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}\.[0-9]{6}Z\Z")


def _json_children(value: object):
    if type(value) is dict:
        if len(value) > 4096 or any(type(key) is not str for key in value):
            raise DomainInvariantError("INVALID_QUEUED_HALT_JSON")
        return value.values()
    if type(value) is list:
        if len(value) > 4096:
            raise DomainInvariantError("INVALID_QUEUED_HALT_JSON")
        return value
    if value is None or type(value) in (str, bool, int):
        return ()
    if type(value) is float and math.isfinite(value):
        return ()
    raise DomainInvariantError("INVALID_QUEUED_HALT_JSON")


def canonical_bytes(payload: object) -> bytes:
    """Bounded exact JSON values, sorted keys and compact UTF-8; never coerce objects."""
    pending = [(payload, 0)]
    visited = 0
    try:
        while pending:
            value, depth = pending.pop()
            visited += 1
            if visited > 4096 or depth > 16:
                raise DomainInvariantError("INVALID_QUEUED_HALT_JSON")
            pending.extend((child, depth + 1) for child in _json_children(value))
        encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"),
                             ensure_ascii=False, allow_nan=False).encode("utf-8")
        if len(encoded) > MAX_CANONICAL_BYTES:
            raise DomainInvariantError("INVALID_QUEUED_HALT_JSON")
        return encoded
    except (ValueError, TypeError, OverflowError, RecursionError) as exc:
        raise DomainInvariantError("INVALID_QUEUED_HALT_JSON") from exc


def digest_payload(schema: str, payload: object) -> str:
    if type(schema) is not str or _SCOPED_IDENTIFIER.fullmatch(schema) is None:
        raise DomainInvariantError("INVALID_QUEUED_HALT_JSON")
    material = schema.encode("utf-8") + b"\x00" + canonical_bytes(payload)
    return "sha256:" + hashlib.sha256(material).hexdigest()


def format_time(value: datetime) -> str:
    try:
        if type(value) is not datetime or value.utcoffset() != timedelta(0):
            raise DomainInvariantError("INVALID_QUEUED_HALT_TIME")
        return value.isoformat(timespec="microseconds").replace("+00:00", "Z")
    except (ValueError, TypeError, OverflowError) as exc:
        raise DomainInvariantError("INVALID_QUEUED_HALT_TIME") from exc


def parse_time(value: str) -> datetime:
    try:
        if type(value) is not str or _TIME.fullmatch(value) is None:
            raise ValueError("canonical UTC timestamp required")
        parsed = datetime.fromisoformat(value[:-1] + "+00:00")
        if format_time(parsed) != value:
            raise ValueError("canonical UTC timestamp required")
        return parsed
    except (ValueError, TypeError, OverflowError) as exc:
        raise DomainInvariantError("INVALID_QUEUED_HALT_TIME") from exc


def _require_string(value: str, pattern: re.Pattern[str], code: str) -> None:
    if type(value) is not str or pattern.fullmatch(value) is None:
        raise DomainInvariantError(code)


def _require_integer(value: int, minimum: int, maximum: int, code: str) -> None:
    if type(value) is not int or not minimum <= value <= maximum:
        raise DomainInvariantError(code)


def _require_header(action: str, schema: str, expected_schema: str, code: str) -> None:
    if type(action) is not str or action != QUEUED_HALT_ACTION:
        raise DomainInvariantError(code)
    if type(schema) is not str or schema != expected_schema:
        raise DomainInvariantError(code)


def _require_fields(payload: dict, record_type: type, code: str) -> None:
    if (type(payload) is not dict or any(type(key) is not str for key in payload)
            or set(payload) != {item.name for item in fields(record_type)}):
        raise DomainInvariantError(code)


@dataclass(frozen=True, slots=True)
class QueuedHaltRequest:
    request_id: str
    incident_id: str
    delegation_id: str
    delegation_digest: str
    principal_id: str
    task_id: str
    expected_version: int
    envelope_digest: str
    evidence_digest: str
    expires_at: str
    signature: str
    action: str = QUEUED_HALT_ACTION
    schema: str = REQUEST_SCHEMA

    def __post_init__(self) -> None:
        code = "INVALID_QUEUED_HALT_REQUEST"
        _require_header(self.action, self.schema, REQUEST_SCHEMA, code)
        for value in (self.request_id, self.incident_id, self.delegation_id, self.principal_id, self.task_id):
            _require_string(value, _IDENTIFIER, code)
        for value in (self.delegation_digest, self.envelope_digest, self.evidence_digest):
            _require_string(value, _DIGEST, code)
        _require_integer(self.expected_version, 1, 999999999, code)
        _require_string(self.signature, _SIGNATURE, code)
        try:
            parse_time(self.expires_at)
        except DomainInvariantError as exc:
            raise DomainInvariantError(code) from exc

    def to_payload(self) -> dict:
        return {item.name: getattr(self, item.name) for item in fields(self)}

    def signing_payload(self) -> dict:
        return {key: value for key, value in self.to_payload().items() if key != "signature"}

    @property
    def canonical_digest(self) -> str:
        self.__post_init__()
        return digest_payload(REQUEST_SCHEMA, self.to_payload())

    @classmethod
    def from_payload(cls, payload: dict) -> QueuedHaltRequest:
        _require_fields(payload, cls, "INVALID_QUEUED_HALT_REQUEST")
        return cls(**payload)


@dataclass(frozen=True, slots=True)
class QueuedHaltMandate:
    delegation_id: str
    principal_id: str
    task_id: str
    expected_version: int
    envelope_digest: str
    repository: str
    repository_head_sha: str
    policy_digest: str
    human_delegation_ref: str
    valid_from: str
    expires_at: str
    revocation_generation: int
    action: str = QUEUED_HALT_ACTION
    schema: str = MANDATE_SCHEMA

    def __post_init__(self) -> None:
        code = "INVALID_QUEUED_HALT_MANDATE"
        _require_header(self.action, self.schema, MANDATE_SCHEMA, code)
        for value in (self.delegation_id, self.principal_id, self.task_id):
            _require_string(value, _IDENTIFIER, code)
        for value in (self.repository, self.human_delegation_ref):
            _require_string(value, _SCOPED_IDENTIFIER, code)
        for value in (self.envelope_digest, self.policy_digest):
            _require_string(value, _DIGEST, code)
        _require_string(self.repository_head_sha, _HEAD, code)
        _require_integer(self.expected_version, 1, 999999999, code)
        _require_integer(self.revocation_generation, 0, 10**9, code)
        self._validate_window()

    def _validate_window(self) -> None:
        try:
            if parse_time(self.valid_from) >= parse_time(self.expires_at):
                raise DomainInvariantError("INVALID_QUEUED_HALT_MANDATE")
        except DomainInvariantError as exc:
            raise DomainInvariantError("INVALID_QUEUED_HALT_MANDATE") from exc

    def to_payload(self) -> dict:
        return {item.name: getattr(self, item.name) for item in fields(self)}

    @property
    def canonical_digest(self) -> str:
        self.__post_init__()
        return digest_payload(MANDATE_SCHEMA, self.to_payload())

    @classmethod
    def from_payload(cls, payload: dict) -> QueuedHaltMandate:
        _require_fields(payload, cls, "INVALID_QUEUED_HALT_MANDATE")
        return cls(**payload)
