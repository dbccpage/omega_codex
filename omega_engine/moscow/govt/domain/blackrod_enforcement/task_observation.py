"""Readback of one owning-store task and a selected event. AuthorityEffect: None."""

from __future__ import annotations

import json
import re
from dataclasses import asdict, dataclass, fields

from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

from .queued_halt_warrant import (
    QueuedHaltMandate,
    QueuedHaltRequest,
    canonical_bytes,
    digest_payload,
    parse_time,
)

_DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")
_STATES = frozenset({
    "SUBMITTED", "QUEUED", "PREFLIGHT", "RUNNING", "VERIFYING", "NEEDS_INPUT",
    "STATUS_UNKNOWN", "CANCELLED", "COMPLETED", "REFUSED", "FAILED",
})
_EVENT_FIELDS = frozenset({
    "task_id", "sequence", "event_type", "from_state", "to_state", "occurred_at_utc",
    "payload_digest", "previous_event_digest", "event_digest", "schema", "authority_effect",
})


def _require(condition: bool) -> None:
    if not condition:
        raise DomainInvariantError("INVALID_QUEUED_HALT_OBSERVATION")


def _digest(value: object) -> bool:
    return type(value) is str and _DIGEST.fullmatch(value) is not None


@dataclass(frozen=True, slots=True)
class TaskObservation:
    task_id: str
    envelope_digest: str
    repository: str
    repository_head_sha: str
    policy_digest: str
    state: str
    version: int
    chain_tip: str
    expected_version: int
    prefix_tip: str | None
    cancellation_event_json: str | None
    observed_at: str

    def __post_init__(self) -> None:
        _require(type(self.task_id) is str and bool(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._:-]{0,127}", self.task_id)))
        _require(type(self.repository) is str and bool(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._:/-]{0,254}", self.repository)))
        _require(type(self.repository_head_sha) is str and bool(re.fullmatch(r"[0-9a-f]{40}", self.repository_head_sha)))
        _require(all(_digest(value) for value in (self.envelope_digest, self.policy_digest, self.chain_tip)))
        _require(type(self.state) is str and self.state in _STATES)
        _require(type(self.version) is int and 1 <= self.version <= 10**9)
        _require(type(self.expected_version) is int and 1 <= self.expected_version < 10**9)
        _require(_digest(self.prefix_tip) if self.version >= self.expected_version else self.prefix_tip is None)
        parse_time(self.observed_at)
        self._validate_selected_event()

    def _validate_selected_event(self) -> None:
        if self.version <= self.expected_version:
            _require(self.cancellation_event_json is None)
            return
        _require(type(self.cancellation_event_json) is str and len(self.cancellation_event_json) <= 4096)
        try:
            event = json.loads(self.cancellation_event_json)
            _require(type(event) is dict and set(event) == _EVENT_FIELDS)
            _require(canonical_bytes(event).decode() == self.cancellation_event_json)
            _require(event["task_id"] == self.task_id)
            _require(type(event["sequence"]) is int and event["sequence"] == self.expected_version + 1)
            _require(type(event["event_type"]) is str and bool(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._:-]{0,127}", event["event_type"])))
            _require(event["from_state"] in _STATES and event["to_state"] in _STATES)
            _require(event["schema"] == "omega.oeos.harness-event.v1" and event["authority_effect"] == "None")
            parse_time(event["occurred_at_utc"])
            _require(all(_digest(event[key]) for key in ("payload_digest", "previous_event_digest", "event_digest")))
            _require(event["previous_event_digest"] == self.prefix_tip)
            body = {key: value for key, value in event.items() if key != "event_digest"}
            _require(digest_payload(event["schema"], body) == event["event_digest"])
            if self.version == self.expected_version + 1:
                _require(self.chain_tip == event["event_digest"] and self.state == event["to_state"])
        except (TypeError, ValueError, KeyError) as exc:
            raise DomainInvariantError("INVALID_QUEUED_HALT_OBSERVATION") from exc

    def to_payload(self) -> dict:
        return asdict(self)

    @classmethod
    def from_payload(cls, payload: dict) -> TaskObservation:
        _require(type(payload) is dict and set(payload) == {f.name for f in fields(cls)})
        return cls(**payload)


def matches_scope(observation: TaskObservation, request: QueuedHaltRequest, mandate: QueuedHaltMandate) -> bool:
    return (
        type(observation) is TaskObservation
        and observation.task_id == request.task_id == mandate.task_id
        and observation.envelope_digest == request.envelope_digest == mandate.envelope_digest
        and observation.expected_version == request.expected_version == mandate.expected_version
        and observation.repository == mandate.repository
        and observation.repository_head_sha == mandate.repository_head_sha
        and observation.policy_digest == mandate.policy_digest
    )


def require_queued_target(observation: TaskObservation, request: QueuedHaltRequest, mandate: QueuedHaltMandate) -> None:
    if not matches_scope(observation, request, mandate):
        raise DomainInvariantError("QUEUED_HALT_TARGET_MISMATCH")
    if (
        observation.state != "QUEUED"
        or observation.version != request.expected_version
        or observation.chain_tip != observation.prefix_tip
    ):
        raise DomainInvariantError("QUEUED_HALT_TARGET_NOT_QUEUED")


def observed_cancellation_matches(
    before: TaskObservation, after: TaskObservation,
    request: QueuedHaltRequest, mandate: QueuedHaltMandate,
) -> bool:
    if not matches_scope(after, request, mandate) or after.state != "CANCELLED":
        return False
    if after.prefix_tip != before.chain_tip or after.cancellation_event_json is None:
        return False
    event = json.loads(after.cancellation_event_json)
    payload = digest_payload("omega.oeos.lifecycle-evidence.v1", {
        "code": "TASK_CANCELLED",
        "evidence": {
            "cooperative": False,
            "expected_version": request.expected_version,
            "expected_envelope_digest": request.envelope_digest,
            "request_digest": request.canonical_digest,
        },
    })
    return (
        event["event_type"] == "TASK_CANCELLED"
        and event["from_state"] == "QUEUED"
        and event["to_state"] == "CANCELLED"
        and event["payload_digest"] == payload
    )
