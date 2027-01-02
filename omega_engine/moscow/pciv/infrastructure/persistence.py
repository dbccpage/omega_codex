"""Persistence and projection crash recovery for Prompt Civ.

Remediates SYS-PCIV-008: replaces unconditional is_consistent=True projection
replay with canonical sequence, prev_sha256 link, and event_sha256 digest verification
across both in-memory event logs and durable .jsonl files.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
from copy import deepcopy
from pathlib import Path
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any, Mapping

GENESIS_PREV_SHA256 = "0" * 64

CORRUPTION_CODES = frozenset(
    {
        "HASH_CHAIN_MISMATCH",
        "EVENT_DIGEST_TAMPERED",
        "SEQUENCE_GAP",
        "TRUNCATED_JSON_RECORD",
        "DUPLICATE_JSON_KEY",
        "TAIL_TRUNCATED",
        "HEAD_ANCHOR_MISMATCH",
    }
)

_REQUIRED_EVENT_FIELDS = frozenset(
    {
        "seq",
        "prompt_id",
        "kind",
        "payload",
        "prev_sha256",
        "event_sha256",
    }
)


@dataclass(frozen=True)
class JournalHeadAnchor:
    """Head of a verified journal: the last sequence number and its event digest.

    A hash chain alone cannot show that the final records were deleted. The caller
    must keep this anchor somewhere the journal writer cannot rewrite (another
    host, a signed receipt, a separate custody store) and pass it back on load.
    """

    seq: int
    event_sha256: str


def head_anchor_of(events: Sequence[Mapping[str, Any]]) -> JournalHeadAnchor | None:
    """Anchor for the last record of an already chain-verified journal, or None if empty."""
    if not events:
        return None
    last = events[-1]
    return JournalHeadAnchor(seq=int(last["seq"]), event_sha256=str(last["event_sha256"]))


def verify_head_anchor(
    events: Sequence[Mapping[str, Any]], anchor: JournalHeadAnchor
) -> tuple[str, str] | None:
    """Refuse a journal that no longer reaches ``anchor``; ``events`` must be chain-verified.

    Records appended after the anchor are allowed. Returns ``(code, detail)`` on
    refusal and ``None`` when the journal still contains the anchored record.
    Scope: detects deletion or replacement at or before the anchored position only;
    it does not show anything about records after the anchor.
    """
    if len(events) <= anchor.seq:
        return (
            "TAIL_TRUNCATED",
            f"journal has {len(events)} records but the anchor expects at least {anchor.seq + 1}",
        )
    at = events[anchor.seq]
    if int(at["seq"]) != anchor.seq or str(at["event_sha256"]) != anchor.event_sha256:
        return (
            "HEAD_ANCHOR_MISMATCH",
            f"record at seq={anchor.seq} does not match the anchored digest",
        )
    return None


class PromptProjectionV1:
    """Projected summary state for a prompt genome."""

    def __init__(self, prompt_id: str, pass_count: int = 0) -> None:
        self.prompt_id = prompt_id
        self.pass_count = pass_count


class RecoveredProjections(dict):
    """Projections recovered consistently from durable event log replay."""

    def __init__(self, *args: Any, is_consistent: bool = True, **kwargs: Any) -> None:
        super().__init__(*args, **kwargs)
        self.is_consistent = is_consistent
        self.projections = self

    @property
    def pass_count(self) -> int:
        return sum(getattr(p, "pass_count", 0) for p in self.values())


class VerifiedRecoveredProjections(RecoveredProjections):
    """Projections recovered from verified hash-chained event replay."""

    def __init__(
        self,
        *args: Any,
        is_consistent: bool = True,
        corruption_code: str | None = None,
        verified_event_count: int = 0,
        corruption_detail: str | None = None,
        **kwargs: Any,
    ) -> None:
        super().__init__(*args, is_consistent=is_consistent, **kwargs)
        if corruption_code is not None and corruption_code not in CORRUPTION_CODES:
            raise ValueError(f"Unknown corruption_code: {corruption_code!r}")
        self.corruption_code = corruption_code
        self.verified_event_count = verified_event_count
        self.corruption_detail = corruption_detail


def compute_event_sha256(
    *,
    seq: int,
    prompt_id: str,
    kind: str,
    payload: Mapping[str, Any],
    prev_sha256: str,
) -> str:
    """Compute canonical SHA-256 hex digest over (seq, prompt_id, kind, payload, prev_sha256)."""
    canonical_tuple = [seq, prompt_id, kind, dict(payload), prev_sha256]
    encoded = json.dumps(
        canonical_tuple,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("ascii")
    return hashlib.sha256(encoded).hexdigest()


def _unique_json_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, val in pairs:
        if key in obj:
            raise ValueError(f"duplicate JSON key: {key!r}")
        obj[key] = val
    return obj


def _reject_json_constant(token: str) -> Any:
    raise ValueError(f"non-finite JSON constant forbidden: {token!r}")


def _strict_json_loads(line: str) -> Any:
    return json.loads(
        line,
        object_pairs_hook=_unique_json_pairs,
        parse_constant=_reject_json_constant,
    )


def _validate_record_shape(record: Any, expected_seq: int) -> tuple[str | None, str | None]:
    if not isinstance(record, dict) or not _REQUIRED_EVENT_FIELDS.issubset(record.keys()):
        return ("TRUNCATED_JSON_RECORD", f"record at index {expected_seq} is missing required fields")
    if set(record.keys()) != _REQUIRED_EVENT_FIELDS:
        extra = sorted(set(record.keys()) - _REQUIRED_EVENT_FIELDS)
        return ("EVENT_DIGEST_TAMPERED", f"record at index {expected_seq} contains unhashed extra fields: {extra}")
    seq = record.get("seq")
    if isinstance(seq, bool) or not isinstance(seq, int) or seq != expected_seq:
        return ("SEQUENCE_GAP", f"expected seq={expected_seq}, observed seq={seq!r}")
    prompt_id = record.get("prompt_id")
    kind = record.get("kind")
    if not isinstance(prompt_id, str) or not prompt_id or not isinstance(kind, str) or not kind:
        return ("TRUNCATED_JSON_RECORD", f"invalid prompt_id or kind at seq={expected_seq}")
    if not isinstance(record.get("payload"), dict):
        return ("TRUNCATED_JSON_RECORD", f"payload at seq={expected_seq} must be a JSON object")
    return (None, None)


def _validate_single_record(
    record: Any,
    *,
    expected_seq: int,
    expected_prev_sha256: str,
) -> tuple[str | None, str | None, str | None]:
    """Validate one parsed event record against sequence, chain link, and digest contracts."""
    shape_code, shape_detail = _validate_record_shape(record, expected_seq)
    if shape_code is not None:
        return (shape_code, shape_detail, None)

    prev_sha256 = record.get("prev_sha256")
    if not isinstance(prev_sha256, str) or prev_sha256 != expected_prev_sha256:
        return (
            "HASH_CHAIN_MISMATCH",
            f"at seq={expected_seq}, expected prev_sha256={expected_prev_sha256}, got {prev_sha256!r}",
            None,
        )

    try:
        recomputed = compute_event_sha256(
            seq=record["seq"],
            prompt_id=record["prompt_id"],
            kind=record["kind"],
            payload=record["payload"],
            prev_sha256=prev_sha256,
        )
    except (TypeError, ValueError) as exc:
        return ("EVENT_DIGEST_TAMPERED", f"non-canonical payload at seq={expected_seq}: {exc}", None)

    event_sha256 = record.get("event_sha256")
    if not isinstance(event_sha256, str) or recomputed != event_sha256:
        return (
            "EVENT_DIGEST_TAMPERED",
            f"at seq={expected_seq}, recomputed digest {recomputed} != stored {event_sha256!r}",
            None,
        )

    return (None, None, recomputed)


class VerifiedProjectionEngineV1:
    """Projection engine verifying hash-chained event logs in memory or durable .jsonl storage."""

    def __init__(self, log_path: Path | str | None = None) -> None:
        self._log_path = Path(log_path) if log_path is not None else None
        self._events: list[dict[str, Any]] = []
        if self._log_path is not None and self._log_path.exists():
            self._load_existing_log_into_memory()

    @property
    def events(self) -> list[dict[str, Any]]:
        """Mutable reference to in-memory event records (for replay and tamper testing)."""
        return self._events

    def head_anchor(self) -> JournalHeadAnchor | None:
        """Current head, to be stored independently of the journal file."""
        return head_anchor_of(self._events)

    def verify_against_anchor(self, anchor: JournalHeadAnchor) -> tuple[str, str] | None:
        """Refuse when the loaded journal no longer reaches an independently held anchor."""
        return verify_head_anchor(self._events, anchor)

    def _load_existing_log_into_memory(self) -> None:
        if self._log_path is None or not self._log_path.exists():
            return
        try:
            raw_text = self._log_path.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            return
        if not raw_text:
            return
        loaded: list[dict[str, Any]] = []
        for line in raw_text.splitlines():
            try:
                parsed = _strict_json_loads(line)
            except (json.JSONDecodeError, ValueError):
                return
            if not isinstance(parsed, dict):
                return
            loaded.append(parsed)
        self._events = loaded

    def append_event(
        self,
        *,
        prompt_id: str,
        kind: str,
        payload: Mapping[str, Any] | None = None,
    ) -> dict[str, Any]:
        """Append a canonically sequenced and hash-chained event."""
        if not isinstance(prompt_id, str) or not prompt_id.strip():
            raise ValueError("prompt_id must be a non-empty string")
        if not isinstance(kind, str) or not kind.strip():
            raise ValueError("kind must be a non-empty string")
        payload_dict = {} if payload is None else deepcopy(dict(payload))

        check = self.recover_from_crash()
        if not check.is_consistent:
            raise ValueError(
                f"APPEND_REFUSED_CORRUPTED_LOG: cannot append onto corrupted log ({check.corruption_code})"
            )
        if self._log_path is not None and self._log_path.exists():
            items, _err = self._iter_replay_items()
            self._events = [deepcopy(rec) for ok, rec, _, _ in items if ok and isinstance(rec, dict)]

        seq = len(self._events)
        prev_sha256 = GENESIS_PREV_SHA256 if seq == 0 else str(self._events[-1]["event_sha256"])
        event_sha256 = compute_event_sha256(
            seq=seq,
            prompt_id=prompt_id,
            kind=kind,
            payload=payload_dict,
            prev_sha256=prev_sha256,
        )
        record: dict[str, Any] = {
            "seq": seq,
            "prompt_id": prompt_id,
            "kind": kind,
            "payload": payload_dict,
            "prev_sha256": prev_sha256,
            "event_sha256": event_sha256,
        }

        if self._log_path is not None:
            self._log_path.parent.mkdir(parents=True, exist_ok=True)
            serialized_line = (
                json.dumps(record, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False) + "\n"
            )
            with self._log_path.open("ab") as handle:
                handle.write(serialized_line.encode("ascii"))
                handle.flush()
                os.fsync(handle.fileno())

        self._events.append(record)
        return deepcopy(record)

    def record_event(self, event: Mapping[str, Any] | Any) -> dict[str, Any]:
        """Compatibility wrapper accepting dict or PromptCivEventV1."""
        if hasattr(event, "event_kind") and hasattr(event, "semantic_subject"):
            raw_payload = getattr(event, "payload", {})
            prompt_id = ""
            if isinstance(raw_payload, Mapping):
                prompt_id = str(raw_payload.get("prompt_id") or "")
            if not prompt_id:
                prompt_id = str(getattr(event, "semantic_subject", ""))
            kind = str(getattr(event, "event_kind", ""))
            payload = dict(raw_payload) if isinstance(raw_payload, Mapping) else {}
        elif isinstance(event, Mapping):
            prompt_id = str(event.get("prompt_id", ""))
            kind = str(event.get("kind") or event.get("type", ""))
            raw_payload = event.get("payload")
            if isinstance(raw_payload, Mapping):
                payload = dict(raw_payload)
            else:
                payload = {k: v for k, v in event.items() if k not in {"prompt_id", "kind", "type"}}
        else:
            raise TypeError(f"Unsupported event type: {type(event)!r}")

        return self.append_event(prompt_id=prompt_id, kind=kind, payload=payload)

    def project_from_event_log(self, event_log: Any) -> VerifiedRecoveredProjections:
        """Projects events directly from a DurableEventLogV1 instance."""
        if hasattr(event_log, "get_events"):
            for evt in event_log.get_events():
                self.record_event(evt)
        return self.recover_from_crash()

    def _iter_replay_items(self) -> tuple[list[tuple[bool, Any, str | None, str | None]], str | None]:
        if self._log_path is None:
            return ([(True, item, None, None) for item in self._events], None)

        if not self._log_path.exists():
            return ([], None)

        try:
            raw_text = self._log_path.read_bytes().decode("utf-8")
        except UnicodeDecodeError as exc:
            return ([], f"invalid UTF-8 in journal: {exc}")

        if not raw_text:
            return ([], None)

        items: list[tuple[bool, Any, str | None, str | None]] = []
        for idx, line in enumerate(raw_text.splitlines()):
            if not line.strip():
                items.append((False, None, f"blank or truncated record at line {idx}", "TRUNCATED_JSON_RECORD"))
                continue
            try:
                parsed = _strict_json_loads(line)
            except ValueError as exc:
                err_msg = str(exc)
                if "duplicate JSON key" in err_msg:
                    items.append((False, None, f"duplicate JSON key at line {idx}: {exc}", "DUPLICATE_JSON_KEY"))
                else:
                    items.append((False, None, f"truncated or malformed JSON at line {idx}: {exc}", "TRUNCATED_JSON_RECORD"))
                continue
            except json.JSONDecodeError as exc:
                items.append((False, None, f"truncated or malformed JSON at line {idx}: {exc}", "TRUNCATED_JSON_RECORD"))
                continue
            items.append((True, parsed, None, None))
        return (items, None)

    def recover_from_crash(self) -> VerifiedRecoveredProjections:
        """Replay and verify every event record before exposing recovered projections."""
        items, fatal_decode_err = self._iter_replay_items()
        if fatal_decode_err is not None:
            return VerifiedRecoveredProjections(
                {},
                is_consistent=False,
                corruption_code="TRUNCATED_JSON_RECORD",
                verified_event_count=0,
                corruption_detail=fatal_decode_err,
            )

        projections: dict[str, PromptProjectionV1] = {}
        expected_prev = GENESIS_PREV_SHA256

        for expected_seq, (ok_json, record, json_err, err_code) in enumerate(items):
            if not ok_json:
                return VerifiedRecoveredProjections(
                    {},
                    is_consistent=False,
                    corruption_code=err_code or "TRUNCATED_JSON_RECORD",
                    verified_event_count=expected_seq,
                    corruption_detail=json_err,
                )
            code, detail, verified_sha = _validate_single_record(
                record,
                expected_seq=expected_seq,
                expected_prev_sha256=expected_prev,
            )
            if code is not None or verified_sha is None:
                return VerifiedRecoveredProjections(
                    {},
                    is_consistent=False,
                    corruption_code=code,
                    verified_event_count=expected_seq,
                    corruption_detail=detail,
                )

            expected_prev = verified_sha
            pid = str(record["prompt_id"])
            if pid not in projections:
                projections[pid] = PromptProjectionV1(prompt_id=pid)
            if record["kind"] == "ExecutionPass":
                projections[pid].pass_count += 1
            elif isinstance(record.get("payload"), dict) and "pass_count" in record["payload"]:
                projections[pid].pass_count += int(record["payload"]["pass_count"])

        return VerifiedRecoveredProjections(
            projections,
            is_consistent=True,
            corruption_code=None,
            verified_event_count=len(items),
            corruption_detail=None,
        )


PromptCivProjectionEngineV1 = VerifiedProjectionEngineV1

__all__ = [
    "CORRUPTION_CODES",
    "GENESIS_PREV_SHA256",
    "PromptCivProjectionEngineV1",
    "PromptProjectionV1",
    "RecoveredProjections",
    "VerifiedProjectionEngineV1",
    "VerifiedRecoveredProjections",
    "compute_event_sha256",
]
