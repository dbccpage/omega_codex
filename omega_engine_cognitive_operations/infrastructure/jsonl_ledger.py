"""Canonical JSONL ledger. Writes only into a caller-chosen directory."""

from __future__ import annotations

import json
from pathlib import Path

from omega_engine_cognitive_operations.domain.events import DomainEvent, digest_payload
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result


class LedgerReadbackRefused(ValueError):
    """A ledger line failed an integrity check at readback."""

    def __init__(self, code: str, line: int, detail: str) -> None:
        super().__init__(f"{code} at line {line}: {detail}")
        self.code = code
        self.line = line


def event_dict(event: DomainEvent) -> dict[str, object]:
    return {
        "authority_effect": event.authority_effect,
        "body": dict(event.body),
        "bout_id": event.bout_id,
        "event_id": event.event_id,
        "index": event.index,
        "name": event.name,
    }


def _ledger_file(directory: Path, bout_id: str) -> Path:
    """The bout's file, which must sit directly inside ``directory``."""
    name = bout_id.removeprefix("sha256:") + ".jsonl"
    target = directory / name
    if (
        not bout_id.removeprefix("sha256:")
        or "/" in name
        or "\\" in name
        or "\0" in name
        or target.resolve().parent != directory.resolve()
    ):
        raise ValueError(f"bout id escapes the ledger directory: {bout_id!r}")
    return target


class JsonlLedger:
    def __init__(self, directory: Path) -> None:
        self.directory = directory

    def append(self, events: tuple[DomainEvent, ...]) -> Result[None, Refusal]:
        if not events:
            return Ok(None)
        bout_id = events[0].bout_id
        try:
            target = _ledger_file(self.directory, bout_id)
        except ValueError as exc:
            return Err(Refusal(RefusalCode.OUTSIDE_CONTAINMENT, str(exc)))
        lines = [
            json.dumps(event_dict(event), sort_keys=True, separators=(",", ":"), ensure_ascii=True)
            for event in events
        ]
        payload = ("\n".join(lines) + "\n").encode("ascii")
        try:
            self.directory.mkdir(parents=True, exist_ok=True)
            with open(target, "xb") as f:
                f.write(payload)
            return Ok(None)
        except FileExistsError:
            try:
                existing = target.read_bytes()
            except OSError as exc:
                return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, f"ledger read failed: {exc}"))
            if existing == payload:
                return Ok(None)
            return Err(
                Refusal(
                    RefusalCode.LEDGER_CONFLICT,
                    f"divergent events for bout {bout_id}",
                )
            )
        except OSError as exc:
            return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, f"ledger write failed: {exc}"))
        return Ok(None)

    def events_for(self, bout_id: str) -> tuple[DomainEvent, ...]:
        """The bout's events. Raises ValueError on a malformed line or an escaping id."""
        target = _ledger_file(self.directory, bout_id)
        if not target.is_file():
            return ()
        events: list[DomainEvent] = []
        for number, line in enumerate(target.read_text(encoding="ascii").splitlines(), start=1):
            if not line:
                continue
            try:
                payload = json.loads(line)
                if payload["bout_id"] != bout_id:
                    raise LedgerReadbackRefused("LEDGER_BOUT_MISMATCH", number, "foreign bout id")
                if type(payload["index"]) is not int or payload["index"] != len(events):
                    raise LedgerReadbackRefused("LEDGER_INDEX_GAP", number, "unexpected event index")
                expected_id = digest_payload({
                    "authority_effect": "None", "body": payload["body"],
                    "bout_id": payload["bout_id"], "index": payload["index"],
                    "name": payload["name"],
                })
                if payload["event_id"] != expected_id:
                    raise LedgerReadbackRefused("LEDGER_EVENT_ID_MISMATCH", number, "event digest differs")
                if not isinstance(payload["body"], dict) or any(
                    type(key) is not str or type(value) is not str
                    for key, value in payload["body"].items()
                ):
                    raise ValueError("event body must contain only strings")
                body = tuple(sorted(payload["body"].items()))
                events.append(
                    DomainEvent(
                        event_id=payload["event_id"],
                        bout_id=payload["bout_id"],
                        index=int(payload["index"]),
                        name=payload["name"],
                        body=body,
                        authority_effect=payload["authority_effect"],
                    )
                )
            except LedgerReadbackRefused:
                raise
            except (ValueError, KeyError, TypeError, AttributeError) as exc:
                raise ValueError(f"malformed ledger line {number} in {target.name}: {exc}") from exc
        return tuple(events)
