"""Rust ``oeos_verify_event_chain`` agrees with the Python lifecycle, case for case.

The Rust port (``omega_task_harness::harness_event_v1``) owns
``omega.oeos.harness-event.v1``. Python's ``HarnessEventV1.from_canonical`` plus
``verify_event_chain`` stay in ``TaskAggregateV1.__post_init__`` as the in-process
guard, so this test holds the two to the same answer: the final state, or the same
refusal code and message. Cases are random walks over the eleven-state table
(self-loops included) and single mutations of them, from a fixed seed; the case
table is pinned by digest so a generator change is visible.

Needs the native host binary (``OMEGA_SYMBOL_GAME_HOST``). AuthorityEffect: None.
"""

from __future__ import annotations

import copy
import hashlib
import json
import random

import pytest

from omega_engine_operating_system.adapters.rust_host.native_event_chain import (
    NativeEventChainVerifier,
)
from omega_engine_operating_system.domain.task import (
    ALLOWED_TRANSITIONS,
    GENESIS_EVENT_DIGEST,
    HarnessEventV1,
    TaskInvariantError,
    TaskStateV1,
    verify_event_chain,
)

SEED = 20261109
WALKS = 120
BATCH = 60


def _walk(rng: random.Random, task_id: str) -> list[dict[str, object]]:
    events = [
        HarnessEventV1.create(
            task_id=task_id,
            sequence=1,
            event_type="TASK_SUBMITTED",
            from_state=None,
            to_state=TaskStateV1.SUBMITTED,
            occurred_at_utc="2026-11-09T03:00:00.000000Z",
            payload_digest="sha256:" + "1" * 64,
            previous_event_digest=GENESIS_EVENT_DIGEST,
        )
    ]
    for step in range(rng.randrange(0, 12)):
        state = events[-1].to_state
        targets = sorted(ALLOWED_TRANSITIONS[state], key=lambda s: s.value) + [state]
        target = targets[rng.randrange(len(targets))]
        events.append(
            HarnessEventV1.create(
                task_id=task_id,
                sequence=len(events) + 1,
                event_type="TASK_STATE_CHANGED" if target is not state else "RECORDED",
                from_state=state,
                to_state=target,
                occurred_at_utc=f"2026-11-09T03:{step:02d}:00.000000Z",
                payload_digest="sha256:" + format(step, "x") * 64,
                previous_event_digest=events[-1].event_digest,
            )
        )
    return [event.to_canonical() for event in events]


_FIELD_MUTATIONS: tuple[tuple[str, object], ...] = (
    ("sequence", 0),
    ("sequence", True),
    ("sequence", "2"),
    ("sequence", 10**12),
    ("task_id", "bad id"),
    ("task_id", 7),
    ("event_type", ""),
    ("from_state", "ADMITTED"),
    ("from_state", 3),
    ("to_state", "EXECUTING"),
    ("to_state", None),
    ("schema", "omega.oeos.task-machine-sketch-event.v0"),
    ("authority_effect", "Grant"),
    ("occurred_at_utc", "2026-11-09T03:00:00Z"),
    ("occurred_at_utc", "2023-02-29T03:00:00.000000Z"),
    ("occurred_at_utc", "2026-11-09T24:00:00.000000Z"),
    ("payload_digest", "sha256:" + "G" * 64),
    ("previous_event_digest", GENESIS_EVENT_DIGEST),
    ("event_digest", "sha256:" + "f" * 64),
)


def _rehash(event: dict[str, object]) -> dict[str, object]:
    """Recompute an edited event's digest so the edit reaches the chain checks."""
    try:
        return HarnessEventV1.create(
            task_id=event["task_id"],  # type: ignore[arg-type]
            sequence=event["sequence"],  # type: ignore[arg-type]
            event_type=event["event_type"],  # type: ignore[arg-type]
            from_state=None if event["from_state"] is None else TaskStateV1(event["from_state"]),
            to_state=TaskStateV1(event["to_state"]),  # type: ignore[arg-type]
            occurred_at_utc=event["occurred_at_utc"],  # type: ignore[arg-type]
            payload_digest=event["payload_digest"],  # type: ignore[arg-type]
            previous_event_digest=event["previous_event_digest"],  # type: ignore[arg-type]
        ).to_canonical()
    except (TaskInvariantError, ValueError, TypeError, KeyError):
        return event


def _linked(steps: list[tuple[str, TaskStateV1 | None, TaskStateV1]]) -> list[object]:
    """Events with valid digests and links for any (event_type, from, to) steps."""
    events: list[HarnessEventV1] = []
    for kind, source, target in steps:
        events.append(
            HarnessEventV1.create(
                task_id="task-pairs",
                sequence=len(events) + 1,
                event_type=kind,
                from_state=source,
                to_state=target,
                occurred_at_utc="2026-11-09T04:00:00.000000Z",
                payload_digest="sha256:" + "2" * 64,
                previous_event_digest=events[-1].event_digest if events else GENESIS_EVENT_DIGEST,
            )
        )
    return [event.to_canonical() for event in events]


def _path_to(goal: TaskStateV1) -> list[TaskStateV1]:
    """A shortest legal path SUBMITTED -> goal (breadth first, sorted by name)."""
    paths = {TaskStateV1.SUBMITTED: [TaskStateV1.SUBMITTED]}
    frontier = [TaskStateV1.SUBMITTED]
    while frontier:
        nxt = []
        for state in frontier:
            for target in sorted(ALLOWED_TRANSITIONS[state], key=lambda s: s.value):
                if target not in paths:
                    paths[target] = paths[state] + [target]
                    nxt.append(target)
        frontier = nxt
    return paths[goal]


def _pair_cases() -> list[list[object]]:
    """Every (from, to) pair of the eleven states, plus initial-event and link breaks."""
    cases: list[list[object]] = []
    for source in TaskStateV1:
        path = _path_to(source)
        prefix = [("TASK_SUBMITTED", None, TaskStateV1.SUBMITTED)] + [
            ("TASK_STATE_CHANGED", a, b) for a, b in zip(path, path[1:])
        ]
        for target in TaskStateV1:
            cases.append(_linked(prefix + [("TASK_STATE_CHANGED", source, target)]))
        wrong = next(s for s in TaskStateV1 if s is not source)
        cases.append(_linked(prefix + [("TASK_STATE_CHANGED", wrong, source)]))
    cases.append(_linked([("TASK_STATE_CHANGED", None, TaskStateV1.SUBMITTED)]))
    cases.append(_linked([("TASK_SUBMITTED", TaskStateV1.QUEUED, TaskStateV1.SUBMITTED)]))
    cases.append(_linked([("TASK_SUBMITTED", None, TaskStateV1.QUEUED)]))
    return cases


def _cases() -> list[list[object]]:
    rng = random.Random(SEED)
    cases: list[list[object]] = [[], *_pair_cases()]
    for n in range(WALKS):
        chain = _walk(rng, f"task-{n}")
        cases.append(chain)
        i = rng.randrange(len(chain))
        field, value = _FIELD_MUTATIONS[rng.randrange(len(_FIELD_MUTATIONS))]
        bad = copy.deepcopy(chain)
        bad[i][field] = value  # type: ignore[index]
        cases.append(bad)
        rehashed = copy.deepcopy(bad)
        rehashed[i] = _rehash(rehashed[i])  # type: ignore[arg-type]
        cases.append(rehashed)
        if len(chain) > 1:
            cases.append(chain[1:])
            cases.append(chain[:1] + chain[2:])
            swapped = copy.deepcopy(chain)
            j = rng.randrange(1, len(chain))
            swapped[0], swapped[j] = swapped[j], swapped[0]
            cases.append(swapped)
        extra = copy.deepcopy(chain[-1])
        extra["unexpected"] = 1  # type: ignore[index]
        cases.append(chain[:-1] + [extra])
        cases.append(chain[:-1] + ["not an event"])
    return cases


def _python_answer(case: list[object]) -> tuple[str, str]:
    try:
        events = tuple(HarnessEventV1.from_canonical(e) for e in case)  # type: ignore[arg-type]
        return ("OK", verify_event_chain(events).value)
    except TaskInvariantError as exc:
        return (exc.code, exc.message)


def _native_answer(verifier: NativeEventChainVerifier, case: list[object]) -> tuple[str, str]:
    answer = verifier.verify_canonical(case)  # type: ignore[arg-type]
    if "error" in answer:
        return (str(answer["error"]["code"]), str(answer["error"]["message"]))
    return ("OK", str(answer["ok"]["state"]))


CASES = _cases()
# sha256 of the canonical case table; changes only if the generator changes.
CASE_TABLE_SHA256 = hashlib.sha256(
    json.dumps(CASES, sort_keys=True, separators=(",", ":")).encode("utf-8")
).hexdigest()


PINNED_CASE_TABLE_SHA256 = "6a89a5ef3316a058de2c8634fd55e366401c702507242c38cb6ab9da2a047379"


def test_case_table_is_pinned() -> None:
    assert len(CASES) == 1087
    assert CASE_TABLE_SHA256 == PINNED_CASE_TABLE_SHA256


def test_case_table_covers_every_refusal_code() -> None:
    codes = {_python_answer(case)[0] for case in CASES}
    assert {
        "OK",
        "EMPTY_EVENT_CHAIN",
        "INVALID_EVENT",
        "INVALID_EVENT_STATE",
        "SCHEMA_MISMATCH",
        "INVALID_FIELD",
        "INVALID_TIMESTAMP",
        "EVENT_DIGEST_MISMATCH",
        "EVENT_SEQUENCE_MISMATCH",
        "EVENT_CHAIN_BROKEN",
        "INVALID_INITIAL_EVENT",
        "EVENT_STATE_CHAIN_BROKEN",
        "ILLEGAL_TASK_TRANSITION",
    } <= codes, sorted(codes)


@pytest.mark.parametrize("start", range(0, len(CASES), BATCH))
def test_native_verdict_equals_python(start: int) -> None:
    verifier = NativeEventChainVerifier()
    for offset, case in enumerate(CASES[start : start + BATCH]):
        assert _native_answer(verifier, case) == _python_answer(case), (
            f"case {start + offset} differs (table {CASE_TABLE_SHA256})"
        )
