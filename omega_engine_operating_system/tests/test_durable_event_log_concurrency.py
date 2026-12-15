"""Multi-process concurrent event logging stress test against DurableEventLogV1.

Simulates simultaneous forge mutations across multiple concurrent OS processes
to verify file-lock contention detection and recovery behavior under Windows
and POSIX environments.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import multiprocessing as mp
import os
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

import pytest

from omega_engine_operating_system.adapters.prompt_civ.event_log import (
    DurableEventLogV1,
    EventIdentityConflictError,
    PromptCivEventV1,
)
from omega_engine_operating_system.adapters.prompt_civ.forge import (
    PromptMutationEngineV1,
)
from omega_engine_operating_system.adapters.prompt_civ.record import (
    ProtectedSpanV1,
)


def _worker_process_routine(
    worker_id: int,
    log_file_path: str,
    iterations: int,
    result_queue: mp.Queue,  # type: ignore[type-arg]
) -> None:
    """Worker process routine executing simultaneous forge mutations and concurrent logging."""
    try:
        log_file = Path(log_file_path)
        log = DurableEventLogV1(log_file=log_file, lock_timeout=30.0, lock_poll_interval=0.005)
        forge = PromptMutationEngineV1()

        base_prompt = (
            b"SYSTEM_FRAMING_BLOCK_PROTECTED_SPAN_0000000000000000"  # [0, 50)
            b"CLAIM_HYGIENE_BLOCK_PROTECTED_SPAN_11111111111111111"  # [50, 100)
            b"MUTABLE_USER_INSTRUCTION_REGION_2222222222222222222"  # [100, 150)
        )
        protected_spans = [
            ProtectedSpanV1(name="system_framing", start_byte=0, end_byte=50),
            ProtectedSpanV1(name="claim_hygiene", start_byte=50, end_byte=100),
        ]

        refused_count = 0
        applied_count = 0
        events_appended = 0

        for i in range(iterations):
            # 1. Forge Mutation Refused: attempt unauthorized edit inside protected span [10, 30)
            try:
                forge.apply_mutation(
                    original_bytes=base_prompt,
                    protected_spans=protected_spans,
                    edit_start_byte=10,
                    edit_end_byte=30,
                    replacement_bytes=b"UNAUTHORIZED_EDIT",
                )
                raise AssertionError("Expected PermissionError was not raised by forge!")
            except PermissionError as e:
                assert "PROTECTED_SPAN_MUTATION_REFUSED" in str(e)
                refused_count += 1

            refused_event = PromptCivEventV1(
                producer_id=f"worker_{worker_id}",
                event_kind="ForgeMutationRefused",
                run_id=f"run_w{worker_id}",
                occurrence_id=f"occ_refused_{i}",
                semantic_subject="system_framing",
                producer_ordinal=i * 2,
                payload={
                    "worker_id": worker_id,
                    "iteration": i,
                    "decision": "REFUSED",
                    "attempted_span": "system_framing",
                },
            )
            log.append_event(refused_event)
            events_appended += 1

            # 2. Forge Mutation Applied: attempt authorized edit in mutable region [110, 130)
            replacement = f"_W{worker_id}_MUT_{i}_".encode("utf-8")
            mutated_bytes = forge.apply_mutation(
                original_bytes=base_prompt,
                protected_spans=protected_spans,
                edit_start_byte=110,
                edit_end_byte=110 + len(replacement),
                replacement_bytes=replacement,
            )
            applied_count += 1
            mutated_sha = hashlib.sha256(mutated_bytes).hexdigest()

            applied_event = PromptCivEventV1(
                producer_id=f"worker_{worker_id}",
                event_kind="ForgeMutationApplied",
                run_id=f"run_w{worker_id}",
                occurrence_id=f"occ_applied_{i}",
                semantic_subject=f"genome_mut_{worker_id}_{i}",
                producer_ordinal=i * 2 + 1,
                payload={
                    "worker_id": worker_id,
                    "iteration": i,
                    "decision": "APPLIED",
                    "mutated_sha256": mutated_sha,
                },
            )
            log.append_event(applied_event)
            events_appended += 1

            # 3. Idempotent Replay: re-append applied event
            log.append_event(applied_event)

        result_queue.put(
            {
                "worker_id": worker_id,
                "status": "SUCCESS",
                "events_appended": events_appended,
                "refused_count": refused_count,
                "applied_count": applied_count,
                "contention_count": log.lock_contention_count,
                "acquisition_count": log.lock_acquisition_count,
            }
        )
    except Exception as exc:
        result_queue.put(
            {
                "worker_id": worker_id,
                "status": "ERROR",
                "error": f"{type(exc).__name__}: {str(exc)}",
            }
        )


def run_stress_test(
    num_workers: int = 4, iterations_per_worker: int = 25, log_dir: Path | None = None
) -> Dict[str, Any]:
    """Execute the multi-process stress test and return verification statistics."""
    if log_dir is None:
        temp_dir = tempfile.TemporaryDirectory()
        target_dir = Path(temp_dir.name)
    else:
        temp_dir = None
        target_dir = log_dir

    log_file = target_dir / "stress_event_log.jsonl"
    ctx = mp.get_context("spawn")
    result_queue: mp.Queue = ctx.Queue()  # type: ignore[type-arg]

    start_time = time.monotonic()
    workers: List[mp.Process] = []

    for w_id in range(num_workers):
        p = ctx.Process(
            target=_worker_process_routine,
            args=(w_id, str(log_file), iterations_per_worker, result_queue),
        )
        workers.append(p)

    for p in workers:
        p.start()

    for p in workers:
        p.join(timeout=60.0)
        assert not p.is_alive(), f"Worker process {p.pid} timed out"
        assert p.exitcode == 0, f"Worker process {p.pid} failed with exit code {p.exitcode}"

    elapsed_time = time.monotonic() - start_time

    worker_results: List[Dict[str, Any]] = []
    while not result_queue.empty():
        worker_results.append(result_queue.get())

    assert len(worker_results) == num_workers, "All worker results must be collected"
    for r in worker_results:
        assert r["status"] == "SUCCESS", f"Worker {r.get('worker_id')} failed: {r.get('error')}"

    total_events_written = sum(r["events_appended"] for r in worker_results)
    total_contentions = sum(r["contention_count"] for r in worker_results)
    total_acquisitions = sum(r["acquisition_count"] for r in worker_results)
    total_refused_mutations = sum(r["refused_count"] for r in worker_results)
    total_applied_mutations = sum(r["applied_count"] for r in worker_results)

    expected_events = num_workers * iterations_per_worker * 2
    assert total_events_written == expected_events

    # Verify on-disk file integrity
    assert log_file.exists(), "Event log file must exist on disk"
    disk_lines = [
        line.strip()
        for line in log_file.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    assert len(disk_lines) == expected_events, (
        f"Disk line count ({len(disk_lines)}) must match expected count ({expected_events})"
    )

    # Verify every JSON line is uncorrupted
    all_event_ids = set()
    for idx, raw_line in enumerate(disk_lines):
        record = json.loads(raw_line)
        evt_id = record["event_id"]
        assert evt_id not in all_event_ids, f"Duplicate event ID on disk: {evt_id} at line {idx}"
        all_event_ids.add(evt_id)
        assert record["event_kind"] in {"ForgeMutationRefused", "ForgeMutationApplied"}

    # Fresh DurableEventLogV1 instance verification
    fresh_log = DurableEventLogV1(log_file=log_file)
    assert fresh_log.event_count() == expected_events, (
        f"Fresh log count ({fresh_log.event_count()}) must equal expected ({expected_events})"
    )

    # Sample retrieval check
    for evt_id in list(all_event_ids)[:10]:
        evt = fresh_log.get_event(evt_id)
        assert evt.event_id == evt_id

    # Verify conflict detection across fresh instance
    conflict_event = PromptCivEventV1(
        producer_id="worker_0",
        event_kind="ForgeMutationRefused",
        run_id="run_w0",
        occurrence_id="occ_refused_0",
        semantic_subject="system_framing",
        producer_ordinal=0,
        payload={"tampered_key": "tampered_value"},  # Conflicting payload!
    )
    first_evt_id = next(iter(all_event_ids))
    conflict_event.event_id = first_evt_id

    with pytest.raises(EventIdentityConflictError, match="EVENT_IDENTITY_CONFLICT"):
        fresh_log.append_event(conflict_event)

    stats = {
        "num_workers": num_workers,
        "iterations_per_worker": iterations_per_worker,
        "expected_events": expected_events,
        "disk_line_count": len(disk_lines),
        "total_contentions": total_contentions,
        "total_acquisitions": total_acquisitions,
        "total_refused_mutations": total_refused_mutations,
        "total_applied_mutations": total_applied_mutations,
        "elapsed_seconds": elapsed_time,
        "log_file_size_bytes": log_file.stat().st_size,
    }

    if temp_dir is not None:
        temp_dir.cleanup()

    return stats


def test_durable_event_log_multi_process_concurrency_and_forge(tmp_path: Path) -> None:
    """Stress test executing 4 concurrent processes appending 200 events with forge mutations."""
    stats = run_stress_test(num_workers=4, iterations_per_worker=25, log_dir=tmp_path)
    assert stats["disk_line_count"] == 200
    assert stats["total_refused_mutations"] == 100
    assert stats["total_applied_mutations"] == 100
    assert stats["total_acquisitions"] >= 200
    # Verify that file lock contention occurred and all contending processes recovered
    assert stats["total_contentions"] > 0, (
        f"Expected lock contentions > 0 under concurrent load, got {stats['total_contentions']}"
    )


if __name__ == "__main__":
    print("Executing standalone multi-process concurrent event logging stress test...")
    results = run_stress_test(num_workers=4, iterations_per_worker=25)
    print("\n=== Stress Test Results ===")
    print(f"Workers:                {results['num_workers']}")
    print(f"Iterations per worker:  {results['iterations_per_worker']}")
    print(f"Total events verified:  {results['disk_line_count']} / {results['expected_events']}")
    print(f"Refused mutations:      {results['total_refused_mutations']}")
    print(f"Applied mutations:      {results['total_applied_mutations']}")
    print(f"Lock acquisitions:      {results['total_acquisitions']}")
    print(f"Lock contentions:       {results['total_contentions']}")
    print(f"Elapsed time:           {results['elapsed_seconds']:.2f}s")
    print(f"Throughput:             {results['disk_line_count'] / results['elapsed_seconds']:.1f} events/s")
    print("File lock contention and recovery behavior verified successfully!")
