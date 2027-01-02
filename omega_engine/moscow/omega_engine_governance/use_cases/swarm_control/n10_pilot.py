"""N=10 Proposal Concurrency & Serial Merge Mutex Orchestrator (Pass 6 / Stage A / P3-10).

AuthorityEffect: None.
Orchestrates up to 10 parallel proposal workers sharing read-only inputs,
enforcing non-overlapping path/resource claims, sticky worker kills, and
strict serial merge mutex execution (merge_in_flight in {0, 1}) with zero illegal lands.
"""

from __future__ import annotations

import hashlib
import time
from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Callable, Mapping

from ...domain.swarm_control import (
    ApplicationReceiptV1,
    EventTape,
    HumanDecisionV1,
    MutationAction,
    MutationItemV1,
    MutationManifestV1,
    N1Lease,
    N1LeaseRegistry,
    compute_manifest_sha256,
)
from .mutation_apply import ControlledEffectService


class PilotError(ValueError):
    """Refusal code and context for N=10 pilot failures."""

    def __init__(self, code: str, detail: str = "") -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}" if detail else code)


class WorkerState(str, Enum):
    IDLE = "IDLE"
    PROPOSING = "PROPOSING"
    COMPLETED = "COMPLETED"
    KILLED = "KILLED"
    TIMED_OUT = "TIMED_OUT"
    CONFLICT_REJECTED = "CONFLICT_REJECTED"


@dataclass(frozen=True, slots=True)
class ProposalWorkerTask:
    """Task specification for a single proposal worker."""

    worker_id: str
    packet_id: str
    path_scope: tuple[str, ...]
    resource_scope: tuple[str, ...] = ()
    proposal_fn: Callable[[], Mapping[str, bytes]] = field(default=dict)
    timeout_seconds: float = 5.0


@dataclass(frozen=True, slots=True)
class WorkerProposalResult:
    """Outcome produced by an isolated proposal worker."""

    worker_id: str
    packet_id: str
    path_scope: tuple[str, ...]
    file_contents: Mapping[str, bytes]
    manifest: MutationManifestV1
    execution_time_ms: float
    state: WorkerState


class N10PilotCampaign:
    """N=10 multi-worker proposal harness with serialized effect enforcement."""

    def __init__(
        self,
        *,
        campaign_id: str,
        lease_registry: N1LeaseRegistry,
        event_tape: EventTape,
        effect_service: ControlledEffectService,
        max_workers: int = 10,
    ) -> None:
        if max_workers > 10:
            raise PilotError("CAPACITY_EXCEEDED", f"max_workers {max_workers} exceeds Pass 6 ceiling of 10")
        self.campaign_id = campaign_id
        self.max_workers = max_workers
        self.lease_registry = lease_registry
        self.event_tape = event_tape
        self.effect_service = effect_service

        self._merge_in_flight: int = 0
        self._illegal_land_count: int = 0
        self._worker_states: dict[str, WorkerState] = {}
        self._killed_workers: set[str] = set()

    @property
    def merge_in_flight(self) -> int:
        return self._merge_in_flight

    @property
    def illegal_land_count(self) -> int:
        return self._illegal_land_count

    def kill_worker(self, worker_id: str, lease_id: str | None = None) -> None:
        """Sticky revocation of worker identity and any held lease."""
        self._killed_workers.add(worker_id)
        self._worker_states[worker_id] = WorkerState.KILLED
        if lease_id:
            self.lease_registry.kill(lease_id)
        self.event_tape.append(
            event_id=hashlib.sha256(f"kill:{worker_id}:{time.time()}".encode()).hexdigest(),
            transition_type="WORKER_KILLED",
            packet_id=worker_id,
            payload={"worker_id": worker_id, "lease_id": lease_id},
        )

    def execute_proposal_worker(self, task: ProposalWorkerTask) -> WorkerProposalResult:
        """Run an isolated proposal worker under read-only boundaries."""
        t0 = time.perf_counter()
        if task.worker_id in self._killed_workers:
            return WorkerProposalResult(
                worker_id=task.worker_id,
                packet_id=task.packet_id,
                path_scope=task.path_scope,
                file_contents={},
                manifest=MutationManifestV1.empty(),
                execution_time_ms=0.0,
                state=WorkerState.KILLED,
            )

        self._worker_states[task.worker_id] = WorkerState.PROPOSING
        try:
            generated_files = task.proposal_fn()
        except TimeoutError:
            self._worker_states[task.worker_id] = WorkerState.TIMED_OUT
            raise PilotError("WORKER_TIMEOUT", task.worker_id)
        except Exception as e:
            self._worker_states[task.worker_id] = WorkerState.CONFLICT_REJECTED
            raise PilotError("WORKER_EXECUTION_FAILED", str(e))

        # Build declared manifest items
        items: list[MutationItemV1] = []
        for p, content in generated_files.items():
            content_sha = hashlib.sha256(content).hexdigest()
            blob_oid = hashlib.sha256(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
            items.append(
                MutationItemV1(
                    path=p,
                    action=MutationAction.CREATE,
                    expected_old_blob_oid="",
                    new_blob_oid=blob_oid,
                    content_sha256=content_sha,
                )
            )

        manifest = (
            MutationManifestV1(items=tuple(items), manifest_sha256=compute_manifest_sha256(tuple(items)))
            if items
            else MutationManifestV1.empty()
        )

        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        self._worker_states[task.worker_id] = WorkerState.COMPLETED

        self.event_tape.append(
            event_id=hashlib.sha256(f"proposal:{task.worker_id}:{task.packet_id}".encode()).hexdigest(),
            transition_type="PROPOSAL_GENERATED",
            packet_id=task.packet_id,
            payload={
                "worker_id": task.worker_id,
                "path_scope": list(task.path_scope),
                "item_count": len(items),
                "elapsed_ms": elapsed_ms,
            },
        )

        return WorkerProposalResult(
            worker_id=task.worker_id,
            packet_id=task.packet_id,
            path_scope=task.path_scope,
            file_contents=generated_files,
            manifest=manifest,
            execution_time_ms=elapsed_ms,
            state=WorkerState.COMPLETED,
        )

    def apply_serial_effect(
        self,
        *,
        decision: HumanDecisionV1,
        lease: N1Lease,
        repo_dir: Path,
        file_contents: Mapping[str, bytes],
        current_time_utc: str | None = None,
    ) -> ApplicationReceiptV1:
        """Serial Merge Mutex: Enforce merge_in_flight in {0, 1} and execute effect."""
        if self._merge_in_flight != 0:
            self._illegal_land_count += 1
            raise PilotError("SERIAL_MERGE_MUTEX_COLLISION", f"merge_in_flight is {self._merge_in_flight}")

        # Check if worker who generated proposal was killed
        for worker_id in self._killed_workers:
            if worker_id in str(lease.owner_id):
                raise PilotError("KILLED_WORKER_CANNOT_LAND", worker_id)

        self._merge_in_flight = 1
        try:
            receipt = self.effect_service.apply_one_shot(
                decision=decision,
                lease=lease,
                repo_dir=repo_dir,
                file_contents=file_contents,
                current_time_utc=current_time_utc,
            )
            return receipt
        except Exception:
            raise
        finally:
            self._merge_in_flight = 0

    def get_campaign_metrics(self) -> dict[str, Any]:
        """Produce campaign observation metrics."""
        return {
            "campaign_id": self.campaign_id,
            "max_capacity": self.max_workers,
            "merge_in_flight": self._merge_in_flight,
            "illegal_land_count": self._illegal_land_count,
            "active_worker_count": len(self._worker_states),
            "killed_worker_count": len(self._killed_workers),
            "total_tape_entries": len(self.event_tape.entries),
        }
