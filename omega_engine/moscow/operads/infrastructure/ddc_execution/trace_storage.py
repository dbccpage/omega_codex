"""Recoverable three-mirror trace custody with explicit issuance and retries.

A published journal is an irrevocable commit decision. Recovery completes it
forward after validating every snapshot and target. This contract covers local
process crashes, not power failure, hostile directory replacement, or unlocked
readers. No method infers a new history from missing evidence.
"""

import copy
import os
from dataclasses import asdict, replace
from pathlib import Path
from typing import Callable

from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.ddc_execution.execution_grant_port import ExecutionGrantPort
from omega_engine.moscow.operads.domain.ddc_execution.execution_run_record import ExecutionRunRecord
from omega_engine.moscow.operads.domain.ddc_execution.evidence_trace_report import EvidenceTraceReport
from omega_engine.moscow.operads.domain.ddc_execution.trace_codec import (
    _check,
    _control,
    _control_report,
    _digest,
    _journal,
    _refusal,
    _report,
    _request,
    _row,
    _skill,
    _uuid,
    bounded_refusal,
    canonical_bytes,
    capacity_available,
    digest,
    journal_bytes,
    legacy_operation_id,
    operation_entry,
    report_dict,
    report_value,
    run_record,
)
from omega_engine.moscow.operads.domain.ddc_execution.trace_contract import (
    CONTROL_LIMIT,
    CONTROL_SCHEMA,
    JOURNAL_LIMIT,
    REPORT_LIMIT,
    TRACE_CONTROL_NAME,
    TRACE_LOCK_NAME,
    TRACE_PENDING_NAME,
    TRACE_REPORT_NAME,
)
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from omega_engine.moscow.operads.domain.ddc_execution.trace_registration import TraceRegistration
from omega_engine.moscow.operads.domain.ddc_execution.trace_registration_port import TraceRegistrationPort
from omega_engine.moscow.operads.domain.ddc_execution.trace_request import TraceRequest
from omega_engine.moscow.operads.domain.ddc_execution.trace_reservation import TraceReservation
from omega_engine.moscow.operads.domain.ddc_execution.trace_status import TraceStatus
from .execution_grant import ExecutionGrant
from .file_trace_registration import FileTraceRegistration
from .trace_files import create_bytes, guard_path, read_bounded, replace_bytes
from .trace_lock import trace_lock

_HOSTS = (".agents", ".claude", ".codex")


class FileTraceStorage:
    def __init__(
        self,
        repo_root: Path,
        *,
        registration: TraceRegistrationPort | None = None,
        timeout_seconds: float = 30.0,
        phase_hook: Callable[[str], None] | None = None,
    ) -> None:
        self.repo_root = repo_root.absolute()
        self.registration = registration or FileTraceRegistration(self.repo_root, timeout_seconds)
        self.timeout_seconds = timeout_seconds
        self.phase_hook = phase_hook

    def _path(self, skill_id: str, host: str = ".agents") -> Path:
        return self.repo_root / host / "skills" / _skill(skill_id) / TRACE_REPORT_NAME

    def _destinations(self, skill_id: str) -> list[Path]:
        return [self._path(skill_id, host) for host in _HOSTS]

    def _sidecar(self, skill_id: str, name: str) -> Path:
        return self._path(skill_id).with_name(name)

    def _phase(self, name: str) -> None:
        if self.phase_hook is not None:
            self.phase_hook(name)

    def _guard(self, skill_id: str) -> None:
        paths = [
            *self._destinations(skill_id),
            *(
                self._sidecar(skill_id, name)
                for name in (TRACE_CONTROL_NAME, TRACE_PENDING_NAME, TRACE_LOCK_NAME)
            ),
        ]
        identities = set()
        for path in paths:
            guard_path(self.repo_root, path)
            if path.exists():
                info = path.stat()
                key = (info.st_dev, info.st_ino)
                _check(
                    key not in identities, "Trace targets alias the same file", "TRACE_PATH_UNSAFE"
                )
                identities.add(key)

    def _locked(self, skill_id: str, action):
        try:
            self._guard(skill_id)
            with trace_lock(
                self.repo_root, self._sidecar(skill_id, TRACE_LOCK_NAME), self.timeout_seconds
            ):
                self._guard(skill_id)
                self._recover_locked(skill_id)
                return Ok(action())
        except TraceError as exc:
            return Err(exc)
        except OSError as exc:
            return Err(TraceError("TRACE_IO_ERROR", str(exc)))

    def _issuance(self, skill_id: str) -> TraceRegistration:
        result = self.registration.read(skill_id)
        if isinstance(result, Err):
            raise result.error
        return result.value

    def _reports(self, skill_id: str) -> list[bytes | None]:
        return [
            read_bounded(self.repo_root, path, REPORT_LIMIT, optional=True)
            for path in self._destinations(skill_id)
        ]

    def _control_bytes(self, skill_id: str, *, optional: bool = False) -> bytes | None:
        return read_bounded(
            self.repo_root,
            self._sidecar(skill_id, TRACE_CONTROL_NAME),
            CONTROL_LIMIT,
            optional=optional,
        )

    def _bind_issuance(self, control: dict, issuance: TraceRegistration) -> None:
        _check(
            all(
                control[name] == getattr(issuance, name)
                for name in ("trace_id", "skill_id", "signature", "source_digest")
            ),
            "Trace control differs from immutable issuance",
            "TRACE_IDENTITY_MISMATCH",
        )

    def _load(self, skill_id: str) -> tuple[bytes | None, bytes, dict, dict | None]:
        issuance = self._issuance(skill_id)
        control_raw = self._control_bytes(skill_id)
        control = _control(control_raw)
        self._bind_issuance(control, issuance)
        reports = self._reports(skill_id)
        _check(
            all(raw == reports[0] for raw in reports),
            "Trace mirrors diverge",
            "TRACE_EVIDENCE_LOST",
        )
        if control["state"] == "NEW":
            _check(
                issuance.mode == "NEW" and reports[0] is None,
                "Invalid NEW provisioning state",
                "TRACE_PROVISIONING_REPAIR",
            )
        else:
            _check(
                issuance.activated,
                "Initialized history has no monotonic activation latch",
                "TRACE_PROVISIONING_REPAIR",
            )
            _check(
                reports[0] is not None,
                "An initialized trace mirror is missing",
                "TRACE_EVIDENCE_LOST",
            )
        report = _control_report(control, reports[0])
        return reports[0], control_raw, control, report

    def _recover_locked(self, skill_id: str) -> bool:
        pending = self._sidecar(skill_id, TRACE_PENDING_NAME)
        raw = read_bounded(self.repo_root, pending, JOURNAL_LIMIT, optional=True)
        if raw is None:
            return False
        decoded = _journal(raw)
        body, _, _, _, new_control_raw = decoded
        _check(body["skill_id"] == skill_id, "Journal belongs to a different skill")
        issuance = self._issuance(skill_id)
        self._bind_issuance(_control(new_control_raw), issuance)
        _check(
            issuance.activated, "Journal identity was never activated", "TRACE_PROVISIONING_REPAIR"
        )
        if body["kind"] in ("INIT", "ADOPT"):
            _check(
                issuance.mode == ("NEW" if body["kind"] == "INIT" else "ADOPT"),
                "Journal issuance mode mismatch",
            )
        try:
            self._complete(skill_id, decoded, recovering=True)
        except OSError as exc:
            raise TraceError(
                "TRACE_COMMIT_PENDING",
                "Commit decision is recorded; recovery completion is pending",
            ) from exc
        return True

    def _validate_observed(self, skill_id: str, decoded: tuple) -> None:
        body, old_report, new_report, old_control, new_control = decoded
        for raw in self._reports(skill_id):
            if raw is None:
                _check(
                    body["kind"] == "INIT" and old_report is None,
                    "Missing report outside initialization",
                    "TRACE_EVIDENCE_LOST",
                )
            _check(
                raw == old_report or raw == new_report,
                "Report bytes differ from both journal snapshots",
                "TRACE_RECOVERY_CONFLICT",
            )
        current_control = self._control_bytes(skill_id, optional=True)
        if current_control is None:
            _check(
                body["kind"] == "ADOPT" and old_control is None,
                "Missing control outside adoption",
                "TRACE_EVIDENCE_LOST",
            )
        _check(
            current_control == old_control or current_control == new_control,
            "Control bytes differ from both journal snapshots",
            "TRACE_RECOVERY_CONFLICT",
        )

    def _complete(self, skill_id: str, decoded: tuple, *, recovering: bool) -> None:
        self._validate_observed(skill_id, decoded)
        _, _, new_report, _, new_control = decoded
        prefix = "recovery_" if recovering else ""
        for index, path in enumerate(self._destinations(skill_id)):
            if read_bounded(self.repo_root, path, REPORT_LIMIT, optional=True) != new_report:
                replace_bytes(self.repo_root, path, new_report)
            self._phase(f"{prefix}mirror_{index}_replaced")
        control_path = self._sidecar(skill_id, TRACE_CONTROL_NAME)
        if self._control_bytes(skill_id, optional=True) != new_control:
            replace_bytes(self.repo_root, control_path, new_control)
        self._phase(f"{prefix}control_replaced")
        _check(
            all(raw == new_report for raw in self._reports(skill_id))
            and self._control_bytes(skill_id) == new_control,
            "Post-commit verification failed",
            "TRACE_COMMIT_PENDING",
        )
        pending = self._sidecar(skill_id, TRACE_PENDING_NAME)
        guard_path(self.repo_root, pending)
        pending.unlink()
        self._phase(f"{prefix}journal_removed")

    def _commit(
        self,
        skill_id: str,
        kind: str,
        old_report: bytes | None,
        new_report: bytes,
        old_control: bytes | None,
        new_control: dict,
        operation_id: str | None = None,
        request_digest: str | None = None,
    ) -> None:
        raw = journal_bytes(
            kind,
            old_report,
            new_report,
            old_control,
            canonical_bytes(new_control),
            operation_id,
            request_digest,
        )
        decoded = _journal(raw)
        self._validate_observed(skill_id, decoded)
        _check(
            all(item == old_report for item in self._reports(skill_id))
            and self._control_bytes(skill_id, optional=True) == old_control,
            "State changed before publication",
            "TRACE_RECOVERY_CONFLICT",
        )
        pending = self._sidecar(skill_id, TRACE_PENDING_NAME)
        _check(
            read_bounded(self.repo_root, pending, JOURNAL_LIMIT, optional=True) is None,
            "Pending transaction must be recovered first",
        )
        self._phase("before_journal_publish")
        decided = False
        try:
            replace_bytes(self.repo_root, pending, raw)
            decided = True
            self._phase("journal_published")
            self._complete(skill_id, decoded, recovering=False)
            self._phase("ack")
        except (OSError, TraceError) as exc:
            if decided:
                raise TraceError(
                    "TRACE_COMMIT_PENDING",
                    "Commit decision is recorded; consult status or recover before proceeding",
                ) from exc
            try:
                published = (
                    read_bounded(self.repo_root, pending, JOURNAL_LIMIT, optional=True) == raw
                )
            except (OSError, TraceError):
                raise TraceError(
                    "TRACE_COMMIT_PENDING",
                    "Journal publication could not be resolved; consult status or recover",
                ) from exc
            if published:
                raise TraceError(
                    "TRACE_COMMIT_PENDING",
                    "Commit decision is recorded; consult status or recover before proceeding",
                ) from exc
            raise

    def register_trace(
        self, skill_id: str, signature: str, source_digest: str
    ) -> Result[str, TraceError]:
        def register():
            _check(
                all(raw is None for raw in self._reports(skill_id))
                and self._control_bytes(skill_id, optional=True) is None,
                "Existing history/control requires adoption or repair",
                "TRACE_PROVISIONING_REPAIR",
            )
            issued = self.registration.issue(skill_id, signature, source_digest, "NEW")
            if isinstance(issued, Err):
                raise issued.error
            record = issued.value
            control = {
                "schema": CONTROL_SCHEMA,
                "trace_id": record.trace_id,
                "skill_id": skill_id,
                "signature": signature,
                "source_digest": source_digest,
                "state": "NEW",
                "report_digest": None,
                "operations": {},
            }
            create_bytes(
                self.repo_root,
                self._sidecar(skill_id, TRACE_CONTROL_NAME),
                canonical_bytes(control),
            )
            self._phase("provisioned")
            return record.trace_id

        return self._locked(skill_id, register)

    def initialize_trace(self, skill_id: str, trace_id: str) -> Result[TraceStatus, TraceError]:
        def initialize():
            _uuid(trace_id)
            _, old_raw, control, prior = self._load(skill_id)
            _check(
                control["trace_id"] == trace_id, "Wrong trace identity", "TRACE_IDENTITY_MISMATCH"
            )
            if control["state"] == "INITIALIZED":
                return self._status_loaded(control, prior, None)
            activated = self.registration.activate(skill_id, trace_id)
            if isinstance(activated, Err):
                raise activated.error
            report_raw = canonical_bytes(report_dict(skill_id, control["signature"], []))
            new = copy.deepcopy(control)
            new.update(state="INITIALIZED", report_digest=digest(report_raw))
            self._commit(skill_id, "INIT", None, report_raw, old_raw, new)
            return self._status_loaded(new, _report(report_raw), None)

        return self._locked(skill_id, initialize)

    def adopt_trace(
        self, skill_id: str, signature: str, source_digest: str, expected_report_digest: str
    ) -> Result[TraceStatus, TraceError]:
        def adopt():
            _digest(expected_report_digest)
            reports = self._reports(skill_id)
            _check(
                reports[0] is not None
                and all(raw == reports[0] for raw in reports)
                and digest(reports[0]) == expected_report_digest,
                "Adoption requires three equal, digest-pinned reports",
                "TRACE_ADOPTION_REFUSED",
            )
            _check(
                self._control_bytes(skill_id, optional=True) is None,
                "Existing control requires normal recovery or explicit repair",
                "TRACE_ADOPTION_REFUSED",
            )
            report = _report(reports[0], skill_id, signature)
            issued = self.registration.issue(skill_id, signature, source_digest, "ADOPT")
            if isinstance(issued, Err):
                raise issued.error
            registration = issued.value
            activated = self.registration.activate(skill_id, registration.trace_id)
            if isinstance(activated, Err):
                raise activated.error
            operations = {}
            for index, row in enumerate(report["runs"]):
                op_id = legacy_operation_id(registration.trace_id, index, row)
                operations[op_id] = operation_entry(
                    None,
                    digest(canonical_bytes({"legacy_operation_id": op_id})),
                    "LEGACY",
                    run_index=index,
                    run_digest=digest(canonical_bytes(row)),
                    result_report_digest=expected_report_digest,
                )
            control = {
                "schema": CONTROL_SCHEMA,
                "trace_id": registration.trace_id,
                "skill_id": skill_id,
                "signature": signature,
                "source_digest": source_digest,
                "state": "INITIALIZED",
                "report_digest": expected_report_digest,
                "operations": operations,
            }
            self._commit(skill_id, "ADOPT", reports[0], reports[0], None, control)
            return self._status_loaded(control, report, None)

        return self._locked(skill_id, adopt)

    def repair_provisioning(
        self,
        skill_id: str,
        trace_id: str,
        expected_index_digest: str,
        expected_issuance_digest: str | None,
        expected_control_digest: str | None,
        explanation: str,
    ) -> Result[str, TraceError]:
        """Complete interrupted NEW provisioning under explicit byte pins."""

        def repair():
            _uuid(trace_id)
            if expected_control_digest is not None:
                _digest(expected_control_digest)
            _check(
                all(raw is None for raw in self._reports(skill_id)),
                "Any existing history forbids NEW provisioning repair",
                "TRACE_PROVISIONING_REPAIR",
            )
            previous = self._control_bytes(skill_id, optional=True)
            _check(
                (digest(previous) if previous is not None else None) == expected_control_digest,
                "Control changed since review",
                "STALE_TRACE_STATE",
            )
            if previous is not None:
                try:
                    parsed = _control(previous)
                except TraceError:
                    parsed = None
                _check(
                    parsed is None or parsed["state"] == "NEW",
                    "Initialized control is never reset",
                    "TRACE_PROVISIONING_REPAIR",
                )
            repaired = self.registration.repair_issuance(
                skill_id,
                trace_id,
                expected_index_digest,
                expected_issuance_digest,
                previous,
                explanation,
            )
            if isinstance(repaired, Err):
                raise repaired.error
            record = repaired.value
            _check(
                record.mode == "NEW" and not record.activated and record.trace_id == trace_id,
                "Repair returned a different or activated identity",
                "TRACE_PROVISIONING_REPAIR",
            )
            control = {
                "schema": CONTROL_SCHEMA,
                "trace_id": trace_id,
                "skill_id": skill_id,
                "signature": record.signature,
                "source_digest": record.source_digest,
                "state": "NEW",
                "report_digest": None,
                "operations": {},
            }
            encoded = canonical_bytes(control)
            if previous != encoded:
                replace_bytes(self.repo_root, self._sidecar(skill_id, TRACE_CONTROL_NAME), encoded)
            return trace_id

        return self._locked(skill_id, repair)

    def _status_loaded(
        self, control: dict, report: dict | None, operation_id: str | None
    ) -> TraceStatus:
        if operation_id is None:
            return TraceStatus(
                control["state"],
                control["trace_id"],
                None,
                control["report_digest"],
                report=report_value(report) if report else None,
            )
        _uuid(operation_id)
        entry = control["operations"].get(operation_id)
        if entry is None:
            return TraceStatus(
                "NOT_FOUND", control["trace_id"], operation_id, control["report_digest"]
            )
        if entry["state"] == "RESERVED":
            return TraceStatus(
                "OUTCOME_UNKNOWN",
                control["trace_id"],
                operation_id,
                control["report_digest"],
                entry["request_digest"],
            )
        if entry["state"] == "REFUSED":
            refusal = entry["refusal"]
            return TraceStatus(
                "REFUSED",
                control["trace_id"],
                operation_id,
                control["report_digest"],
                entry["request_digest"],
                refusal=TraceError(refusal["code"], refusal["message"]),
            )
        index = entry["run_index"]
        row = report["runs"][index]
        end = (
            max(
                item["run_index"]
                for item in control["operations"].values()
                if item["state"] == "LEGACY"
            )
            + 1
            if entry["state"] == "LEGACY"
            else index + 1
        )
        prefix = report_dict(control["skill_id"], control["signature"], report["runs"][:end])
        return TraceStatus(
            entry["state"],
            control["trace_id"],
            operation_id,
            entry["result_report_digest"],
            entry["request_digest"],
            report_value(prefix),
            run_record(row),
            run_index=index,
            run_digest=entry["run_digest"],
        )

    def status(
        self, skill_id: str, trace_id: str | None = None, operation_id: str | None = None
    ) -> Result[TraceStatus, TraceError]:
        def status():
            _, control_raw, control, report = self._load(skill_id)
            _check(
                trace_id is None or control["trace_id"] == trace_id,
                "Wrong trace identity",
                "TRACE_IDENTITY_MISMATCH",
            )
            return replace(
                self._status_loaded(control, report, operation_id),
                control_digest=digest(control_raw),
            )

        return self._locked(skill_id, status)

    def recover(self, skill_id: str) -> Result[TraceStatus, TraceError]:
        return self.status(skill_id)

    def load_trace(self, skill_id: str) -> Result[EvidenceTraceReport, TraceError]:
        def load():
            _, _, control, report = self._load(skill_id)
            _check(
                control["state"] == "INITIALIZED",
                "Trace has not been initialized",
                "TRACE_UNINITIALIZED",
            )
            return report_value(report)

        return self._locked(skill_id, load)

    def reserve(self, request: TraceRequest) -> Result[TraceReservation, TraceError]:
        def reserve():
            wire = _request(request.to_dict())
            _check(
                type(request.inputs) is tuple
                and all(type(item.content) is bytes for item in request.inputs),
                "Evaluator inputs must be immutable byte snapshots",
            )
            report_raw, control_raw, control, report = self._load(request.skill_id)
            _check(
                control["state"] == "INITIALIZED", "Trace is uninitialized", "TRACE_UNINITIALIZED"
            )
            _check(
                all(wire[k] == control[k] for k in ("trace_id", "skill_id", "signature")),
                "Request/trace identity mismatch",
                "TRACE_IDENTITY_MISMATCH",
            )
            _check(
                wire["evaluator"]["source_digest"] == control["source_digest"],
                "Evaluator source differs from issued skill",
                "TRACE_IDENTITY_MISMATCH",
            )
            request_digest = digest(canonical_bytes(wire))
            existing = control["operations"].get(request.operation_id)
            if existing is not None:
                _check(
                    existing["request_digest"] == request_digest,
                    "Operation ID already binds a different request",
                    "OPERATION_ID_CONFLICT",
                )
                return TraceReservation(self._status_loaded(control, report, request.operation_id))
            _check(
                request.expected_report_digest in (None, digest(report_raw)),
                "Trace snapshot is stale",
                "STALE_TRACE_STATE",
            )
            secret = os.urandom(32)
            new = copy.deepcopy(control)
            new["operations"][request.operation_id] = operation_entry(
                wire, request_digest, "RESERVED", grant_digest=digest(secret)
            )
            _check(
                capacity_available(report_raw, new),
                "Trace capacity is reserved by existing operations",
                "TRACE_CAPACITY",
            )
            self._commit(
                request.skill_id,
                "RESERVE",
                report_raw,
                report_raw,
                control_raw,
                new,
                request.operation_id,
                request_digest,
            )
            grant = ExecutionGrant(request, request_digest, secret)
            return TraceReservation(
                TraceStatus(
                    "RESERVED",
                    request.trace_id,
                    request.operation_id,
                    digest(report_raw),
                    request_digest,
                ),
                grant,
            )

        return self._locked(request.skill_id, reserve)

    def _completion(self, grant: ExecutionGrantPort) -> tuple:
        _check(
            type(grant) is ExecutionGrant,
            "This trace adapter requires its own fresh process grant",
            "EXECUTION_GRANT_INVALID",
        )
        valid = grant.verify_completion()
        if isinstance(valid, Err):
            raise valid.error
        request = grant.request
        report_raw, control_raw, control, report = self._load(request.skill_id)
        entry = control["operations"].get(request.operation_id)
        _check(
            control["trace_id"] == request.trace_id
            and entry is not None
            and entry["request_digest"] == grant.request_digest
            and entry["grant_digest"] == grant.secret_digest,
            "Completion does not own the reservation",
            "EXECUTION_GRANT_INVALID",
        )
        return report_raw, control_raw, control, report, entry

    def append_run(
        self, grant: ExecutionGrantPort, record: ExecutionRunRecord
    ) -> Result[TraceStatus, TraceError]:
        def append():
            old_report, old_raw, control, report, entry = self._completion(grant)
            if entry["state"] != "RESERVED":
                return self._status_loaded(control, report, grant.request.operation_id)
            _check(
                grant.request.expected_report_digest in (None, digest(old_report)),
                "Trace changed during evaluation",
                "STALE_TRACE_STATE",
            )
            row = asdict(record)
            row["source_colours"] = list(row["source_colours"])
            row["inputs"] = list(row["inputs"])
            _row(row, control["skill_id"], control["signature"])
            _check(
                len(row["output"]["path"].encode("utf-8"))
                <= grant.request.evaluator.max_output_path_bytes,
                "Evaluator output exceeds its path bound",
                "EVALUATOR_CONTRACT_VIOLATION",
            )
            _check(
                len(canonical_bytes(row)) <= entry["row_budget"],
                "Evaluator result exceeds its reserved row bound",
                "EVALUATOR_CONTRACT_VIOLATION",
            )
            proposed = report_dict(
                control["skill_id"], control["signature"], [*report["runs"], row]
            )
            new_report = canonical_bytes(proposed)
            new = copy.deepcopy(control)
            new["report_digest"] = digest(new_report)
            new["operations"][grant.request.operation_id].update(
                state="COMMITTED",
                run_index=len(report["runs"]),
                run_digest=digest(canonical_bytes(row)),
                result_report_digest=digest(new_report),
            )
            self._commit(
                control["skill_id"],
                "APPEND",
                old_report,
                new_report,
                old_raw,
                new,
                grant.request.operation_id,
                grant.request_digest,
            )
            return self._status_loaded(new, proposed, grant.request.operation_id)

        return self._locked(grant.request.skill_id, append)

    def record_refusal(
        self, grant: ExecutionGrantPort, error: object
    ) -> Result[TraceStatus, TraceError]:
        def refuse():
            report_raw, old_raw, control, report, entry = self._completion(grant)
            if entry["state"] != "RESERVED":
                return self._status_loaded(control, report, grant.request.operation_id)
            new = copy.deepcopy(control)
            new["operations"][grant.request.operation_id].update(
                state="REFUSED", refusal=_refusal(bounded_refusal(error))
            )
            self._commit(
                control["skill_id"],
                "RECORD_REFUSAL",
                report_raw,
                report_raw,
                old_raw,
                new,
                grant.request.operation_id,
                grant.request_digest,
            )
            return self._status_loaded(new, report, grant.request.operation_id)

        return self._locked(grant.request.skill_id, refuse)

    def close_unknown(
        self,
        skill_id: str,
        trace_id: str,
        operation_id: str,
        request_digest: str,
        expected_control_digest: str,
        explanation: str,
    ) -> Result[TraceStatus, TraceError]:
        """Explicit operator closure releases capacity, without asserting an outcome."""

        def close():
            _uuid(trace_id)
            _uuid(operation_id)
            _digest(request_digest)
            _digest(expected_control_digest)
            _check(
                type(explanation) is str and 1 <= len(explanation.encode("utf-8")) <= 1024,
                "A bounded operator explanation is required",
            )
            report_raw, old_raw, control, report = self._load(skill_id)
            _check(
                control["trace_id"] == trace_id and digest(old_raw) == expected_control_digest,
                "Repair pins differ from current trace",
                "STALE_TRACE_STATE",
            )
            entry = control["operations"].get(operation_id)
            _check(
                entry is not None
                and entry["request_digest"] == request_digest
                and entry["state"] == "RESERVED",
                "Only the pinned unknown reservation can be closed",
                "TRACE_REPAIR_REFUSED",
            )
            error = TraceError(
                "OPERATOR_CLOSED_UNKNOWN",
                "Outcome remains unknown; operator ended the reservation: " + explanation,
            )
            new = copy.deepcopy(control)
            new["operations"][operation_id].update(state="REFUSED", refusal=bounded_refusal(error))
            self._commit(
                skill_id,
                "RECORD_REFUSAL",
                report_raw,
                report_raw,
                old_raw,
                new,
                operation_id,
                request_digest,
            )
            return self._status_loaded(new, report, operation_id)

        return self._locked(skill_id, close)
