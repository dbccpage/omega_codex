"""Create-only issuance and monotonic registration index under OEOP custody.

The cutover is an explicit administrative input, never inferred from missing
reports. An interrupted issuance is held for repair, not automatically reissued.
"""

import uuid
from pathlib import Path
from typing import Mapping
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.ddc_execution.trace_codec import (
    _check,
    _digest,
    _json,
    _keys,
    _signature,
    _skill,
    _text,
    _uuid,
    canonical_bytes,
    digest,
    snapshot,
)
from omega_engine.moscow.operads.domain.ddc_execution.trace_contract import CONTROL_LIMIT, JOURNAL_LIMIT
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from omega_engine.moscow.operads.domain.ddc_execution.trace_registration import TraceRegistration
from .trace_files import create_bytes, guard_path, read_bounded, replace_bytes
from .trace_lock import trace_lock


class FileTraceRegistration:
    def __init__(self, repo_root: Path, timeout_seconds: float = 30.0) -> None:
        self.root = repo_root.absolute()
        self.directory = self.root / "omega_engine_operads" / "registry"
        self.cutover = self.directory / "trace_cutover.json"
        self.index = self.directory / "trace_issuance_index.json"
        self.issuances = self.directory / "trace_issuances"
        self.lock = self.directory / "trace_registration.lock"
        self.timeout = timeout_seconds

    def _run(self, action):
        try:
            with trace_lock(self.root, self.lock, self.timeout):
                return Ok(action())
        except TraceError as exc:
            return Err(exc)
        except OSError as exc:
            return Err(TraceError("TRACE_REGISTRATION_IO", str(exc)))

    def establish_cutover(self, sources: Mapping[str, str]) -> Result[None, TraceError]:
        def establish():
            _check(type(sources) is dict, "Cutover requires an exact source inventory")
            for skill, source in sources.items():
                _skill(skill)
                _digest(source)
            guard_path(self.root, self.cutover)
            guard_path(self.root, self.index)
            _check(
                not self.cutover.exists()
                and not self.index.exists()
                and not self.issuances.exists(),
                "Cutover already exists or was interrupted; explicit repair is required",
                "TRACE_PROVISIONING_REPAIR",
            )
            raw = canonical_bytes({"schema": 1, "skills": dict(sources)})
            _check(len(raw) <= CONTROL_LIMIT, "Cutover exceeds capacity", "TRACE_CAPACITY")
            self.issuances.mkdir()
            create_bytes(self.root, self.cutover, raw)
            create_bytes(
                self.root,
                self.index,
                canonical_bytes(
                    {"schema": 1, "cutover_digest": digest(raw), "entries": {}, "activated": []}
                ),
            )

        return self._run(establish)

    def _record(self, value: object) -> dict:
        record = _keys(
            value,
            {"schema", "trace_id", "skill_id", "signature", "source_digest", "mode"},
            "issuance",
        )
        _check(type(record["schema"]) is int and record["schema"] == 1, "Invalid issuance schema")
        _uuid(record["trace_id"])
        _skill(record["skill_id"])
        _signature(record["signature"])
        _digest(record["source_digest"])
        _check(record["mode"] in ("NEW", "ADOPT"), "Invalid issuance mode")
        return record

    def _inventory(self) -> tuple[dict, dict]:
        raw = read_bounded(self.root, self.cutover, CONTROL_LIMIT)
        cutover = _keys(_json(raw, CONTROL_LIMIT), {"schema", "skills"}, "cutover")
        _check(
            type(cutover["schema"]) is int
            and cutover["schema"] == 1
            and type(cutover["skills"]) is dict
            and canonical_bytes(cutover) == raw,
            "Invalid cutover",
        )
        for skill, source in cutover["skills"].items():
            _skill(skill)
            _digest(source)
        index_raw = read_bounded(self.root, self.index, CONTROL_LIMIT)
        index = _keys(
            _json(index_raw, CONTROL_LIMIT),
            {"schema", "cutover_digest", "entries", "activated"},
            "issuance index",
        )
        _check(
            type(index["schema"]) is int
            and index["schema"] == 1
            and index["cutover_digest"] == digest(raw)
            and type(index["entries"]) is dict
            and canonical_bytes(index) == index_raw,
            "Invalid issuance index",
        )
        ids = set()
        for skill, record in index["entries"].items():
            self._record(record)
            _check(
                skill == record["skill_id"] and record["trace_id"] not in ids,
                "Duplicate or mismatched issuance identity",
            )
            ids.add(record["trace_id"])
            if record["mode"] == "NEW":
                _check(skill not in cutover["skills"], "Legacy skill was registered as NEW")
            else:
                _check(
                    cutover["skills"].get(skill) == record["source_digest"],
                    "Adoption differs from cutover source",
                )
        _check(
            type(index["activated"]) is list
            and all(type(item) is str and item in ids for item in index["activated"])
            and len(set(index["activated"])) == len(index["activated"]),
            "Invalid monotonic activation latch",
        )
        guard_path(self.root, self.issuances / "__directory_check__")
        return cutover, index

    def issue(
        self, skill_id: str, signature: str, source_digest: str, mode: str
    ) -> Result[TraceRegistration, TraceError]:
        def issue_once():
            _skill(skill_id)
            _signature(signature)
            _digest(source_digest)
            _check(mode in ("NEW", "ADOPT"), "Invalid issuance mode")
            cutover, index = self._inventory()
            _check(
                skill_id not in index["entries"],
                "This skill has already consumed issuance eligibility; explicit repair is required",
                "TRACE_PROVISIONING_REPAIR",
            )
            if mode == "NEW":
                _check(
                    skill_id not in cutover["skills"],
                    "Pre-existing skills require adoption or repair",
                    "TRACE_LEGACY_REQUIRES_ADOPTION",
                )
            else:
                _check(
                    cutover["skills"].get(skill_id) == source_digest,
                    "Adoption requires the cutover source binding",
                    "TRACE_ADOPTION_REFUSED",
                )
            destination = self.issuances / f"{skill_id}.json"
            _check(
                read_bounded(self.root, destination, CONTROL_LIMIT, optional=True) is None,
                "Unindexed issuance requires repair",
                "TRACE_PROVISIONING_REPAIR",
            )
            used = {entry["trace_id"] for entry in index["entries"].values()}
            trace_id = str(uuid.uuid4())
            while trace_id in used:
                trace_id = str(uuid.uuid4())
            record = TraceRegistration(1, trace_id, skill_id, signature, source_digest, mode)
            index["entries"][skill_id] = record.to_dict()
            encoded = canonical_bytes(index)
            _check(
                len(encoded) <= CONTROL_LIMIT, "Issuance index capacity reached", "TRACE_CAPACITY"
            )
            # Burning eligibility first makes a crash fail closed, including loss
            # of the later per-skill issuance/control files.
            replace_bytes(self.root, self.index, encoded)
            create_bytes(self.root, destination, canonical_bytes(record.to_dict()))
            return record

        return self._run(issue_once)

    def read(self, skill_id: str) -> Result[TraceRegistration, TraceError]:
        def read_once():
            _skill(skill_id)
            _, index = self._inventory()
            _check(
                skill_id in index["entries"], "Trace has no issuance record", "TRACE_NOT_REGISTERED"
            )
            expected = index["entries"][skill_id]
            raw = read_bounded(self.root, self.issuances / f"{skill_id}.json", CONTROL_LIMIT)
            _check(
                raw == canonical_bytes(expected),
                "Issuance is missing, torn, or differs from monotonic index",
                "TRACE_PROVISIONING_REPAIR",
            )
            return TraceRegistration(
                **expected, activated=expected["trace_id"] in index["activated"]
            )

        return self._run(read_once)

    def activate(self, skill_id: str, trace_id: str) -> Result[None, TraceError]:
        def burn_activation():
            _skill(skill_id)
            _uuid(trace_id)
            _, index = self._inventory()
            record = index["entries"].get(skill_id)
            _check(
                record is not None and record["trace_id"] == trace_id,
                "Activation differs from issuance",
                "TRACE_IDENTITY_MISMATCH",
            )
            raw = read_bounded(self.root, self.issuances / f"{skill_id}.json", CONTROL_LIMIT)
            _check(
                raw == canonical_bytes(record),
                "Activation requires an intact issuance",
                "TRACE_PROVISIONING_REPAIR",
            )
            if trace_id not in index["activated"]:
                index["activated"].append(trace_id)
                encoded = canonical_bytes(index)
                _check(
                    len(encoded) <= CONTROL_LIMIT,
                    "Activation index capacity reached",
                    "TRACE_CAPACITY",
                )
                replace_bytes(self.root, self.index, encoded)

        return self._run(burn_activation)

    def repair_issuance(
        self,
        skill_id: str,
        trace_id: str,
        expected_index_digest: str,
        expected_issuance_digest: str | None,
        previous_control: bytes | None,
        explanation: str,
    ) -> Result[TraceRegistration, TraceError]:
        """Restore the same unactivated identity; archive the exact damaged bytes."""

        def repair():
            _skill(skill_id)
            _uuid(trace_id)
            _digest(expected_index_digest)
            if expected_issuance_digest is not None:
                _digest(expected_issuance_digest)
            _text(explanation, "repair explanation", 1024)
            _check(
                previous_control is None
                or type(previous_control) is bytes
                and len(previous_control) <= CONTROL_LIMIT,
                "Invalid provisioning snapshot",
            )
            _, index = self._inventory()
            _check(
                digest(canonical_bytes(index)) == expected_index_digest,
                "Issuance index changed since review",
                "STALE_TRACE_STATE",
            )
            record = index["entries"].get(skill_id)
            _check(
                record is not None
                and record["trace_id"] == trace_id
                and record["mode"] == "NEW"
                and trace_id not in index["activated"],
                "Only an unactivated NEW identity can be repaired; initialized history is never reset",
                "TRACE_PROVISIONING_REPAIR",
            )
            destination = self.issuances / f"{skill_id}.json"
            previous = read_bounded(self.root, destination, CONTROL_LIMIT, optional=True)
            _check(
                (digest(previous) if previous is not None else None) == expected_issuance_digest,
                "Issuance bytes changed since review",
                "STALE_TRACE_STATE",
            )
            receipt = canonical_bytes(
                {
                    "schema": 1,
                    "kind": "REPAIR_NEW_PROVISIONING",
                    "skill_id": skill_id,
                    "trace_id": trace_id,
                    "index_digest": expected_index_digest,
                    "previous_issuance": snapshot(previous),
                    "previous_control": snapshot(previous_control),
                    "explanation": explanation,
                }
            )
            _check(
                len(receipt) <= JOURNAL_LIMIT,
                "Provisioning repair receipt exceeds capacity",
                "TRACE_CAPACITY",
            )
            receipt_path = self.issuances / f"{skill_id}.repair.{digest(receipt)[7:]}.json"
            existing = read_bounded(self.root, receipt_path, JOURNAL_LIMIT, optional=True)
            if existing is None:
                create_bytes(self.root, receipt_path, receipt)
            else:
                _check(
                    existing == receipt,
                    "Interrupted repair receipt requires explicit repair",
                    "TRACE_PROVISIONING_REPAIR",
                )
            expected = canonical_bytes(record)
            if previous != expected:
                replace_bytes(self.root, destination, expected)
            return TraceRegistration(**record)

        return self._run(repair)
