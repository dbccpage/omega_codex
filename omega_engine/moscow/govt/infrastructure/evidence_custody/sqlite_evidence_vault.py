"""SQLite Evidence Vault Store.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from datetime import datetime, timezone

from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.digest_kind import DigestKind
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.sequence_number import SequenceNumber
from omega_engine_governance.domain.shared_kernel.value_objects.temporal import UtcTimestamp
from omega_engine_governance.domain.evidence_custody.evidence_binding import EvidenceBinding
from omega_engine_governance.domain.evidence_custody.evidence_status import EvidenceStatus
from omega_engine_governance.domain.evidence_custody.observation_record import ObservationRecord
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import SqliteGovernanceUnitOfWork


class SqliteEvidenceVault:
    """Persists and retrieves EvidenceBinding aggregate roots using SQLite."""

    def __init__(self, uow: SqliteGovernanceUnitOfWork) -> None:
        self._uow = uow

    def deposit(self, binding: EvidenceBinding) -> None:
        conn = self._uow.connection
        cursor = conn.cursor()
        now_iso = datetime.now(timezone.utc).isoformat()

        first_observation = binding.observations[0] if binding.observations else None
        first_digest = first_observation.digest.value if first_observation else "0" * 64
        digest_algorithm = first_observation.digest.kind.value if first_observation else "sha256"
        observations_json = json.dumps(
            [
                {
                    "digest": observation.digest.value,
                    "digest_kind": observation.digest.kind.value,
                    "id": observation.id.value,
                    "locator": observation.locator,
                    "recorded_at": observation.recorded_at.value,
                }
                for observation in binding.observations
            ],
            sort_keys=True,
        )

        cursor.execute(
            """
            INSERT INTO evidence_records
            (evidence_id, artifact_ref, digest_algorithm, digest_hex, status,
             observations_json, version, created_at)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(evidence_id) DO UPDATE SET
                artifact_ref = excluded.artifact_ref,
                digest_algorithm = excluded.digest_algorithm,
                status = excluded.status,
                digest_hex = excluded.digest_hex,
                observations_json = excluded.observations_json,
                version = excluded.version
            """,
            (
                binding.id.value,
                binding.subject_id.value,
                digest_algorithm,
                first_digest,
                binding.status.value,
                observations_json,
                binding.version.value,
                now_iso,
            ),
        )
        self._uow.register_aggregate(binding)

    def retrieve(self, evidence_id: str) -> EvidenceBinding | None:
        conn = self._uow.connection
        cursor = conn.cursor()
        cursor.execute(
            """
            SELECT evidence_id, artifact_ref, status, observations_json, version
            FROM evidence_records
            WHERE evidence_id = ?
            """,
            (evidence_id,),
        )
        row = cursor.fetchone()
        if not row:
            return None

        binding = EvidenceBinding(
            id=Identifier(row["evidence_id"]),
            version=SequenceNumber(row["version"]),
            subject_id=Identifier(row["artifact_ref"]),
            status=EvidenceStatus(row["status"]),
        )
        for observation in json.loads(row["observations_json"]):
            binding.observations.append(
                ObservationRecord(
                    locator=observation["locator"],
                    digest=Digest.from_str(
                        observation["digest"],
                        DigestKind(observation["digest_kind"]),
                    ),
                    recorded_at=UtcTimestamp(observation["recorded_at"]),
                    obs_id=observation["id"],
                )
            )
        return binding
