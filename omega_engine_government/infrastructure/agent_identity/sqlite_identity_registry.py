"""SQLite Agent Identity Registry Store.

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
from omega_engine_governance.domain.agent_identity.agent_lineage import AgentLineage
from omega_engine_governance.domain.agent_identity.capability_token import CapabilityToken
from omega_engine_governance.domain.agent_identity.identity_status import IdentityStatus
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import SqliteGovernanceUnitOfWork


class SqliteIdentityRegistry:
    """Persists and retrieves AgentLineage aggregate roots using SQLite."""

    def __init__(self, uow: SqliteGovernanceUnitOfWork) -> None:
        self._uow = uow

    def register(self, agent: AgentLineage) -> None:
        conn = self._uow.connection
        cursor = conn.cursor()
        now_iso = datetime.now(timezone.utc).isoformat()

        capabilities_list = [
            {
                "id": cap.id.value,
                "name": cap.capability_name,
                "expires_at": cap.expires_at.value if cap.expires_at else None,
                "authority_effect": cap.authority_effect,
            }
            for cap in agent.capabilities
        ]
        capabilities_json = json.dumps(capabilities_list, sort_keys=True)
        code_hash = agent.code_hash

        cursor.execute(
            """
            INSERT INTO agent_identities
            (agent_id, persona_name, status, ceiling_level, code_hash, code_hash_kind,
             capabilities_json, version, updated_at)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(agent_id) DO UPDATE SET
                persona_name = excluded.persona_name,
                status = excluded.status,
                ceiling_level = excluded.ceiling_level,
                code_hash = excluded.code_hash,
                code_hash_kind = excluded.code_hash_kind,
                capabilities_json = excluded.capabilities_json,
                version = excluded.version,
                updated_at = excluded.updated_at
            """,
            (
                agent.id.value,
                agent.agent_name,
                agent.status.value,
                "",
                code_hash.value if code_hash else None,
                code_hash.kind.value if code_hash else None,
                capabilities_json,
                agent.version.value,
                now_iso,
            ),
        )
        self._uow.register_aggregate(agent)

    def get(self, agent_id: str) -> AgentLineage | None:
        conn = self._uow.connection
        cursor = conn.cursor()
        cursor.execute(
            """
            SELECT agent_id, persona_name, status, code_hash, code_hash_kind,
                   capabilities_json, version
            FROM agent_identities
            WHERE agent_id = ?
            """,
            (agent_id,),
        )
        row = cursor.fetchone()
        if not row:
            return None

        caps_raw = json.loads(row["capabilities_json"])
        capabilities: list[CapabilityToken] = []
        for c in caps_raw:
            exp_ts = UtcTimestamp(c["expires_at"]) if c["expires_at"] else UtcTimestamp.now()
            token = CapabilityToken(
                token_id=c["id"],
                capability_name=c["name"],
                expires_at=exp_ts,
                authority_effect=c.get("authority_effect", "None"),
            )
            capabilities.append(token)

        code_hash = None
        if row["code_hash"]:
            code_hash = Digest.from_str(
                row["code_hash"], DigestKind(row["code_hash_kind"])
            )

        agent = AgentLineage(
            id=Identifier(row["agent_id"]),
            version=SequenceNumber(row["version"]),
            agent_name=row["persona_name"],
            code_hash=code_hash,
            status=IdentityStatus(row["status"]),
            capabilities=capabilities,
        )
        return agent
