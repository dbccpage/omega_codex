"""PostgreSQL implementation of Codex Studio schema audit and KWIK/KWIO read ports."""

from __future__ import annotations

from dataclasses import dataclass

from sqlalchemy import Engine, text
from sqlalchemy.exc import SQLAlchemyError
from sqlalchemy.orm import Session, sessionmaker

from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.models import (
    KwikNodeView,
    KwioNodeDeficit,
    ReadinessColor,
    SchemaInvariantReport,
    StageRollupRow,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import (
    Err,
    Ok,
    Refusal,
    Result,
    StudioErrorCode,
)


@dataclass(frozen=True, slots=True)
class PostgresStudioRepository:
    """Adapter implementing StudioSchemaAuditPort and StudioReadWritePort over PostgreSQL."""

    engine: Engine
    session_factory: sessionmaker[Session]
    schema_name: str = "codex_studio"

    def audit_schema_invariants(self) -> Result[SchemaInvariantReport, Refusal]:
        """Inspect information_schema and pg_catalog for 6NF, zero-NULL, and zero-trigger rules."""
        try:
            with self.engine.connect() as conn:
                nullable_base_cols = int(
                    conn.execute(
                        text(
                            """
                            SELECT COUNT(*)
                            FROM information_schema.columns c
                            JOIN information_schema.tables t
                              ON t.table_schema = c.table_schema
                             AND t.table_name = c.table_name
                            WHERE c.table_schema = :schema
                              AND t.table_type = 'BASE TABLE'
                              AND c.is_nullable = 'YES'
                            """
                        ),
                        {"schema": self.schema_name},
                    ).scalar_one()
                )
                array_cols = int(
                    conn.execute(
                        text(
                            """
                            SELECT COUNT(*)
                            FROM information_schema.columns c
                            JOIN information_schema.tables t
                              ON t.table_schema = c.table_schema
                             AND t.table_name = c.table_name
                            WHERE c.table_schema = :schema
                              AND t.table_type = 'BASE TABLE'
                              AND c.data_type = 'ARRAY'
                            """
                        ),
                        {"schema": self.schema_name},
                    ).scalar_one()
                )
                trigger_count = int(
                    conn.execute(
                        text(
                            """
                            SELECT COUNT(*)
                            FROM information_schema.triggers
                            WHERE trigger_schema = :schema
                               OR event_object_schema = :schema
                            """
                        ),
                        {"schema": self.schema_name},
                    ).scalar_one()
                )
                base_table_count = int(
                    conn.execute(
                        text(
                            """
                            SELECT COUNT(*)
                            FROM information_schema.tables
                            WHERE table_schema = :schema
                              AND table_type = 'BASE TABLE'
                            """
                        ),
                        {"schema": self.schema_name},
                    ).scalar_one()
                )
                view_count = int(
                    conn.execute(
                        text(
                            """
                            SELECT COUNT(*)
                            FROM information_schema.views
                            WHERE table_schema = :schema
                            """
                        ),
                        {"schema": self.schema_name},
                    ).scalar_one()
                )
                partition_count = int(
                    conn.execute(
                        text(
                            """
                            SELECT COUNT(*)
                            FROM pg_inherits i
                            JOIN pg_class parent ON parent.oid = i.inhparent
                            JOIN pg_namespace ns ON ns.oid = parent.relnamespace
                            WHERE ns.nspname = :schema
                              AND parent.relname = 'receipt'
                            """
                        ),
                        {"schema": self.schema_name},
                    ).scalar_one()
                )
        except SQLAlchemyError as exc:
            return Err(
                Refusal(
                    StudioErrorCode.PERSISTENCE_ERROR,
                    f"Schema audit query failed: {exc}",
                    subject=self.schema_name,
                )
            )

        violations: list[str] = []
        if nullable_base_cols != 0:
            violations.append(f"Found {nullable_base_cols} nullable base columns")
        if array_cols != 0:
            violations.append(f"Found {array_cols} ARRAY columns")
        if trigger_count != 0:
            violations.append(f"Found {trigger_count} triggers")

        return Ok(
            SchemaInvariantReport(
                schema_name=self.schema_name,
                nullable_base_column_count=nullable_base_cols,
                array_column_count=array_cols,
                trigger_count=trigger_count,
                base_table_count=base_table_count,
                view_count=view_count,
                partition_count=partition_count,
                passed=not violations,
                violations=tuple(violations),
            )
        )

    def list_kwik_nodes(self) -> Result[tuple[KwikNodeView, ...], Refusal]:
        """Read current Know-What-Is-Known rows."""
        try:
            with self.session_factory() as session:
                rows = session.execute(
                    text(
                        """
                        SELECT dag_id, stage_key, bucket_code, readiness_color,
                               statement, proof_anchor_count,
                               fresh_receipt_count, stale_receipt_count
                        FROM codex_studio.v_kwik_node_knowledge
                        ORDER BY dag_id ASC
                        """
                    )
                ).all()
        except SQLAlchemyError as exc:
            return Err(Refusal(StudioErrorCode.PERSISTENCE_ERROR, f"KWIK query failed: {exc}"))

        return Ok(
            tuple(
                KwikNodeView(
                    dag_id=str(r.dag_id),
                    stage_key=str(r.stage_key),
                    bucket_code=str(r.bucket_code),
                    readiness_color=ReadinessColor(str(r.readiness_color)),
                    statement=str(r.statement),
                    proof_anchor_count=int(r.proof_anchor_count),
                    fresh_receipt_count=int(r.fresh_receipt_count),
                    stale_receipt_count=int(r.stale_receipt_count),
                )
                for r in rows
            )
        )

    def list_kwio_deficits(self) -> Result[tuple[KwioNodeDeficit, ...], Refusal]:
        """Read prioritized Know-What-Is-Owed gap queue."""
        try:
            with self.session_factory() as session:
                rows = session.execute(
                    text(
                        """
                        SELECT dag_id, stage_key, deficit_kind, blocking_reason, priority_rank
                        FROM codex_studio.v_kwio_llm_gap_queue
                        """
                    )
                ).all()
        except SQLAlchemyError as exc:
            return Err(Refusal(StudioErrorCode.PERSISTENCE_ERROR, f"KWIO query failed: {exc}"))

        return Ok(
            tuple(
                KwioNodeDeficit(
                    dag_id=str(r.dag_id),
                    stage_key=str(r.stage_key),
                    deficit_kind=str(r.deficit_kind),
                    blocking_reason=str(r.blocking_reason),
                    priority_rank=int(r.priority_rank),
                )
                for r in rows
            )
        )

    def list_stage_rollup(self) -> Result[tuple[StageRollupRow, ...], Refusal]:
        """Read live Long Rectangle stage rollup."""
        try:
            with self.session_factory() as session:
                rows = session.execute(
                    text(
                        """
                        SELECT stage_key, node_count, green_count, yellow_count,
                               red_count, gray_count, open_obligation_count
                        FROM codex_studio.v_long_rectangle_live
                        """
                    )
                ).all()
        except SQLAlchemyError as exc:
            return Err(Refusal(StudioErrorCode.PERSISTENCE_ERROR, f"Stage rollup query failed: {exc}"))

        return Ok(
            tuple(
                StageRollupRow(
                    stage_key=str(r.stage_key),
                    node_count=int(r.node_count),
                    green_count=int(r.green_count),
                    yellow_count=int(r.yellow_count),
                    red_count=int(r.red_count),
                    gray_count=int(r.gray_count),
                    open_obligation_count=int(r.open_obligation_count),
                )
                for r in rows
            )
        )

    def query_kwik_kwio_as_of(self, as_of_iso: str) -> Result[tuple[KwikNodeView, ...], Refusal]:
        """Execute time-travel projection as of a given ISO-8601 timestamp."""
        try:
            with self.session_factory() as session:
                rows = session.execute(
                    text(
                        """
                        SELECT dag_id, stage_key, bucket_code, readiness_color,
                               statement, proof_anchor_count,
                               fresh_receipt_count, stale_receipt_count
                        FROM codex_studio.kwik_kwio_as_of(CAST(:as_of AS TIMESTAMPTZ))
                        """
                    ),
                    {"as_of": as_of_iso},
                ).all()
        except SQLAlchemyError as exc:
            return Err(Refusal(StudioErrorCode.PERSISTENCE_ERROR, f"AS OF query failed: {exc}"))

        return Ok(
            tuple(
                KwikNodeView(
                    dag_id=str(r.dag_id),
                    stage_key=str(r.stage_key),
                    bucket_code=str(r.bucket_code),
                    readiness_color=ReadinessColor(str(r.readiness_color)),
                    statement=str(r.statement),
                    proof_anchor_count=int(r.proof_anchor_count),
                    fresh_receipt_count=int(r.fresh_receipt_count),
                    stale_receipt_count=int(r.stale_receipt_count),
                )
                for r in rows
            )
        )
