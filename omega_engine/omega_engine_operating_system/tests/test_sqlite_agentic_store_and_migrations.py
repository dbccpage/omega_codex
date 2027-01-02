"""Targeted tests for OEOS SQLite agentic store and schema migrations.

Verifies:
- Migration framework: table creation, status tracking, checksum verification,
  idempotent re-execution, and rollback.
- oeos_route_plans_v1: insert, retrieval, unique constraints, and trigger-enforced immutability.
- oeos_skill_events_v1: append, ordered retrieval, sequence uniqueness, and trigger immutability.
- oeos_experience_records_v1: projection insert, family querying, and trigger immutability.
- oeos_arena_trials_v1: trial receipt storage, case count checks, and trigger immutability.

AuthorityEffect: None.
"""

from __future__ import annotations

import sqlite3

import pytest

from omega_engine_operating_system.application.ports import TaskStoreError
from omega_engine_operating_system.domain import (
    ExperienceRecordV1,
    RoutePlanV1,
    SkillUseEventV1,
    SkillUsePhaseV1,
    TrialReceiptV1,
)
from omega_engine_operating_system.infrastructure import (
    MigrationDefinitionV1,
    SqliteAgenticStore,
    apply_migrations,
    get_applied_migrations,
    get_migration_status,
    rollback_migration,
)

SAMPLE_DIGEST_A = "sha256:" + ("a" * 64)
SAMPLE_DIGEST_B = "sha256:" + ("b" * 64)
SAMPLE_DIGEST_C = "sha256:" + ("c" * 64)
SAMPLE_DIGEST_D = "sha256:" + ("d" * 64)
GENESIS_DIGEST = "sha256:" + ("0" * 64)
TS_1 = "2026-10-01T21:00:00.000000Z"
TS_2 = "2026-10-01T21:05:00.000000Z"
TS_3 = "2026-10-01T21:10:00.000000Z"


# ============================================================================
# Migration Framework Tests
# ============================================================================


def test_migrations_apply_cleanly_and_idempotently() -> None:
    conn = sqlite3.connect(":memory:")
    conn.row_factory = sqlite3.Row

    # First run applies migrations 1 and 2
    receipts_1 = apply_migrations(conn)
    assert len(receipts_1) == 2
    assert receipts_1[0].version == 1
    assert receipts_1[0].name == "initial_task_store"
    assert receipts_1[1].version == 2
    assert receipts_1[1].name == "agentic_program_records"

    # Second run applies 0 new migrations (idempotent)
    receipts_2 = apply_migrations(conn)
    assert len(receipts_2) == 0

    applied = get_applied_migrations(conn)
    assert len(applied) == 2
    assert applied[0]["version"] == 1
    assert applied[1]["version"] == 2

    status = get_migration_status(conn)
    assert len(status) == 2
    assert status[0]["status"] == "APPLIED"
    assert status[1]["status"] == "APPLIED"


def test_migration_checksum_mismatch_refused() -> None:
    conn = sqlite3.connect(":memory:")
    conn.row_factory = sqlite3.Row

    # Apply standard migrations
    apply_migrations(conn)

    # Tampered migration definition with altered SQL
    tampered = (
        MigrationDefinitionV1(
            version=1,
            name="initial_task_store",
            sql_up="-- tampered sql",
            sql_down="-- drop tampered",
        ),
    )

    with pytest.raises(TaskStoreError) as exc_info:
        apply_migrations(conn, definitions=tampered)
    assert exc_info.value.code == "MIGRATION_CHECKSUM_MISMATCH"


def test_migration_rollback_and_reapply() -> None:
    conn = sqlite3.connect(":memory:")
    conn.row_factory = sqlite3.Row

    apply_migrations(conn)
    applied_initial = get_applied_migrations(conn)
    assert len(applied_initial) == 2

    # Roll back migration 2 down to version 1
    rollback_receipts = rollback_migration(conn, target_version=1)
    assert len(rollback_receipts) == 1
    assert rollback_receipts[0].version == 2
    assert rollback_receipts[0].action == "ROLLED_BACK"

    applied_after_rollback = get_applied_migrations(conn)
    assert len(applied_after_rollback) == 1
    assert applied_after_rollback[0]["version"] == 1

    # Verify table oeos_route_plans_v1 was dropped by rollback
    cursor = conn.execute(
        "SELECT name FROM sqlite_master WHERE type='table' AND name='oeos_route_plans_v1'"
    )
    assert cursor.fetchone() is None

    # Re-apply brings it back cleanly
    reapply_receipts = apply_migrations(conn)
    assert len(reapply_receipts) == 1
    assert reapply_receipts[0].version == 2


# ============================================================================
# RoutePlanV1 Store Tests
# ============================================================================


def test_store_route_plan_save_and_retrieve() -> None:
    with SqliteAgenticStore() as store:
        plan = RoutePlanV1.create(
            route_plan_id="plan-001",
            task_id="task-100",
            envelope_digest=SAMPLE_DIGEST_A,
            capability_snapshot_digest=SAMPLE_DIGEST_B,
            selected_route="route.solver.exact",
            candidate_routes=("route.solver.exact", "route.solver.heuristic"),
            policy_digest=SAMPLE_DIGEST_C,
            created_at_utc=TS_1,
        )

        store.save_route_plan(plan)
        loaded = store.get_route_plan("plan-001")
        assert loaded is not None
        assert loaded == plan
        assert loaded.canonical_digest == plan.canonical_digest

        task_plans = store.route_plans_for_task("task-100")
        assert len(task_plans) == 1
        assert task_plans[0] == plan

        # Duplicate ID is refused
        with pytest.raises(TaskStoreError) as exc_info:
            store.save_route_plan(plan)
        assert exc_info.value.code == "ROUTE_PLAN_CONFLICT"


def test_route_plan_trigger_prevents_mutation_and_deletion() -> None:
    with SqliteAgenticStore() as store:
        plan = RoutePlanV1.create(
            route_plan_id="plan-imm-001",
            task_id="task-101",
            envelope_digest=SAMPLE_DIGEST_A,
            capability_snapshot_digest=SAMPLE_DIGEST_B,
            selected_route="route.solver.exact",
            candidate_routes=("route.solver.exact",),
            policy_digest=SAMPLE_DIGEST_C,
            created_at_utc=TS_1,
        )
        store.save_route_plan(plan)

        # Attempt UPDATE
        with pytest.raises(sqlite3.DatabaseError) as exc_update:
            store.connection.execute(
                "UPDATE oeos_route_plans_v1 SET selected_route = 'route.forged' WHERE route_plan_id = 'plan-imm-001'"
            )
        assert "OEOS route plans are append-only" in str(exc_update.value)

        # Attempt DELETE
        with pytest.raises(sqlite3.DatabaseError) as exc_delete:
            store.connection.execute(
                "DELETE FROM oeos_route_plans_v1 WHERE route_plan_id = 'plan-imm-001'"
            )
        assert "OEOS route plans are append-only" in str(exc_delete.value)


# ============================================================================
# SkillUseEventV1 Store Tests
# ============================================================================


def test_store_skill_events_append_and_retrieve_chain() -> None:
    with SqliteAgenticStore() as store:
        ev1 = SkillUseEventV1.create_genesis(
            event_id="skill-ev-001",
            task_id="task-200",
            skill_id="governance-exact-solvers",
            phase=SkillUsePhaseV1.SELECTED,
            evidence_digest=SAMPLE_DIGEST_A,
            created_at_utc=TS_1,
        )
        ev2 = SkillUseEventV1.create_child(
            parent=ev1,
            event_id="skill-ev-002",
            phase=SkillUsePhaseV1.CONTEXT_BOUND,
            evidence_digest=SAMPLE_DIGEST_B,
            created_at_utc=TS_2,
        )

        store.append_skill_event(ev1)
        store.append_skill_event(ev2)

        chain = store.get_skill_events("task-200", "governance-exact-solvers")
        assert len(chain) == 2
        assert chain[0] == ev1
        assert chain[1] == ev2

        loaded_ev1 = store.get_skill_event("skill-ev-001")
        assert loaded_ev1 == ev1

        # Duplicate sequence for same task and skill is rejected by UNIQUE constraint
        with pytest.raises(TaskStoreError) as exc_info:
            duplicate_seq = SkillUseEventV1.create(
                event_id="skill-ev-dup",
                task_id="task-200",
                skill_id="governance-exact-solvers",
                sequence=1,  # Duplicate sequence 1
                from_phase=None,
                to_phase=SkillUsePhaseV1.SELECTED,
                evidence_digest=SAMPLE_DIGEST_C,
                occurred_at_utc=TS_3,
                previous_event_digest=GENESIS_DIGEST,
            )
            store.append_skill_event(duplicate_seq)
        assert exc_info.value.code == "SKILL_EVENT_CONFLICT"


def test_skill_events_trigger_prevents_mutation_and_deletion() -> None:
    with SqliteAgenticStore() as store:
        ev = SkillUseEventV1.create_genesis(
            event_id="skill-imm-001",
            task_id="task-201",
            skill_id="governance-exact-solvers",
            phase=SkillUsePhaseV1.SELECTED,
            evidence_digest=SAMPLE_DIGEST_A,
            created_at_utc=TS_1,
        )
        store.append_skill_event(ev)

        with pytest.raises(sqlite3.DatabaseError) as exc_update:
            store.connection.execute(
                "UPDATE oeos_skill_events_v1 SET to_phase = 'INVOKED' WHERE event_id = 'skill-imm-001'"
            )
        assert "OEOS skill event ledger is append-only" in str(exc_update.value)

        with pytest.raises(sqlite3.DatabaseError) as exc_delete:
            store.connection.execute(
                "DELETE FROM oeos_skill_events_v1 WHERE event_id = 'skill-imm-001'"
            )
        assert "OEOS skill event ledger is append-only" in str(exc_delete.value)


# ============================================================================
# ExperienceRecordV1 Store Tests
# ============================================================================


def test_store_experience_record_save_and_query() -> None:
    with SqliteAgenticStore() as store:
        exp1 = ExperienceRecordV1.create(
            experience_id="exp-101",
            receipt_digest=SAMPLE_DIGEST_A,
            task_id="task-301",
            task_family="coda.solvers.exact",
            redaction_profile_digest=SAMPLE_DIGEST_B,
            redacted_summary="Contraction completed with exact residual 0.",
            observed_capabilities=("cap.solver.exact",),
            projected_at_utc=TS_1,
        )
        exp2 = ExperienceRecordV1.create(
            experience_id="exp-102",
            receipt_digest=SAMPLE_DIGEST_C,
            task_id="task-302",
            task_family="coda.solvers.exact",
            redaction_profile_digest=SAMPLE_DIGEST_B,
            redacted_summary="Second run completed.",
            observed_capabilities=("cap.solver.exact",),
            projected_at_utc=TS_2,
        )

        store.save_experience_record(exp1)
        store.save_experience_record(exp2)

        loaded = store.get_experience_record("exp-101")
        assert loaded is not None
        assert loaded == exp1

        results = store.query_experience_by_family("coda.solvers.exact")
        assert len(results) == 2
        # Ordered by projected_at_utc DESC
        assert results[0] == exp2
        assert results[1] == exp1


def test_experience_record_trigger_prevents_mutation_and_deletion() -> None:
    with SqliteAgenticStore() as store:
        exp = ExperienceRecordV1.create(
            experience_id="exp-imm-001",
            receipt_digest=SAMPLE_DIGEST_A,
            task_id="task-303",
            task_family="coda.solvers.exact",
            redaction_profile_digest=SAMPLE_DIGEST_B,
            redacted_summary="Safe summary.",
            observed_capabilities=(),
            projected_at_utc=TS_1,
        )
        store.save_experience_record(exp)

        with pytest.raises(sqlite3.DatabaseError) as exc_update:
            store.connection.execute(
                "UPDATE oeos_experience_records_v1 SET redacted_summary = 'leaked' WHERE experience_id = 'exp-imm-001'"
            )
        assert "OEOS experience records are append-only" in str(exc_update.value)

        with pytest.raises(sqlite3.DatabaseError) as exc_delete:
            store.connection.execute(
                "DELETE FROM oeos_experience_records_v1 WHERE experience_id = 'exp-imm-001'"
            )
        assert "OEOS experience records are append-only" in str(exc_delete.value)


# ============================================================================
# TrialReceiptV1 Store Tests
# ============================================================================


def test_store_arena_trial_save_and_retrieve() -> None:
    with SqliteAgenticStore() as store:
        trial = TrialReceiptV1.create(
            trial_id="trial-501",
            competitor_id="comp-alpha",
            corpus_manifest_digest=SAMPLE_DIGEST_A,
            passed_case_count=10,
            total_case_count=10,
            trial_evidence_digest=SAMPLE_DIGEST_B,
            completed_at_utc=TS_1,
        )

        store.save_trial_receipt(trial)
        loaded = store.get_trial_receipt("trial-501")
        assert loaded is not None
        assert loaded == trial

        trials = store.trials_for_competitor("comp-alpha")
        assert len(trials) == 1
        assert trials[0] == trial


def test_arena_trial_trigger_prevents_mutation_and_deletion() -> None:
    with SqliteAgenticStore() as store:
        trial = TrialReceiptV1.create(
            trial_id="trial-imm-001",
            competitor_id="comp-alpha",
            corpus_manifest_digest=SAMPLE_DIGEST_A,
            passed_case_count=9,
            total_case_count=10,
            trial_evidence_digest=SAMPLE_DIGEST_B,
            completed_at_utc=TS_1,
        )
        store.save_trial_receipt(trial)

        with pytest.raises(sqlite3.DatabaseError) as exc_update:
            store.connection.execute(
                "UPDATE oeos_arena_trials_v1 SET passed_case_count = 10 WHERE trial_id = 'trial-imm-001'"
            )
        assert "OEOS arena trials are append-only" in str(exc_update.value)

        with pytest.raises(sqlite3.DatabaseError) as exc_delete:
            store.connection.execute(
                "DELETE FROM oeos_arena_trials_v1 WHERE trial_id = 'trial-imm-001'"
            )
        assert "OEOS arena trials are append-only" in str(exc_delete.value)


def test_arena_trial_check_constraint_rejects_passed_greater_than_total() -> None:
    with SqliteAgenticStore() as store:
        # Direct raw insert violating passed <= total
        with pytest.raises(sqlite3.IntegrityError):
            store.connection.execute(
                """
                INSERT INTO oeos_arena_trials_v1 (
                    trial_id, competitor_id, corpus_manifest_digest,
                    passed_case_count, total_case_count,
                    trial_evidence_digest, trial_digest,
                    trial_json, completed_at_utc
                ) VALUES ('trial-bad', 'comp-bad', ?, 15, 10, ?, ?, '{}', ?)
                """,
                (SAMPLE_DIGEST_A, SAMPLE_DIGEST_B, SAMPLE_DIGEST_C, TS_1),
            )
