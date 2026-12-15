"""Integration tests against real localhost PostgreSQL 19 verifying 6NF, Zero-NULL, SCD, KWIK/KWIO, pgvector, and FTS."""

from __future__ import annotations

import hashlib
import uuid

import pytest
from sqlalchemy import Engine, text
from sqlalchemy.exc import IntegrityError

from omega_engine_applications.omega_codex_apps.codex_studio.backend.application import VerifySchemaInvariantsUseCase
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.models import (
    ClosureInput,
    ReadinessColor,
    Sha256Digest,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.services import compute_transitive_closures
from omega_engine_applications.omega_codex_apps.codex_studio.backend.infrastructure.persistence import (
    PostgresStudioRepository,
)


def _hex(label: str) -> str:
    return hashlib.sha256(label.encode("utf-8")).hexdigest()


def test_schema_invariants_zero_nulls_zero_arrays_zero_triggers_single_s09(
    pg_engine: Engine,
    studio_repo: PostgresStudioRepository,
) -> None:
    report = VerifySchemaInvariantsUseCase(studio_repo).run().unwrap()
    assert report.nullable_base_column_count == 0
    assert report.array_column_count == 0
    assert report.trigger_count == 0
    assert report.base_table_count >= 16
    assert report.view_count == 6
    assert report.partition_count == 5

    with pg_engine.connect() as conn:
        s09_rows = conn.execute(
            text(
                """
                SELECT stage_key, is_single_stage
                FROM codex_studio.stage_catalog
                WHERE stage_key LIKE 's09%'
                ORDER BY stage_key
                """
            )
        ).all()
        assert [(r.stage_key, r.is_single_stage) for r in s09_rows] == [
            ("s09_finite_physics_quantum", True)
        ]


def test_db_constraints_reject_overlapping_intervals_nulls_and_invalid_catalog_keys(
    pg_engine: Engine,
) -> None:
    rev_hash = _hex("neg-ctrl-rev")
    with pg_engine.begin() as conn:
        rev_seq = int(
            conn.execute(
                text(
                    """
                    INSERT INTO codex_studio.snapshot_rev (rev_sha256, parent_rev_seq)
                    VALUES (:sha, 0)
                    RETURNING rev_seq
                    """
                ),
                {"sha": rev_hash},
            ).scalar_one()
        )
        conn.execute(
            text("INSERT INTO codex_studio.dag_node (dag_id) VALUES ('neg.node.a'), ('neg.node.b')")
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.node_stage (dag_id, stage_key, rev_seq, valid_during)
                VALUES (
                    'neg.node.a',
                    's09_finite_physics_quantum',
                    :rev_seq,
                    tstzrange('2026-11-01 00:00:00+00', 'infinity', '[)')
                )
                """
            ),
            {"rev_seq": rev_seq},
        )

        # 1. Overlapping btree_gist exclusion constraint must fail
        with pytest.raises(IntegrityError), conn.begin_nested():
            conn.execute(
                text(
                    """
                    INSERT INTO codex_studio.node_stage (dag_id, stage_key, rev_seq, valid_during)
                    VALUES (
                        'neg.node.a',
                        's02_distinction',
                        :rev_seq,
                        tstzrange('2026-11-10 00:00:00+00', 'infinity', '[)')
                    )
                    """
                ),
                {"rev_seq": rev_seq},
            )

        # 2. NULL insertion into base column must fail
        with pytest.raises(IntegrityError), conn.begin_nested():
            conn.execute(
                text(
                    """
                    INSERT INTO codex_studio.node_bucket (dag_id, bucket_code, rev_seq, valid_during)
                    VALUES (
                        'neg.node.b',
                        NULL,
                        :rev_seq,
                        tstzrange('2026-11-01 00:00:00+00', 'infinity', '[)')
                    )
                    """
                ),
                {"rev_seq": rev_seq},
            )

        # 3. Unknown catalog FK + self-loop edge must fail
        with pytest.raises(IntegrityError), conn.begin_nested():
            conn.execute(
                text(
                    """
                    INSERT INTO codex_studio.dag_edge (
                        parent_dag_id, child_dag_id, edge_kind, rev_seq, valid_during
                    ) VALUES (
                        'neg.node.a',
                        'neg.node.a',
                        'proves',
                        :rev_seq,
                        tstzrange('2026-11-01 00:00:00+00', 'infinity', '[)')
                    )
                    """
                ),
                {"rev_seq": rev_seq},
            )

        # Roll back test fixture writes cleanly at end of test block by exiting or leaving isolated node ids
        conn.rollback()


def test_transitive_staleness_partitioned_receipts_as_of_fts_and_pgvector(
    pg_engine: Engine,
    studio_repo: PostgresStudioRepository,
) -> None:
    t1 = "2026-11-15T10:00:00+00:00"
    t2 = "2026-11-28T12:00:00+00:00"
    toolchain_sha = _hex("toolchain-lean-4.12-cargo-1.84")

    closures_v1 = compute_transitive_closures(
        {
            "art.root": ClosureInput("art.root", Sha256Digest(_hex("root-src-v1")), (), ("term.distinct",)),
            "art.quantum": ClosureInput(
                "art.quantum",
                Sha256Digest(_hex("quantum-src-v1")),
                ("art.root",),
                ("term.distinct",),
            ),
        },
        toolchain_sha,
    ).unwrap()

    vec_root = "[" + ",".join(["0.5"] + ["0.0"] * 383) + "]"
    vec_quantum = "[" + ",".join(["0.49", "0.1"] + ["0.0"] * 382) + "]"

    with pg_engine.begin() as conn:
        rev1 = int(
            conn.execute(
                text(
                    """
                    INSERT INTO codex_studio.snapshot_rev (rev_sha256, parent_rev_seq, recorded_at)
                    VALUES (:sha, 0, CAST(:ts AS TIMESTAMPTZ))
                    RETURNING rev_seq
                    """
                ),
                {"sha": _hex("snapshot-v1"), "ts": t1},
            ).scalar_one()
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.dag_node (dag_id, created_at) VALUES
                    ('stage2.distinct_core', CAST(:ts AS TIMESTAMPTZ)),
                    ('stage9.born_measure', CAST(:ts AS TIMESTAMPTZ))
                """
            ),
            {"ts": t1},
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.node_presence (dag_id, rev_seq, valid_during)
                SELECT dag_id, :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)')
                FROM codex_studio.dag_node WHERE dag_id IN ('stage2.distinct_core', 'stage9.born_measure')
                """
            ),
            {"rev1": rev1, "ts": t1},
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.term (term_id, statement, source_rev_seq, created_at)
                VALUES ('term.distinct', 'Two observers share finite operational terms.', :rev1, CAST(:ts AS TIMESTAMPTZ))
                """
            ),
            {"rev1": rev1, "ts": t1},
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.node_stage (dag_id, stage_key, rev_seq, valid_during) VALUES
                    ('stage2.distinct_core', 's02_distinction', :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)')),
                    ('stage9.born_measure', 's09_finite_physics_quantum', :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)'))
                """
            ),
            {"rev1": rev1, "ts": t1},
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.node_bucket (dag_id, bucket_code, rev_seq, valid_during) VALUES
                    ('stage2.distinct_core', 'A1', :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)')),
                    ('stage9.born_measure', 'B1', :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)'))
                """
            ),
            {"rev1": rev1, "ts": t1},
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.node_readiness (dag_id, readiness_color, rationale, rev_seq, valid_during) VALUES
                    ('stage2.distinct_core', 'green', 'Lean verified v1', :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)')),
                    ('stage9.born_measure', 'green', 'Lean verified v1', :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)'))
                """
            ),
            {"rev1": rev1, "ts": t1},
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.node_statement (dag_id, statement, rev_seq, valid_during) VALUES
                    ('stage2.distinct_core', 'Finite observers induce an exact distinction relation.', :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)')),
                    ('stage9.born_measure', 'Quantum Born probability follows uniquely under unitary invariance.', :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)'))
                """
            ),
            {"rev1": rev1, "ts": t1},
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.node_embedding (dag_id, embedding_model, embedding, rev_seq, valid_during) VALUES
                    ('stage2.distinct_core', 'bge-small-en-v1.5', CAST(:v1 AS public.vector(384)), :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)')),
                    ('stage9.born_measure', 'bge-small-en-v1.5', CAST(:v2 AS public.vector(384)), :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)'))
                """
            ),
            {"v1": vec_root, "v2": vec_quantum, "rev1": rev1, "ts": t1},
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.dag_edge (parent_dag_id, child_dag_id, edge_kind, rev_seq, valid_during) VALUES
                    ('stage2.distinct_core', 'stage9.born_measure', 'supplies_terms', :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)'))
                """
            ),
            {"rev1": rev1, "ts": t1},
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.node_term_link (dag_id, term_id, role_kind, rev_seq, valid_during) VALUES
                    ('stage9.born_measure', 'term.distinct', 'holds_on', :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)'))
                """
            ),
            {"rev1": rev1, "ts": t1},
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.proof_anchor (anchor_id, dag_id, anchor_kind, target_ref, locator_sha256, rev_seq, valid_during) VALUES
                    ('anc.quantum.lean', 'stage9.born_measure', 'lean4', 'OmegaCodex.Quantum.born_measure', :src_sha, :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)'))
                """
            ),
            {"src_sha": _hex("quantum-lean-anchor"), "rev1": rev1, "ts": t1},
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.artifact (
                    artifact_id, dag_id, artifact_kind, content_sha256, closure_sha256, toolchain_sha256, rev_seq, valid_during
                ) VALUES
                    ('art.root', 'stage2.distinct_core', 'lean4_module', :rc, :rcl, :tc, :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)')),
                    ('art.quantum', 'stage9.born_measure', 'lean4_module', :qc, :qcl, :tc, :rev1, tstzrange(CAST(:ts AS TIMESTAMPTZ), 'infinity', '[)'))
                """
            ),
            {
                "rc": closures_v1["art.root"].content_sha256.value,
                "rcl": closures_v1["art.root"].closure_sha256.value,
                "qc": closures_v1["art.quantum"].content_sha256.value,
                "qcl": closures_v1["art.quantum"].closure_sha256.value,
                "tc": toolchain_sha,
                "rev1": rev1,
                "ts": t1,
            },
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.receipt (
                    receipt_id, artifact_id, dag_id, tool_kind, status_code,
                    verified_closure_sha256, toolchain_sha256, command_line, exit_code, verified_at
                ) VALUES
                    (:rid1, 'art.root', 'stage2.distinct_core', 'lean4', 'PASS', :rcl, :tc, 'lake build Distinction', 0, CAST(:ts AS TIMESTAMPTZ)),
                    (:rid2, 'art.quantum', 'stage9.born_measure', 'lean4', 'PASS', :qcl, :tc, 'lake build Quantum', 0, CAST(:ts AS TIMESTAMPTZ))
                """
            ),
            {
                "rid1": uuid.uuid4(),
                "rid2": uuid.uuid4(),
                "rcl": closures_v1["art.root"].closure_sha256.value,
                "qcl": closures_v1["art.quantum"].closure_sha256.value,
                "tc": toolchain_sha,
                "ts": t1,
            },
        )

    # Confirm receipts routed to monthly partition 2026-11
    with pg_engine.connect() as conn:
        partitions = conn.execute(
            text(
                """
                SELECT DISTINCT tableoid::regclass::text AS part_name
                FROM codex_studio.receipt
                """
            )
        ).scalars().all()
        assert partitions == ["codex_studio.receipt_2026_11"]

        # Verify GIN FTS and pgvector HNSW query work cleanly
        fts_hits = conn.execute(
            text(
                """
                SELECT dag_id
                FROM codex_studio.node_statement
                WHERE is_current
                  AND statement_tsv @@ websearch_to_tsquery('english', 'unitary Born')
                """
            )
        ).scalars().all()
        assert fts_hits == ["stage9.born_measure"]

        vec_hits = conn.execute(
            text(
                """
                SELECT dag_id
                FROM codex_studio.node_embedding
                WHERE is_current
                ORDER BY embedding <=> CAST(:q AS public.vector(384))
                LIMIT 1
                """
            ),
            {"q": vec_quantum},
        ).scalars().all()
        assert vec_hits == ["stage9.born_measure"]

        # Assert zero NULLs in every row returned by live views
        null_check = conn.execute(
            text(
                """
                SELECT COUNT(*)
                FROM codex_studio.v_kwik_node_knowledge
                WHERE dag_id IS NULL OR stage_key IS NULL OR bucket_code IS NULL
                   OR readiness_color IS NULL OR statement IS NULL
                """
            )
        ).scalar_one()
        assert int(null_check) == 0

    kwik_v1 = {row.dag_id: row for row in studio_repo.list_kwik_nodes().unwrap()}
    assert kwik_v1["stage2.distinct_core"].readiness_color is ReadinessColor.GREEN
    assert kwik_v1["stage9.born_measure"].readiness_color is ReadinessColor.GREEN
    assert kwik_v1["stage9.born_measure"].fresh_receipt_count == 1
    assert kwik_v1["stage9.born_measure"].stale_receipt_count == 0

    # Now mutate upstream art.root at t2 -> art.quantum closure_sha256 changes automatically
    closures_v2 = compute_transitive_closures(
        {
            "art.root": ClosureInput("art.root", Sha256Digest(_hex("root-src-v2")), (), ("term.distinct",)),
            "art.quantum": ClosureInput(
                "art.quantum",
                Sha256Digest(_hex("quantum-src-v1")),
                ("art.root",),
                ("term.distinct",),
            ),
        },
        toolchain_sha,
    ).unwrap()

    with pg_engine.begin() as conn:
        rev2 = int(
            conn.execute(
                text(
                    """
                    INSERT INTO codex_studio.snapshot_rev (rev_sha256, parent_rev_seq, recorded_at)
                    VALUES (:sha, 1, CAST(:ts AS TIMESTAMPTZ))
                    RETURNING rev_seq
                    """
                ),
                {"sha": _hex("snapshot-v2"), "ts": t2},
            ).scalar_one()
        )
        conn.execute(
            text(
                """
                UPDATE codex_studio.artifact
                SET valid_during = tstzrange(lower(valid_during), CAST(:t2 AS TIMESTAMPTZ), '[)')
                WHERE artifact_id IN ('art.root', 'art.quantum') AND is_current
                """
            ),
            {"t2": t2},
        )
        conn.execute(
            text(
                """
                INSERT INTO codex_studio.artifact (
                    artifact_id, dag_id, artifact_kind, content_sha256, closure_sha256, toolchain_sha256, rev_seq, valid_during
                ) VALUES
                    ('art.root', 'stage2.distinct_core', 'lean4_module', :rc, :rcl, :tc, :rev2, tstzrange(CAST(:t2 AS TIMESTAMPTZ), 'infinity', '[)')),
                    ('art.quantum', 'stage9.born_measure', 'lean4_module', :qc, :qcl, :tc, :rev2, tstzrange(CAST(:t2 AS TIMESTAMPTZ), 'infinity', '[)'))
                """
            ),
            {
                "rc": closures_v2["art.root"].content_sha256.value,
                "rcl": closures_v2["art.root"].closure_sha256.value,
                "qc": closures_v2["art.quantum"].content_sha256.value,
                "qcl": closures_v2["art.quantum"].closure_sha256.value,
                "tc": toolchain_sha,
                "rev2": rev2,
                "t2": t2,
            },
        )

    # Without ANY triggers, live KWIK automatically flips node from green -> yellow
    kwik_v2 = {row.dag_id: row for row in studio_repo.list_kwik_nodes().unwrap()}
    assert kwik_v2["stage9.born_measure"].readiness_color is ReadinessColor.YELLOW
    assert kwik_v2["stage9.born_measure"].fresh_receipt_count == 0
    assert kwik_v2["stage9.born_measure"].stale_receipt_count == 1

    # KWIO LLM gap queue surfaces STALE_CLOSURE for stage9.born_measure
    deficits = studio_repo.list_kwio_deficits().unwrap()
    assert any(
        d.dag_id == "stage9.born_measure"
        and d.stage_key == "s09_finite_physics_quantum"
        and d.deficit_kind == "STALE_CLOSURE"
        for d in deficits
    )

    # Long Rectangle rollup shows s09_finite_physics_quantum with yellow_count == 1
    rollup = {r.stage_key: r for r in studio_repo.list_stage_rollup().unwrap()}
    assert rollup["s09_finite_physics_quantum"].node_count == 1
    assert rollup["s09_finite_physics_quantum"].yellow_count == 1
    assert rollup["s09_finite_physics_quantum"].open_obligation_count >= 1

    # AS OF time-travel to 2026-11-15T12:00:00+00:00 reconstructs the historical GREEN state
    historical = {
        row.dag_id: row
        for row in studio_repo.query_kwik_kwio_as_of("2026-11-15T12:00:00+00:00").unwrap()
    }
    assert historical["stage9.born_measure"].readiness_color is ReadinessColor.GREEN
    assert historical["stage9.born_measure"].fresh_receipt_count == 1
    assert historical["stage9.born_measure"].stale_receipt_count == 0
