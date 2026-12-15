"""Add corpus catalogs, 6NF node metadata relvars, atlas documents, and parity summary.

Revision ID: 0002_codex_studio_corpus_and_atlas
Revises: 0001_codex_studio_6nf_core
Create Date: 2026-11-28
"""

from __future__ import annotations

from alembic import op

revision = "0002_corpus_and_atlas"
down_revision = "0001_codex_studio_6nf_core"
branch_labels = None
depends_on = None


def upgrade() -> None:
    """Extend edge_kind_catalog, add corpus DKNF catalogs, 6NF relvars, and parity view."""
    op.execute(
        """
        ALTER TABLE codex_studio.edge_kind_catalog
            DROP CONSTRAINT chk_edge_kind_catalog_allowed;

        ALTER TABLE codex_studio.edge_kind_catalog
            ADD CONSTRAINT chk_edge_kind_catalog_allowed
            CHECK (edge_kind IN (
                'proves', 'supplies_terms', 'refines', 'obstructs', 'next_in_spine', 'cites',
                'derives', 'extends_to', 'motivates_bridge'
            ));

        INSERT INTO codex_studio.edge_kind_catalog (edge_kind, description) VALUES
            ('derives', 'Parent node directly derives child node result'),
            ('extends_to', 'Parent node extends structure or proof to child node'),
            ('motivates_bridge', 'Parent node motivates an owed or bridge node')
        ON CONFLICT (edge_kind) DO NOTHING;

        CREATE TABLE codex_studio.source_bucket_catalog (
            bucket_name TEXT PRIMARY KEY CHECK (bucket_name IN ('DERIVED', 'OWED', 'IMAGINED')),
            description TEXT NOT NULL CHECK (description <> '')
        );

        INSERT INTO codex_studio.source_bucket_catalog (bucket_name, description) VALUES
            ('DERIVED', 'Node located in the derived core or verified extension layers'),
            ('OWED', 'Open or discharged proof obligation bridge node'),
            ('IMAGINED', 'Exploratory forward extension horizon node');

        CREATE TABLE codex_studio.status_detail_catalog (
            status_detail TEXT PRIMARY KEY CHECK (status_detail IN (
                'OPEN_PROOF_OBLIGATION',
                'DISCHARGED_PROOF_OBLIGATION',
                'LEAN4_VERIFIED',
                'LEAN4_AND_RUST_VERIFIED',
                'RUST_VERIFIED',
                'DERIVED_CONDITIONALLY',
                'PRICED_PROOF_OBLIGATION',
                'ARCHIVED_UNREPLAYED_PAPER',
                'SUPPLIED_HOST_TERMS',
                'PLANNED_STAGE',
                'UNRECONSTRUCTED_EMPIRICAL_WORKFLOW',
                'LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS',
                'UNFREEZING_CHOICE'
            )),
            default_color TEXT NOT NULL REFERENCES codex_studio.readiness_color_catalog(color_code),
            description TEXT NOT NULL CHECK (description <> '')
        );

        INSERT INTO codex_studio.status_detail_catalog
            (status_detail, default_color, description)
        VALUES
            ('OPEN_PROOF_OBLIGATION', 'gray', 'Open derivation or proof obligation'),
            ('DISCHARGED_PROOF_OBLIGATION', 'green', 'Discharged obligation in derivation spine'),
            ('LEAN4_VERIFIED', 'green', 'Verified in Lean 4 module'),
            ('LEAN4_AND_RUST_VERIFIED', 'green', 'Verified in both Lean 4 and Rust test harness'),
            ('RUST_VERIFIED', 'green', 'Verified by executable Rust crate check'),
            ('DERIVED_CONDITIONALLY', 'yellow', 'Derived subject to unresolved conditional assumptions'),
            ('PRICED_PROOF_OBLIGATION', 'gray', 'Open obligation carrying explicit quantitative evidence'),
            ('ARCHIVED_UNREPLAYED_PAPER', 'yellow', 'Archived paper claim awaiting replay verification'),
            ('SUPPLIED_HOST_TERMS', 'green', 'Host-level Terms supplied at foundation boundary'),
            ('PLANNED_STAGE', 'gray', 'Planned future horizon extension stage'),
            ('UNRECONSTRUCTED_EMPIRICAL_WORKFLOW', 'gray', 'Empirical workflow awaiting full reconstruction'),
            ('LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS', 'green', 'Lean 4 proof paired with Rust artifact checks'),
            ('UNFREEZING_CHOICE', 'yellow', 'Explicit choice unfreezing construction branch');

        CREATE TABLE codex_studio.term_definer (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            term_id TEXT NOT NULL REFERENCES codex_studio.term(term_id),
            defining_dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_term_definer_temporal EXCLUDE USING gist (term_id WITH =, valid_during WITH &&)
        );

        CREATE TABLE codex_studio.node_title (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            title TEXT NOT NULL CHECK (title <> ''),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_title_temporal EXCLUDE USING gist (dag_id WITH =, valid_during WITH &&)
        );

        CREATE TABLE codex_studio.node_code (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            node_code TEXT NOT NULL CHECK (node_code <> ''),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_code_temporal EXCLUDE USING gist (dag_id WITH =, valid_during WITH &&)
        );

        CREATE TABLE codex_studio.node_source_layer (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            source_layer TEXT NOT NULL CHECK (source_layer <> ''),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_source_layer_temporal EXCLUDE USING gist (dag_id WITH =, valid_during WITH &&)
        );

        CREATE TABLE codex_studio.node_status_detail (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            status_detail TEXT NOT NULL REFERENCES codex_studio.status_detail_catalog(status_detail),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_status_detail_temporal EXCLUDE USING gist (dag_id WITH =, valid_during WITH &&)
        );

        CREATE TABLE codex_studio.node_source_bucket (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            dag_id TEXT NOT NULL REFERENCES codex_studio.dag_node(dag_id),
            source_bucket TEXT NOT NULL REFERENCES codex_studio.source_bucket_catalog(bucket_name),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_node_source_bucket_temporal EXCLUDE USING gist (dag_id WITH =, valid_during WITH &&)
        );

        CREATE TABLE codex_studio.atlas_document (
            id BIGINT GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
            rel_path TEXT NOT NULL CHECK (rel_path <> ''),
            media_kind TEXT NOT NULL CHECK (media_kind <> ''),
            byte_size BIGINT NOT NULL CHECK (byte_size >= 0),
            content_sha256 TEXT NOT NULL CHECK (content_sha256 ~ '^[0-9a-f]{64}$'),
            rev_seq BIGINT NOT NULL REFERENCES codex_studio.snapshot_rev(rev_seq),
            valid_during TSTZRANGE NOT NULL CHECK (
                NOT isempty(valid_during) AND lower_inc(valid_during) AND NOT upper_inc(valid_during)
            ),
            is_current BOOLEAN GENERATED ALWAYS AS (upper(valid_during) = 'infinity'::timestamptz) STORED NOT NULL,
            CONSTRAINT uq_atlas_document_temporal EXCLUDE USING gist (rel_path WITH =, valid_during WITH &&)
        );

        CREATE VIEW codex_studio.v_corpus_parity_summary AS
        SELECT
            (SELECT COUNT(*)::INTEGER FROM codex_studio.node_presence WHERE valid_during @> now()) AS node_count,
            (SELECT COUNT(*)::INTEGER FROM codex_studio.dag_edge WHERE valid_during @> now()) AS edge_count,
            (SELECT COUNT(*)::INTEGER FROM codex_studio.term_definer WHERE valid_during @> now()) AS term_count,
            (SELECT COUNT(*)::INTEGER FROM codex_studio.node_term_link WHERE valid_during @> now()) AS term_link_count,
            (SELECT COUNT(*)::INTEGER FROM codex_studio.atlas_document WHERE valid_during @> now()) AS atlas_file_count,
            (SELECT COUNT(*)::INTEGER FROM codex_studio.node_obligation WHERE valid_during @> now()) AS open_obligation_count,
            (SELECT COUNT(*) FILTER (WHERE source_bucket = 'DERIVED')::INTEGER
             FROM codex_studio.node_source_bucket WHERE valid_during @> now()) AS derived_count,
            (SELECT COUNT(*) FILTER (WHERE source_bucket = 'OWED')::INTEGER
             FROM codex_studio.node_source_bucket WHERE valid_during @> now()) AS owed_count,
            (SELECT COUNT(*) FILTER (WHERE source_bucket = 'IMAGINED')::INTEGER
             FROM codex_studio.node_source_bucket WHERE valid_during @> now()) AS imagined_count;
        """
    )


def downgrade() -> None:
    """Revert the schema when no DAG edges reference the added kinds."""
    op.execute(
        """
        DROP VIEW IF EXISTS codex_studio.v_corpus_parity_summary;
        DROP TABLE IF EXISTS codex_studio.atlas_document;
        DROP TABLE IF EXISTS codex_studio.term_definer;
        DROP TABLE IF EXISTS codex_studio.node_source_bucket;
        DROP TABLE IF EXISTS codex_studio.node_status_detail;
        DROP TABLE IF EXISTS codex_studio.node_source_layer;
        DROP TABLE IF EXISTS codex_studio.node_code;
        DROP TABLE IF EXISTS codex_studio.node_title;
        DROP TABLE IF EXISTS codex_studio.status_detail_catalog;
        DROP TABLE IF EXISTS codex_studio.source_bucket_catalog;

        DELETE FROM codex_studio.edge_kind_catalog
        WHERE edge_kind IN ('derives', 'extends_to', 'motivates_bridge');

        ALTER TABLE codex_studio.edge_kind_catalog
            DROP CONSTRAINT chk_edge_kind_catalog_allowed,
            ADD CONSTRAINT chk_edge_kind_catalog_allowed
            CHECK (edge_kind IN (
                'proves', 'supplies_terms', 'refines', 'obstructs', 'next_in_spine', 'cites'
            ));
        """
    )
