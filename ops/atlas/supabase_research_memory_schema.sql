-- =============================================================================
-- Omega Codex · Research Memory & Inference Hypergraph Schema (PostgreSQL / Supabase)
-- =============================================================================
-- Designed for Supabase Free Tier (< 500 MB PostgreSQL allowance) + Local SQLite Parity.
-- Preserves:
--   1. Jointly required premises per inference step (T ∧ A ∧ B => C via inference_steps + step_premises)
--   2. Explicit verification types (reported_by_source, numerically_tested, formally_checked, human_reviewed)
--   3. Per-claim holds_on terms, versioned term definitions, and discharge/supersession links
--   4. Immutable content-addressed storage objects (papers/<sha256>.pdf, receipts/<sha256>.json)
--   5. Hybrid Full-Text Search (tsvector + GIN) + Semantic Vector Search (pgvector + RRF)
-- =============================================================================

CREATE EXTENSION IF NOT EXISTS vector;

-- 1. Snapshots (Git revision anchors)
CREATE TABLE IF NOT EXISTS snapshots (
    snapshot_revision TEXT PRIMARY KEY,
    declared_input_scope TEXT NOT NULL,
    total_cards INTEGER NOT NULL DEFAULT 0,
    total_sections INTEGER NOT NULL DEFAULT 0,
    total_chunks INTEGER NOT NULL DEFAULT 0,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);

-- 2. Immutable Storage Objects (Supabase Storage / Cloudflare R2 / Local CAS)
-- Supabase S3 does not version objects and DB backups store metadata only;
-- every object is keyed by its immutable SHA-256 (e.g. papers/<sha256>.pdf).
CREATE TABLE IF NOT EXISTS storage_objects (
    object_sha256 TEXT PRIMARY KEY,
    storage_key TEXT NOT NULL UNIQUE, -- e.g. 'papers/<sha256>.pdf' or 'receipts/<sha256>.json'
    original_path TEXT NOT NULL,
    media_type TEXT NOT NULL,
    size_bytes BIGINT NOT NULL,
    source_category TEXT NOT NULL,
    independent_mirror_uri TEXT,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);

-- 3. Term Versions (Explicit agreement contracts / holds_on definitions)
CREATE TABLE IF NOT EXISTS term_versions (
    term_id TEXT NOT NULL,
    term_version TEXT NOT NULL,
    defining_claim_id TEXT,
    title TEXT NOT NULL,
    definition_statement TEXT NOT NULL,
    scope_notes TEXT,
    content_sha256 TEXT NOT NULL,
    PRIMARY KEY (term_id, term_version)
);

-- 4. Claim Versions (Layer-2 Compact Result Cards)
CREATE TABLE IF NOT EXISTS claim_versions (
    claim_id TEXT NOT NULL,
    claim_version TEXT NOT NULL, -- Git commit SHA or semantic version
    code TEXT NOT NULL,
    title TEXT NOT NULL,
    layer TEXT NOT NULL,
    bucket TEXT NOT NULL,
    status_detail TEXT NOT NULL,
    effective_status TEXT NOT NULL, -- ESTABLISHED, DERIVED_CONDITIONALLY, DISCHARGED, PRICED_OPEN, OPEN, SUPPLIED_TERMS, QUARANTINED_UNVERIFIED
    verification_types TEXT[] NOT NULL DEFAULT '{}', -- subset of {'reported_by_source','numerically_tested','formally_checked','human_reviewed'}
    statement TEXT NOT NULL,
    holds_on TEXT[] NOT NULL DEFAULT '{}',
    defines_terms TEXT[] NOT NULL DEFAULT '{}',
    discharged_by TEXT[] NOT NULL DEFAULT '{}',
    lean_module TEXT,
    lean_file TEXT,
    lean_theorems TEXT[] NOT NULL DEFAULT '{}',
    lean_receipt TEXT,
    rust_checks TEXT[] NOT NULL DEFAULT '{}',
    doc_refs TEXT[] NOT NULL DEFAULT '{}',
    receipt_binding_scope TEXT NOT NULL,
    counterexamples TEXT[] NOT NULL DEFAULT '{}',
    content_sha256 TEXT NOT NULL,
    fts_doc TSVECTOR GENERATED ALWAYS AS (
        setweight(to_tsvector('english', coalesce(claim_id, '') || ' ' || coalesce(code, '')), 'A') ||
        setweight(to_tsvector('english', coalesce(title, '')), 'A') ||
        setweight(to_tsvector('english', coalesce(statement, '')), 'B')
    ) STORED,
    embedding vector(384), -- Optional 384-dim FastEmbed vector (~7.3 MiB per 5,000 cards)
    PRIMARY KEY (claim_id, claim_version)
);

CREATE INDEX IF NOT EXISTS idx_claim_versions_fts ON claim_versions USING GIN (fts_doc);
CREATE INDEX IF NOT EXISTS idx_claim_versions_status ON claim_versions (effective_status);
CREATE INDEX IF NOT EXISTS idx_claim_versions_ver_types ON claim_versions USING GIN (verification_types);

-- 5. Inference Steps & Jointly Required Step Premises (Hyperedges: T ∧ A ∧ B => C)
-- Multiple premises on the SAME step_id are JOINTLY REQUIRED (conjunction).
-- Alternative derivations of the same conclusion are distinct rows in inference_steps.
CREATE TABLE IF NOT EXISTS inference_steps (
    step_id TEXT PRIMARY KEY,
    conclusion_claim_id TEXT NOT NULL,
    conclusion_version TEXT NOT NULL,
    method TEXT NOT NULL, -- e.g. 'lean4_constructive_derivation', 'obligation_discharge_extends_to', 'bridge_motivation', 'term_supply'
    applicable_terms TEXT[] NOT NULL DEFAULT '{}',
    verification_type TEXT NOT NULL, -- 'formally_checked', 'numerically_tested', 'reported_by_source', 'human_reviewed'
    evidence_receipt_path TEXT,
    notes TEXT,
    FOREIGN KEY (conclusion_claim_id, conclusion_version) REFERENCES claim_versions(claim_id, claim_version) ON DELETE CASCADE
);

CREATE TABLE IF NOT EXISTS step_premises (
    step_id TEXT NOT NULL REFERENCES inference_steps(step_id) ON DELETE CASCADE,
    premise_claim_id TEXT NOT NULL,
    premise_version TEXT NOT NULL,
    edge_kind TEXT NOT NULL, -- 'derives', 'supplies_terms', 'extends_to', 'motivates_bridge'
    is_jointly_required BOOLEAN NOT NULL DEFAULT TRUE,
    premise_note TEXT,
    PRIMARY KEY (step_id, premise_claim_id, edge_kind)
);

CREATE INDEX IF NOT EXISTS idx_step_premises_premise ON step_premises (premise_claim_id);

-- 6. Evidence Links (Source pointers to Git blobs, Lean theorems, Rust tests, or PDFs)
CREATE TABLE IF NOT EXISTS evidence_links (
    evidence_id TEXT PRIMARY KEY,
    claim_id TEXT NOT NULL,
    claim_version TEXT NOT NULL,
    source_path TEXT NOT NULL,
    source_blob_sha256 TEXT,
    symbol_or_section TEXT,
    line_start INTEGER,
    line_end INTEGER,
    evidence_role TEXT NOT NULL, -- 'lean_proof', 'lean_receipt', 'rust_check', 'gated_receipt', 'derivation_prose'
    verification_type TEXT NOT NULL, -- 'formally_checked', 'numerically_tested', 'reported_by_source', 'human_reviewed'
    FOREIGN KEY (claim_id, claim_version) REFERENCES claim_versions(claim_id, claim_version) ON DELETE CASCADE
);

-- 7. Verification Runs (Typed receipts with explicit input binding scope)
CREATE TABLE IF NOT EXISTS verification_runs (
    run_id TEXT PRIMARY KEY,
    claim_id TEXT NOT NULL,
    claim_version TEXT NOT NULL,
    verification_type TEXT NOT NULL, -- 'formally_checked', 'numerically_tested', 'reported_by_source', 'human_reviewed'
    verification_mode TEXT NOT NULL, -- 'MUTATION_EXECUTION_VERIFIED', 'LEAN4_KERNEL_RECEIPT', 'UNGATED_RUST_CHECK', 'PYTHON_HISTORICAL_RECEIPT'
    toolchain TEXT NOT NULL,
    receipt_path TEXT,
    receipt_sha256 TEXT,
    receipt_binding_scope TEXT NOT NULL, -- e.g. 'TOP_LEVEL_TEST_AND_LEAN_INPUTS_ONLY' or 'FULL_IMPORT_CLOSURE'
    status TEXT NOT NULL,
    recorded_commit TEXT,
    FOREIGN KEY (claim_id, claim_version) REFERENCES claim_versions(claim_id, claim_version) ON DELETE CASCADE
);

-- 8. Research Notes (Questions, hypotheses, counterexamples, rejected approaches, review decisions)
CREATE TABLE IF NOT EXISTS research_notes (
    note_id TEXT PRIMARY KEY,
    claim_id TEXT NOT NULL,
    claim_version TEXT NOT NULL,
    note_kind TEXT NOT NULL, -- 'counterexample_or_obstruction', 'open_obligation_gap', 'review_decision'
    body TEXT NOT NULL,
    author_or_source TEXT NOT NULL,
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);

-- 9. Retrieval Chunks (Bounded <= 320-word passages with revision-independent embedding_text_sha256)
CREATE TABLE IF NOT EXISTS retrieval_chunks (
    chunk_id TEXT NOT NULL,
    snapshot_revision TEXT NOT NULL REFERENCES snapshots(snapshot_revision) ON DELETE CASCADE,
    parent_section_id TEXT NOT NULL,
    doc_id TEXT NOT NULL,
    chunk_ordinal INTEGER NOT NULL,
    total_chunks_in_section INTEGER NOT NULL,
    source_path TEXT NOT NULL,
    source_blob_sha256 TEXT NOT NULL,
    source_category TEXT NOT NULL,
    role TEXT NOT NULL,
    edition TEXT NOT NULL,
    section_status TEXT NOT NULL,
    line_start INTEGER NOT NULL,
    line_end INTEGER NOT NULL,
    asserted_claims TEXT[] NOT NULL DEFAULT '{}',
    mentioned_claims TEXT[] NOT NULL DEFAULT '{}',
    holds_on TEXT[] NOT NULL DEFAULT '{}',
    word_count INTEGER NOT NULL,
    embedding_model_version TEXT NOT NULL DEFAULT 'none_lexical_only',
    embedding_text_sha256 TEXT NOT NULL, -- Revision-independent key for incremental embedding cache!
    record_sha256 TEXT NOT NULL,
    text TEXT NOT NULL,
    fts_doc TSVECTOR GENERATED ALWAYS AS (
        to_tsvector('english', coalesce(text, ''))
    ) STORED,
    embedding vector(384),
    PRIMARY KEY (snapshot_revision, chunk_id)
);

CREATE INDEX IF NOT EXISTS idx_retrieval_chunks_fts ON retrieval_chunks USING GIN (fts_doc);
CREATE INDEX IF NOT EXISTS idx_retrieval_chunks_emb_sha ON retrieval_chunks (embedding_text_sha256);
CREATE INDEX IF NOT EXISTS idx_retrieval_chunks_asserted ON retrieval_chunks USING GIN (asserted_claims);

-- 10. Hybrid Reciprocal Rank Fusion (RRF) Search Function (Full-Text + pgvector)
CREATE OR REPLACE FUNCTION hybrid_search_claims(
    query_text TEXT,
    query_embedding vector(384) DEFAULT NULL,
    target_version TEXT DEFAULT NULL,
    match_count INT DEFAULT 10,
    rrf_k INT DEFAULT 60
)
RETURNS TABLE (
    claim_id TEXT,
    claim_version TEXT,
    title TEXT,
    effective_status TEXT,
    verification_types TEXT[],
    holds_on TEXT[],
    discharged_by TEXT[],
    rrf_score DOUBLE PRECISION
)
LANGUAGE sql STABLE AS $$
WITH fts AS (
    SELECT
        cv.claim_id,
        cv.claim_version,
        ROW_NUMBER() OVER (ORDER BY ts_rank_cd(cv.fts_doc, websearch_to_tsquery('english', query_text)) DESC) AS rnk
    FROM claim_versions cv
    WHERE (target_version IS NULL OR cv.claim_version = target_version)
      AND cv.fts_doc @@ websearch_to_tsquery('english', query_text)
    LIMIT match_count * 2
),
vec AS (
    SELECT
        cv.claim_id,
        cv.claim_version,
        ROW_NUMBER() OVER (ORDER BY cv.embedding <=> query_embedding) AS rnk
    FROM claim_versions cv
    WHERE query_embedding IS NOT NULL
      AND cv.embedding IS NOT NULL
      AND (target_version IS NULL OR cv.claim_version = target_version)
    ORDER BY cv.embedding <=> query_embedding
    LIMIT match_count * 2
),
combined AS (
    SELECT
        COALESCE(fts.claim_id, vec.claim_id) AS cid,
        COALESCE(fts.claim_version, vec.claim_version) AS cver,
        COALESCE(1.0 / (rrf_k + fts.rnk), 0.0) + COALESCE(1.0 / (rrf_k + vec.rnk), 0.0) AS score
    FROM fts
    FULL OUTER JOIN vec ON fts.claim_id = vec.claim_id AND fts.claim_version = vec.claim_version
)
SELECT
    cv.claim_id,
    cv.claim_version,
    cv.title,
    cv.effective_status,
    cv.verification_types,
    cv.holds_on,
    cv.discharged_by,
    combined.score AS rrf_score
FROM combined
JOIN claim_versions cv ON cv.claim_id = combined.cid AND cv.claim_version = combined.cver
ORDER BY combined.score DESC
LIMIT match_count;
$$;
