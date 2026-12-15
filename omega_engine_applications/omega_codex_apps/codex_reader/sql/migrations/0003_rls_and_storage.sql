-- =============================================================================
-- Omega Codex Reader · Migration 0003: Access Control, Table RLS & Storage RLS
-- =============================================================================
-- Closed-door policy:
--   - PUBLIC and anon have zero access.
--   - authenticated may SELECT on tables/views and EXECUTE read-only RPCs.
--   - service_role is the sole writer.
--   - Supabase Storage bucket `codex-reader` must be PRIVATE with SELECT-only
--     policy for authenticated users.
-- =============================================================================

REVOKE ALL ON SCHEMA codex_reader FROM PUBLIC;
REVOKE ALL ON ALL TABLES IN SCHEMA codex_reader FROM PUBLIC;
REVOKE ALL ON ALL FUNCTIONS IN SCHEMA codex_reader FROM PUBLIC;

DO $$
BEGIN
    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'anon') THEN
        EXECUTE 'REVOKE ALL ON SCHEMA codex_reader FROM anon';
        EXECUTE 'REVOKE ALL ON ALL TABLES IN SCHEMA codex_reader FROM anon';
        EXECUTE 'REVOKE ALL ON ALL FUNCTIONS IN SCHEMA codex_reader FROM anon';
    END IF;

    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'authenticated') THEN
        EXECUTE 'GRANT USAGE ON SCHEMA codex_reader TO authenticated';
        EXECUTE 'GRANT SELECT ON ALL TABLES IN SCHEMA codex_reader TO authenticated';
        EXECUTE 'GRANT EXECUTE ON FUNCTION codex_reader.search_claims(TEXT, BIGINT, INTEGER) TO authenticated';
        EXECUTE 'GRANT EXECUTE ON FUNCTION codex_reader.obligation_check(TEXT, BIGINT, BOOLEAN) TO authenticated';
        EXECUTE 'GRANT EXECUTE ON FUNCTION codex_reader.status_breakdown(BIGINT) TO authenticated';
    END IF;

    IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'service_role') THEN
        EXECUTE 'GRANT USAGE, CREATE ON SCHEMA codex_reader TO service_role';
        EXECUTE 'GRANT ALL PRIVILEGES ON ALL TABLES IN SCHEMA codex_reader TO service_role';
        EXECUTE 'GRANT ALL PRIVILEGES ON ALL SEQUENCES IN SCHEMA codex_reader TO service_role';
        EXECUTE 'GRANT EXECUTE ON ALL FUNCTIONS IN SCHEMA codex_reader TO service_role';
    END IF;
END
$$;

DO $$
DECLARE
    tbl TEXT;
BEGIN
    FOREACH tbl IN ARRAY ARRAY[
        'snapshots',
        'terms',
        'claims',
        'edges',
        'evidence',
        'blobs',
        'files',
        'rungs',
        'reading_steps',
        'rung_micro_steps',
        'open_obligations',
        'claim_map_links',
        'atlas_passages',
        'atlas_sections',
        'changelog_entries',
        'provenance_entries',
        'tfqm_records',
        'wall_assets',
        'corpus_docs'
    ]
    LOOP
        EXECUTE format('ALTER TABLE codex_reader.%I ENABLE ROW LEVEL SECURITY', tbl);
        IF EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'authenticated') THEN
            EXECUTE format('DROP POLICY IF EXISTS authenticated_select_%I ON codex_reader.%I', tbl, tbl);
            EXECUTE format(
                'CREATE POLICY authenticated_select_%I ON codex_reader.%I FOR SELECT TO authenticated USING ((SELECT auth.uid()) IS NOT NULL)',
                tbl,
                tbl
            );
        END IF;
    END LOOP;
END
$$;

-- Private Storage bucket policy for `codex-reader` (applied only when Supabase storage schema exists)
DO $$
BEGIN
    IF EXISTS (
        SELECT 1
        FROM information_schema.tables
        WHERE table_schema = 'storage' AND table_name = 'objects'
    ) AND EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'authenticated') THEN
        EXECUTE 'DROP POLICY IF EXISTS codex_reader_authenticated_read ON storage.objects';
        EXECUTE $pol$
            CREATE POLICY codex_reader_authenticated_read
            ON storage.objects
            FOR SELECT
            TO authenticated
            USING (bucket_id = 'codex-reader' AND (SELECT auth.uid()) IS NOT NULL)
        $pol$;
    END IF;
END
$$;
