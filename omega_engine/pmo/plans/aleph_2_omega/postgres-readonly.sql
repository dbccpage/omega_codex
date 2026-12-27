-- Run separately in OMEGA_CODEX and omega_library with read access.
BEGIN TRANSACTION READ ONLY;
SET LOCAL statement_timeout = '30s';
SELECT current_database(),current_user,current_setting('server_version');
SELECT extname,extversion FROM pg_extension WHERE extname='vector';
SELECT schemaname,relname,n_live_tup AS estimated_rows,last_analyze,last_autoanalyze
FROM pg_stat_user_tables ORDER BY 1,2;
SELECT table_schema,table_name,column_name,udt_name,is_nullable
FROM information_schema.columns WHERE table_schema NOT IN ('pg_catalog','information_schema')
AND (table_schema IN ('codex_derivations','omega_memory') OR udt_name='vector'
OR column_name ~* '(claim|revision|edition|receipt|dag_id|embedding|retriev|session)')
ORDER BY 1,2,3;
SELECT schemaname,tablename,indexname,indexdef FROM pg_indexes
WHERE schemaname NOT IN ('pg_catalog','information_schema') ORDER BY 1,2,3;
SELECT n.nspname,c.relname,k.conname,pg_get_constraintdef(k.oid)
FROM pg_constraint k JOIN pg_class c ON c.oid=k.conrelid JOIN pg_namespace n ON n.oid=c.relnamespace
WHERE n.nspname IN ('codex_derivations','omega_memory') ORDER BY 1,2,3;
ROLLBACK;
