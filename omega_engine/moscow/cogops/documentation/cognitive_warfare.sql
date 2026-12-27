-- PostgreSQL database dump: cognitive_warfare
-- Date: 2026-03-13T19:09:18.422735
-- Host: 34.28.15.236:5432

-- Extensions
CREATE EXTENSION IF NOT EXISTS "google_vacuum_mgmt";

CREATE SCHEMA IF NOT EXISTS "google_vacuum_mgmt";

-- Tables

CREATE TABLE IF NOT EXISTS "public"."actor_aliases" (
    "actor_id" uuid NOT NULL,
    "alias" character varying(255) NOT NULL
);

CREATE TABLE IF NOT EXISTS "public"."actors" (
    "actor_id" uuid NOT NULL
);

CREATE TABLE IF NOT EXISTS "public"."analysis_anchors" (
    "interaction_id" uuid NOT NULL,
    "the_anchor" text NOT NULL
);

CREATE TABLE IF NOT EXISTS "public"."analysis_cognitive_tears" (
    "interaction_id" uuid NOT NULL,
    "identify_the_tear" text NOT NULL
);

CREATE TABLE IF NOT EXISTS "public"."analysis_self_deception" (
    "interaction_id" uuid NOT NULL,
    "self_deception_vector" text NOT NULL
);

CREATE TABLE IF NOT EXISTS "public"."interaction_logs" (
    "interaction_id" uuid NOT NULL,
    "log_content" text NOT NULL
);

CREATE TABLE IF NOT EXISTS "public"."interaction_participants" (
    "interaction_id" uuid NOT NULL,
    "source_actor_id" uuid,
    "target_actor_id" uuid
);

CREATE TABLE IF NOT EXISTS "public"."interaction_tactics" (
    "interaction_id" uuid NOT NULL,
    "vector_id" uuid NOT NULL
);

CREATE TABLE IF NOT EXISTS "public"."interactions" (
    "interaction_id" uuid NOT NULL,
    "occurred_at" timestamp with time zone DEFAULT CURRENT_TIMESTAMP NOT NULL
);

CREATE TABLE IF NOT EXISTS "public"."manipulation_vectors" (
    "vector_id" uuid NOT NULL,
    "vector_name" character varying(255) NOT NULL
);

CREATE TABLE IF NOT EXISTS "public"."observed_behaviors" (
    "interaction_id" uuid NOT NULL,
    "target_behavior" text NOT NULL
);

CREATE TABLE IF NOT EXISTS "public"."vector_descriptions" (
    "vector_id" uuid NOT NULL,
    "description" text NOT NULL
);

-- Primary keys and unique constraints
ALTER TABLE "public"."actor_aliases" ADD CONSTRAINT "actor_aliases_pkey" PRIMARY KEY (actor_id);
ALTER TABLE "public"."actors" ADD CONSTRAINT "actors_pkey" PRIMARY KEY (actor_id);
ALTER TABLE "public"."analysis_anchors" ADD CONSTRAINT "analysis_anchors_pkey" PRIMARY KEY (interaction_id);
ALTER TABLE "public"."analysis_cognitive_tears" ADD CONSTRAINT "analysis_cognitive_tears_pkey" PRIMARY KEY (interaction_id);
ALTER TABLE "public"."analysis_self_deception" ADD CONSTRAINT "analysis_self_deception_pkey" PRIMARY KEY (interaction_id);
ALTER TABLE "public"."interaction_logs" ADD CONSTRAINT "interaction_logs_pkey" PRIMARY KEY (interaction_id);
ALTER TABLE "public"."interaction_participants" ADD CONSTRAINT "interaction_participants_pkey" PRIMARY KEY (interaction_id);
ALTER TABLE "public"."interaction_tactics" ADD CONSTRAINT "interaction_tactics_pkey" PRIMARY KEY (interaction_id, vector_id);
ALTER TABLE "public"."interactions" ADD CONSTRAINT "interactions_pkey" PRIMARY KEY (interaction_id);
ALTER TABLE "public"."manipulation_vectors" ADD CONSTRAINT "manipulation_vectors_pkey" PRIMARY KEY (vector_id);
ALTER TABLE "public"."manipulation_vectors" ADD CONSTRAINT "manipulation_vectors_vector_name_key" UNIQUE (vector_name);
ALTER TABLE "public"."observed_behaviors" ADD CONSTRAINT "observed_behaviors_pkey" PRIMARY KEY (interaction_id);
ALTER TABLE "public"."vector_descriptions" ADD CONSTRAINT "vector_descriptions_pkey" PRIMARY KEY (vector_id);

-- Foreign keys
ALTER TABLE "public"."actor_aliases" ADD CONSTRAINT "actor_aliases_actor_id_fkey" FOREIGN KEY ("actor_id") REFERENCES "public"."actors" ("actor_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "public"."analysis_anchors" ADD CONSTRAINT "analysis_anchors_interaction_id_fkey" FOREIGN KEY ("interaction_id") REFERENCES "public"."interactions" ("interaction_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "public"."analysis_cognitive_tears" ADD CONSTRAINT "analysis_cognitive_tears_interaction_id_fkey" FOREIGN KEY ("interaction_id") REFERENCES "public"."interactions" ("interaction_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "public"."analysis_self_deception" ADD CONSTRAINT "analysis_self_deception_interaction_id_fkey" FOREIGN KEY ("interaction_id") REFERENCES "public"."interactions" ("interaction_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "public"."interaction_logs" ADD CONSTRAINT "interaction_logs_interaction_id_fkey" FOREIGN KEY ("interaction_id") REFERENCES "public"."interactions" ("interaction_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "public"."interaction_participants" ADD CONSTRAINT "interaction_participants_target_actor_id_fkey" FOREIGN KEY ("target_actor_id") REFERENCES "public"."actors" ("actor_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "public"."interaction_participants" ADD CONSTRAINT "interaction_participants_source_actor_id_fkey" FOREIGN KEY ("source_actor_id") REFERENCES "public"."actors" ("actor_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "public"."interaction_participants" ADD CONSTRAINT "interaction_participants_interaction_id_fkey" FOREIGN KEY ("interaction_id") REFERENCES "public"."interactions" ("interaction_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "public"."interaction_tactics" ADD CONSTRAINT "interaction_tactics_interaction_id_fkey" FOREIGN KEY ("interaction_id") REFERENCES "public"."interactions" ("interaction_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "public"."interaction_tactics" ADD CONSTRAINT "interaction_tactics_vector_id_fkey" FOREIGN KEY ("vector_id") REFERENCES "public"."manipulation_vectors" ("vector_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "public"."observed_behaviors" ADD CONSTRAINT "observed_behaviors_interaction_id_fkey" FOREIGN KEY ("interaction_id") REFERENCES "public"."interactions" ("interaction_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "public"."vector_descriptions" ADD CONSTRAINT "vector_descriptions_vector_id_fkey" FOREIGN KEY ("vector_id") REFERENCES "public"."manipulation_vectors" ("vector_id") ON UPDATE NO ACTION ON DELETE NO ACTION;

-- Table data

-- public.actor_aliases: empty

-- public.actors: empty

-- public.analysis_anchors: empty

-- public.analysis_cognitive_tears: empty

-- public.analysis_self_deception: empty

-- public.interaction_logs: empty

-- public.interaction_participants: empty

-- public.interaction_tactics: empty

-- public.interactions: empty

-- public.manipulation_vectors: empty

-- public.observed_behaviors: empty

-- public.vector_descriptions: empty

-- Functions and procedures
CREATE OR REPLACE FUNCTION google_vacuum_mgmt._pg_raise_and_return(severity text, header text, body text)
 RETURNS text
 LANGUAGE plpgsql
 IMMUTABLE PARALLEL SAFE
AS $function$
  BEGIN
    IF pg_catalog.current_setting('google_vacuum_mgmt.test_hook', true) IS NOT NULL AND pg_catalog.current_setting('google_vacuum_mgmt.test_hook') = 'long_running_transaction' AND body LIKE 'SELECT pg_catalog.pg_terminate_backend%' THEN
      RETURN '';
    END IF;
    IF pg_catalog.current_setting('google_vacuum_mgmt.test_hook', true) IS NOT NULL AND pg_catalog.current_setting('google_vacuum_mgmt.test_hook') != 'off' AND body LIKE 'Transaction ID Utilization%' THEN
      RETURN '';
    END IF;
    IF severity = 'EXCEPTION' THEN
      RAISE EXCEPTION 'google_vacuum_mgmt(%): % - %', current_user, header, body;
    ELSIF severity = 'WARNING' THEN
      RAISE WARNING 'google_vacuum_mgmt(%): % - %', current_user, header, body;
    ELSIF severity = 'NOTICE' THEN
      RAISE NOTICE 'google_vacuum_mgmt(%): % - %', current_user, header, body;
    ELSIF severity = 'LOG' THEN
      RAISE LOG 'google_vacuum_mgmt(%): % - %', current_user, header, body;
    END IF;
    RETURN body;
  END
$function$
;

CREATE OR REPLACE FUNCTION google_vacuum_mgmt._pg_unblock_vacuum_inactive_replication_slot(txids_left_to_wraparound_threshold real, max_transaction bigint)
 RETURNS TABLE(issue_description text, query text, recommendation text, insights text)
 LANGUAGE plpgsql
 IMMUTABLE PARALLEL SAFE
AS $function$
  DECLARE
    num_blockers INT;
  BEGIN
    -- Restricting extension usage based on `cloudsql.enable_google_vacuum_mgmt` flag
    IF NOT pg_catalog.current_setting('cloudsql.enable_google_vacuum_mgmt', true)::BOOLEAN THEN
      RAISE EXCEPTION 'Vacuum management capability is not enabled';
    END IF;

    SELECT COUNT(*) FROM pg_catalog.pg_replication_slots WHERE age(xmin) > max_transaction - txids_left_to_wraparound_threshold INTO num_blockers;

    IF num_blockers > 0 THEN
      RETURN QUERY
      WITH
        blockers AS (
          SELECT slot_name, age(xmin) AS age
          FROM pg_catalog.pg_replication_slots
          WHERE age(xmin) > max_transaction - txids_left_to_wraparound_threshold
        )
      SELECT google_vacuum_mgmt._pg_raise_and_return('LOG', 'Blocker Description', 'Cloud SQL for PostgreSQL has detected that one of your replication setups is delayed or broken, which is blocking VACUUM. Fix the replication lag or drop replication slots that are no longer needed.') AS issue_description,
            google_vacuum_mgmt._pg_raise_and_return('LOG', 'Unblocking Query', 'For broken replication setup - SELECT pg_catalog.pg_drop_replication_slot(''' || slot_name || ''');') AS query,
            google_vacuum_mgmt._pg_raise_and_return('LOG', 'Recommendation', 'Check that the replica is not disabled using https://cloud.google.com/sql/docs/postgres/replication/manage-replicas. If the replica is disabled, enable it again. If the replication lag is high, troubleshoot it using https://cloud.google.com/sql/docs/postgres/replication/replication-lag.') AS recommendation,
            google_vacuum_mgmt._pg_raise_and_return('LOG', 'Insights', 'Transaction ID Utilization: '|| TRUNC(age * 100.0 / max_transaction, 2) || '%') AS insights
      FROM blockers;
    END IF;
    RETURN;
  END
$function$
;

CREATE OR REPLACE FUNCTION google_vacuum_mgmt._pg_unblock_vacuum_long_running_transaction_on_replica(txids_left_to_wraparound_threshold real, max_transaction bigint)
 RETURNS TABLE(issue_description text, query text, recommendation text, insights text)
 LANGUAGE plpgsql
 IMMUTABLE PARALLEL SAFE
AS $function$
  DECLARE
    num_blockers INT;
  BEGIN
    -- Restricting extension usage based on `cloudsql.enable_google_vacuum_mgmt` flag
    IF NOT pg_catalog.current_setting('cloudsql.enable_google_vacuum_mgmt', true)::BOOLEAN THEN
      RAISE EXCEPTION 'Vacuum management capability is not enabled';
    END IF;

    SELECT COUNT(*) FROM pg_catalog.pg_stat_replication WHERE age(backend_xmin) > max_transaction - txids_left_to_wraparound_threshold INTO num_blockers;

    IF num_blockers > 0 THEN
      RETURN QUERY
      WITH
        blockers AS (
          SELECT application_name, client_addr, age(backend_xmin) AS age
          FROM pg_catalog.pg_stat_replication
          WHERE age(backend_xmin) > max_transaction - txids_left_to_wraparound_threshold
        )
      SELECT google_vacuum_mgmt._pg_raise_and_return('LOG', 'Blocker Description', 'Cloud SQL for PostgreSQL has detected that VACUUM might be blocked due to long-running transactions on the replica. Run the same function on any replicas with hot_standby_feedback set to ON to detect blockers.') AS issue_description,
            google_vacuum_mgmt._pg_raise_and_return('LOG', 'Unblocking Query', 'Execute on ' || application_name || ' - SELECT google_vacuum_mgmt.pg_fix_wraparound();') AS query,
            google_vacuum_mgmt._pg_raise_and_return('LOG', 'Recommendation', 'Long-running transactions on replicas with hot_standby_feedback can also block VACUUM in the primary instance.') AS recommendation,
            google_vacuum_mgmt._pg_raise_and_return('LOG', 'Insights', 'Transaction ID Utilization: '|| TRUNC(age * 100.0 / max_transaction, 2) || '%') AS insights
      FROM blockers;
    END IF;
    RETURN;
  END
$function$
;

CREATE OR REPLACE FUNCTION google_vacuum_mgmt._pg_unblock_vacuum_long_running_transactions(txids_left_to_wraparound_threshold real, max_transaction bigint)
 RETURNS TABLE(issue_description text, query text, recommendation text, insights text)
 LANGUAGE plpgsql
 IMMUTABLE PARALLEL SAFE
AS $function$
  DECLARE
    num_blockers INT;
  BEGIN
    -- Restricting extension usage based on `cloudsql.enable_google_vacuum_mgmt` flag
    IF NOT pg_catalog.current_setting('cloudsql.enable_google_vacuum_mgmt', true)::BOOLEAN THEN
      RAISE EXCEPTION 'Vacuum management capability is not enabled';
    END IF;

    SELECT COUNT(*) FROM pg_catalog.pg_stat_activity WHERE state != 'idle' AND age(backend_xid) IS NOT NULL AND age(backend_xmin) > max_transaction - txids_left_to_wraparound_threshold INTO num_blockers;

    IF num_blockers > 0 THEN
      RETURN QUERY
      WITH
        blockers AS (
          SELECT pid, age(backend_xmin) AS age
          FROM pg_catalog.pg_stat_activity
          WHERE state != 'idle' AND age(backend_xid) IS NOT NULL AND age(backend_xmin) > max_transaction - txids_left_to_wraparound_threshold
        )
      SELECT google_vacuum_mgmt._pg_raise_and_return('LOG', 'Blocker Description', 'Cloud SQL for PostgreSQL has detected a long-running transaction on your instance which is blocking VACUUM. Monitor the transaction ID utilization and cancel the query, if needed.') AS issue_description,
            google_vacuum_mgmt._pg_raise_and_return('LOG', 'Unblocking Query', 'SELECT pg_catalog.pg_terminate_backend(' || pid || ');') AS query,
            google_vacuum_mgmt._pg_raise_and_return('LOG', 'Recommendation', 'Consider setting up the statement_timeout and idle_in_transaction_session_timeout flags to timeout and terminate any long-running statements or idle sessions with open transactions respectively.') AS recommendation,
            google_vacuum_mgmt._pg_raise_and_return('LOG', 'Insights', 'Transaction ID Utilization: '|| TRUNC(age * 100.0 / max_transaction, 2) || '%') AS insights
      FROM blockers;
    END IF;
    RETURN;
  END
$function$
;

CREATE OR REPLACE FUNCTION google_vacuum_mgmt._pg_unblock_vacuum_prepared_transactions(txids_left_to_wraparound_threshold real, max_transaction bigint)
 RETURNS TABLE(issue_description text, query text, recommendation text, insights text)
 LANGUAGE plpgsql
 IMMUTABLE PARALLEL SAFE
AS $function$
  DECLARE
    num_blockers INT;
  BEGIN
    -- Restricting extension usage based on `cloudsql.enable_google_vacuum_mgmt` flag
    IF NOT pg_catalog.current_setting('cloudsql.enable_google_vacuum_mgmt', true)::BOOLEAN THEN
      RAISE EXCEPTION 'Vacuum management capability is not enabled';
    END IF;

    SELECT COUNT(*) FROM pg_catalog.pg_prepared_xacts WHERE age(transaction) > max_transaction - txids_left_to_wraparound_threshold INTO num_blockers;

    IF num_blockers > 0 THEN
      RETURN QUERY
      WITH
        blockers AS (
          SELECT gid, owner, age(transaction) AS age
          FROM pg_catalog.pg_prepared_xacts
          WHERE age(transaction) > max_transaction - txids_left_to_wraparound_threshold
        )
      SELECT google_vacuum_mgmt._pg_raise_and_return('LOG', 'Blocker Description', 'Cloud SQL for PostgreSQL has detected an open prepared transaction on your instance which is blocking VACUUM. Monitor the transaction ID utilization and commit or rollback the transaction, as needed.') AS issue_description,
            google_vacuum_mgmt._pg_raise_and_return('LOG', 'Unblocking Query', 'ROLLBACK PREPARED ''' || gid || '''; or COMMIT PREPARED ''' || gid || ''';') AS query,
            google_vacuum_mgmt._pg_raise_and_return('LOG', 'Recommendation', 'To commit a prepared transaction, connect as the same user that originally executed the transaction: ' || owner) AS recommendation,
            google_vacuum_mgmt._pg_raise_and_return('LOG', 'Insights', 'Transaction ID Utilization: '|| TRUNC(age * 100.0 / max_transaction, 2) || '%') AS insights
      FROM blockers;
    END IF;
    RETURN;
  END
$function$
;

CREATE OR REPLACE FUNCTION google_vacuum_mgmt.pg_fix_wraparound()
 RETURNS TABLE(issue_description text, query text, recommendation text, insights text)
 LANGUAGE plpgsql
 IMMUTABLE PARALLEL SAFE
AS $function$
  DECLARE
    oldest_running_xact_left BIGINT;
    oldest_running_xact_age BIGINT;
    oldest_prepared_xact_left BIGINT;
    oldest_prepared_xact_age BIGINT;
    oldest_replication_slot_left BIGINT;
    oldest_replication_slot_age BIGINT;
    oldest_replica_xact_left BIGINT;
    oldest_replica_xact_age BIGINT;
    wraparound_threshold_ratio NUMERIC;
    txids_left_to_wraparound_threshold NUMERIC;

    max_transaction BIGINT;

  BEGIN
    -- Restricting extension usage based on `cloudsql.enable_google_vacuum_mgmt` flag
    IF NOT pg_catalog.current_setting('cloudsql.enable_google_vacuum_mgmt', true)::BOOLEAN THEN
      RAISE EXCEPTION 'Vacuum management capability is not enabled';
    END IF;

    max_transaction := (1::BIGINT << 31);

    -- Calculating the transaction age and transactions left for the oldest running transactions
    SELECT max(age(backend_xmin)) FROM pg_catalog.pg_stat_activity  WHERE state != 'idle' INTO oldest_running_xact_age;
    SELECT max_transaction - oldest_running_xact_age INTO oldest_running_xact_left;

    -- Calculating the transaction age and transactions left for the oldest pending prepared transactions
    SELECT max(age(transaction)) FROM pg_catalog.pg_prepared_xacts INTO oldest_prepared_xact_age;
    SELECT max_transaction - oldest_prepared_xact_age INTO oldest_prepared_xact_left;

    -- Calculating the oldest transaction which cannot be frozen because of inactive replication slots
    SELECT max(greatest(age(catalog_xmin),age(xmin))) FROM pg_catalog.pg_replication_slots INTO oldest_replication_slot_age;
    SELECT max_transaction - oldest_replication_slot_age INTO oldest_replication_slot_left;

    -- Calculating the oldest transaction which cannot be frozen because of long-running transaction on replica
    SELECT max(age(backend_xmin)) FROM pg_catalog.pg_stat_replication INTO oldest_replica_xact_age;
    SELECT max_transaction - oldest_replica_xact_age INTO oldest_replica_xact_left;

    -- Setting default value (80%) of the wraparound threshold, if the internal flag `google_vacuum_mgmt.wraparound_threshold` is not set
    IF pg_catalog.current_setting('google_vacuum_mgmt.wraparound_threshold', true) IS NULL THEN
      wraparound_threshold_ratio := 0.8;
    ELSE
      wraparound_threshold_ratio := pg_catalog.current_setting('google_vacuum_mgmt.wraparound_threshold')::NUMERIC;
    END IF;

    -- Computing the number of transaction IDs left at which this function will begin alerting about unblocking transactions
    txids_left_to_wraparound_threshold := (1 - wraparound_threshold_ratio) * max_transaction;

    -- Only for pg_regress testing
    IF pg_catalog.current_setting('google_vacuum_mgmt.test_hook', true) IS NOT NULL AND pg_catalog.current_setting('google_vacuum_mgmt.test_hook') = 'long_running_transaction' THEN
      oldest_running_xact_left := 100000000;
      oldest_running_xact_age := max_transaction - oldest_running_xact_left;
    END IF;

    IF pg_catalog.current_setting('google_vacuum_mgmt.test_hook', true) IS NOT NULL AND pg_catalog.current_setting('google_vacuum_mgmt.test_hook') = 'prepared_transaction' THEN
      oldest_prepared_xact_left := 100000000;
      oldest_prepared_xact_age := max_transaction - oldest_prepared_xact_left;
    END IF;

    -- Scenario 1: Long-running transactions
    IF oldest_running_xact_left < txids_left_to_wraparound_threshold THEN
      -- Detect the pid to terminate to unblock vacuum through pg_catalog.pg_stat_activity view and add a row to result set with the blocker
      RETURN QUERY
        SELECT * FROM google_vacuum_mgmt._pg_unblock_vacuum_long_running_transactions(txids_left_to_wraparound_threshold, max_transaction);
    END IF;

    -- Scenario 2: Open prepared transactions
    IF oldest_prepared_xact_left < txids_left_to_wraparound_threshold THEN
      -- Detect the prepared transaction to commit or rollback to unblock vacuum through pg_catalog.pg_prepared_xacts view and add a row to result set with the blocker
      RETURN QUERY
        SELECT * FROM google_vacuum_mgmt._pg_unblock_vacuum_prepared_transactions(txids_left_to_wraparound_threshold, max_transaction);
    END IF;

    -- Scenario 3: Inactive replication slots
    IF oldest_replication_slot_left < txids_left_to_wraparound_threshold THEN
      -- Detect the replication slot which has become inactive to unblock vacuum through pg_catalog.pg_replication_slots view and add a row to result set with the blocker
      RETURN QUERY
        SELECT * FROM google_vacuum_mgmt._pg_unblock_vacuum_inactive_replication_slot(txids_left_to_wraparound_threshold, max_transaction);
    END IF;

    -- Scenario 4: Long-running transaction on replica
    IF oldest_replica_xact_left < txids_left_to_wraparound_threshold THEN
      -- Detect the replica on which the long-running transaction is running to be able to take action to unblock vacuum through pg_catalog.pg_replication_slots view and add a row to result set with the blocker
      RETURN QUERY
        SELECT * FROM google_vacuum_mgmt._pg_unblock_vacuum_inactive_replication_slot(txids_left_to_wraparound_threshold, max_transaction);
    END IF;
    RETURN;
  END;
$function$
;

