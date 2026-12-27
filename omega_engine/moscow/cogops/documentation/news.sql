-- PostgreSQL database dump: news
-- Date: 2026-03-13T19:09:21.792394
-- Host: 34.28.15.236:5432

-- Extensions
CREATE EXTENSION IF NOT EXISTS "dblink";
CREATE EXTENSION IF NOT EXISTS "google_vacuum_mgmt";
CREATE EXTENSION IF NOT EXISTS "vector";

CREATE SCHEMA IF NOT EXISTS "google_vacuum_mgmt";
CREATE SCHEMA IF NOT EXISTS "news";

-- Sequences
CREATE SEQUENCE IF NOT EXISTS "news"."argument_assessments_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "news"."argument_links_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "news"."argument_schemes_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
SELECT setval('news.argument_schemes_id_seq', 8, true);
CREATE SEQUENCE IF NOT EXISTS "news"."claim_components_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "news"."claim_mention_relations_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "news"."claim_mentions_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "news"."claim_scores_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
SELECT setval('news.claim_scores_id_seq', 30, true);
CREATE SEQUENCE IF NOT EXISTS "news"."claims_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
SELECT setval('news.claims_id_seq', 30, true);
CREATE SEQUENCE IF NOT EXISTS "news"."extraction_runs_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "news"."fallacies_fallacy_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
SELECT setval('news.fallacies_fallacy_id_seq', 15, true);
CREATE SEQUENCE IF NOT EXISTS "news"."proposition_clusters_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "news"."proposition_relations_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "news"."propositions_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "news"."raw_scrapes_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
SELECT setval('news.raw_scrapes_id_seq', 10, true);
CREATE SEQUENCE IF NOT EXISTS "news"."scheme_cq_evaluations_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "news"."scheme_critical_questions_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 2147483647 START 1 CACHE 1 NO CYCLE;
SELECT setval('news.scheme_critical_questions_id_seq', 27, true);
CREATE SEQUENCE IF NOT EXISTS "news"."scheme_instances_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
CREATE SEQUENCE IF NOT EXISTS "news"."site_scrape_urls_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
SELECT setval('news.site_scrape_urls_id_seq', 14, true);
CREATE SEQUENCE IF NOT EXISTS "news"."speech_acts_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
SELECT setval('news.speech_acts_id_seq', 23, true);
CREATE SEQUENCE IF NOT EXISTS "news"."subclaims_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
SELECT setval('news.subclaims_id_seq', 30, true);
CREATE SEQUENCE IF NOT EXISTS "news"."text_blobs_id_seq" INCREMENT 1 MINVALUE 1 MAXVALUE 9223372036854775807 START 1 CACHE 1 NO CYCLE;
SELECT setval('news.text_blobs_id_seq', 10, true);

-- Tables

CREATE TABLE IF NOT EXISTS "news"."actor_aliases" (
    "actor_alias_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "actor_id" uuid NOT NULL,
    "alias_text" text NOT NULL,
    "alias_norm" text,
    "language" character varying(10),
    "source_hint" text,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."actor_profiles" (
    "actor_id" uuid NOT NULL,
    "bio" text,
    "image_url" text,
    "wikipedia_url" text,
    "twitter_handle" text,
    "updated_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."actor_scores" (
    "actor_score_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "actor_id" uuid NOT NULL,
    "score_type" text NOT NULL,
    "score_value" numeric NOT NULL,
    "score_window" text,
    "window_start" date,
    "window_end" date,
    "article_count" integer,
    "component_scores" jsonb,
    "rationale" text,
    "llm_model" text NOT NULL,
    "prompt_version" text NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."actor_source_affiliations" (
    "actor_id" uuid NOT NULL,
    "source_id" uuid NOT NULL,
    "affiliation_role" text DEFAULT 'author'::text NOT NULL,
    "start_date" date,
    "end_date" date,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."actors" (
    "actor_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "actor_type" text NOT NULL,
    "canonical_name" text NOT NULL,
    "country" character varying(3),
    "description" text,
    "wikidata_id" text,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."argument_assessments" (
    "id" bigint DEFAULT nextval('news.argument_assessments_id_seq'::regclass) NOT NULL,
    "argument_link_id" bigint NOT NULL,
    "assessment_type" text NOT NULL,
    "assessment_value" double precision NOT NULL,
    "evaluator_notes" text,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."argument_link_fallacies" (
    "argument_link_id" bigint NOT NULL,
    "fallacy_id" bigint NOT NULL,
    "confidence" numeric,
    "notes" text,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."argument_links" (
    "id" bigint DEFAULT nextval('news.argument_links_id_seq'::regclass) NOT NULL,
    "site_scrape_url_id" bigint NOT NULL,
    "extraction_run_id" bigint,
    "premise_claim_mention_id" bigint NOT NULL,
    "conclusion_claim_mention_id" bigint NOT NULL,
    "link_type" text NOT NULL,
    "warrant_text" text,
    "confidence" numeric,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."argument_schemes" (
    "id" integer DEFAULT nextval('news.argument_schemes_id_seq'::regclass) NOT NULL,
    "scheme_name" text NOT NULL,
    "description" text NOT NULL,
    "scheme_type" text NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "updated_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."claim_components" (
    "id" bigint DEFAULT nextval('news.claim_components_id_seq'::regclass) NOT NULL,
    "parent_claim_mention_id" bigint NOT NULL,
    "child_claim_mention_id" bigint NOT NULL,
    "component_type" text NOT NULL,
    "component_index" integer NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."claim_mention_relations" (
    "id" bigint DEFAULT nextval('news.claim_mention_relations_id_seq'::regclass) NOT NULL,
    "proposition_relation_id" bigint NOT NULL,
    "source_claim_mention_id" bigint NOT NULL,
    "target_claim_mention_id" bigint NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."claim_mentions" (
    "id" bigint DEFAULT nextval('news.claim_mentions_id_seq'::regclass) NOT NULL,
    "site_scrape_url_id" bigint NOT NULL,
    "extraction_run_id" bigint,
    "text_blob_id" bigint,
    "proposition_id" bigint,
    "claim_text" text NOT NULL,
    "claim_index" integer NOT NULL,
    "span_start" integer,
    "span_end" integer,
    "source_role" text,
    "speaker" text,
    "evidence_fragments" jsonb,
    "ambiguity_flags" jsonb,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "speaker_actor_id" uuid,
    "speech_act_id" bigint
);

CREATE TABLE IF NOT EXISTS "news"."claim_scores" (
    "id" bigint DEFAULT nextval('news.claim_scores_id_seq'::regclass) NOT NULL,
    "claim_id" bigint NOT NULL,
    "bullshit_score" numeric NOT NULL,
    "component_scores" jsonb,
    "evidence" jsonb,
    "score_explanation" text NOT NULL,
    "llm_model" text NOT NULL,
    "prompt_version" text NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "extraction_run_id" bigint
);

CREATE TABLE IF NOT EXISTS "news"."claims" (
    "id" bigint DEFAULT nextval('news.claims_id_seq'::regclass) NOT NULL,
    "site_scrape_url_id" bigint NOT NULL,
    "claim_text" text NOT NULL,
    "claim_index" integer NOT NULL,
    "claim_type" text,
    "source_role" text,
    "speaker" text,
    "evidence_fragments" jsonb,
    "llm_model" text NOT NULL,
    "prompt_version" text NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."document_actor_mentions" (
    "id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "document_id" uuid NOT NULL,
    "actor_id" uuid NOT NULL,
    "mention_text" text NOT NULL,
    "char_start" integer,
    "char_end" integer,
    "mention_type" text DEFAULT 'named'::text NOT NULL,
    "is_speaker" boolean DEFAULT false NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."document_authors" (
    "document_id" uuid NOT NULL,
    "actor_id" uuid NOT NULL,
    "author_order" integer DEFAULT 1 NOT NULL,
    "author_role" text DEFAULT 'author'::text NOT NULL,
    "byline_text" text,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."document_scores" (
    "document_score_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "document_id" uuid NOT NULL,
    "score_type" text NOT NULL,
    "score_value" numeric NOT NULL,
    "component_scores" jsonb,
    "evidence" jsonb,
    "explanation" text,
    "llm_model" text NOT NULL,
    "prompt_version" text NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."documents" (
    "document_id" uuid NOT NULL,
    "source_id" uuid NOT NULL,
    "title" text NOT NULL,
    "content" text,
    "summary" text,
    "url" text NOT NULL,
    "content_hash" character varying(64) NOT NULL,
    "language" character varying(10) DEFAULT 'en'::character varying NOT NULL,
    "authors" "text"[],
    "tags" "text"[],
    "published_at" timestamp with time zone,
    "ingested_at" timestamp with time zone DEFAULT now() NOT NULL,
    "drive_h" numeric,
    "drive_f" numeric,
    "drive_d" numeric,
    "is_processed" boolean DEFAULT false NOT NULL,
    "processing_errors" jsonb
);

CREATE TABLE IF NOT EXISTS "news"."extraction_runs" (
    "id" bigint DEFAULT nextval('news.extraction_runs_id_seq'::regclass) NOT NULL,
    "site_scrape_url_id" bigint NOT NULL,
    "text_blob_id" bigint,
    "pipeline_name" text DEFAULT 'default'::text NOT NULL,
    "pipeline_version" text NOT NULL,
    "llm_model" text NOT NULL,
    "prompt_version" text NOT NULL,
    "parameters" jsonb,
    "status" text DEFAULT 'done'::text NOT NULL,
    "error_message" text,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."fallacies" (
    "fallacy_id" bigint DEFAULT nextval('news.fallacies_fallacy_id_seq'::regclass) NOT NULL,
    "name" text NOT NULL,
    "description" text NOT NULL,
    "example" text,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."proposition_cluster_members" (
    "cluster_id" integer NOT NULL,
    "proposition_id" bigint NOT NULL,
    "distance_to_centroid" double precision,
    "joined_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."proposition_clusters" (
    "id" integer DEFAULT nextval('news.proposition_clusters_id_seq'::regclass) NOT NULL,
    "cluster_name" text NOT NULL,
    "description" text,
    "centroid_embedding" "vector",
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "updated_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."proposition_relations" (
    "id" bigint DEFAULT nextval('news.proposition_relations_id_seq'::regclass) NOT NULL,
    "source_proposition_id" bigint NOT NULL,
    "target_proposition_id" bigint NOT NULL,
    "relation_type" text NOT NULL,
    "confidence" double precision NOT NULL,
    "extraction_run_id" bigint,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."propositions" (
    "id" bigint DEFAULT nextval('news.propositions_id_seq'::regclass) NOT NULL,
    "canonical_text" text NOT NULL,
    "normalized_text" text,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "embedding" "vector"
);

CREATE TABLE IF NOT EXISTS "news"."quote_claim_links" (
    "quote_id" uuid NOT NULL,
    "claim_mention_id" bigint NOT NULL,
    "relation_type" text DEFAULT 'illustrates'::text NOT NULL,
    "confidence" double precision,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."quote_mentions" (
    "id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "document_id" uuid NOT NULL,
    "speaker_actor_id" uuid,
    "extraction_run_id" bigint,
    "quote_text" text NOT NULL,
    "context_before" text,
    "context_after" text,
    "char_start" integer,
    "char_end" integer,
    "quote_type" text DEFAULT 'direct'::text NOT NULL,
    "confidence" double precision,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."raw_scrapes" (
    "id" bigint DEFAULT nextval('news.raw_scrapes_id_seq'::regclass) NOT NULL,
    "site_scrape_url_id" bigint NOT NULL,
    "scraped" text NOT NULL,
    "status" text DEFAULT 'pending'::text NOT NULL,
    "scraped_at" timestamp with time zone DEFAULT now() NOT NULL,
    "retry_count" integer DEFAULT 0 NOT NULL,
    "last_error_at" timestamp with time zone,
    "error_message" text,
    "scrape_engine_version" text DEFAULT 'v1'::text NOT NULL,
    "meta" jsonb
);

CREATE TABLE IF NOT EXISTS "news"."scheme_cq_evaluations" (
    "id" bigint DEFAULT nextval('news.scheme_cq_evaluations_id_seq'::regclass) NOT NULL,
    "scheme_instance_id" bigint NOT NULL,
    "critical_question_id" integer NOT NULL,
    "evaluation" text NOT NULL,
    "rationale" text,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."scheme_critical_questions" (
    "id" integer DEFAULT nextval('news.scheme_critical_questions_id_seq'::regclass) NOT NULL,
    "scheme_id" integer NOT NULL,
    "question_text" text NOT NULL,
    "question_order" integer DEFAULT 1 NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."scheme_instances" (
    "id" bigint DEFAULT nextval('news.scheme_instances_id_seq'::regclass) NOT NULL,
    "argument_link_id" bigint NOT NULL,
    "scheme_id" integer NOT NULL,
    "confidence" double precision DEFAULT 0.5 NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."site_scrape_urls" (
    "id" bigint DEFAULT nextval('news.site_scrape_urls_id_seq'::regclass) NOT NULL,
    "source_id" bigint,
    "code" text NOT NULL,
    "url" text NOT NULL,
    "status" text DEFAULT 'pending'::text NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "scrape_started_at" timestamp with time zone,
    "scraped_at" timestamp with time zone,
    "retry_count" integer DEFAULT 0 NOT NULL,
    "last_error_at" timestamp with time zone,
    "error_scraped" text,
    "uuid_source_id" uuid
);

CREATE TABLE IF NOT EXISTS "news"."source_scores" (
    "source_score_id" uuid DEFAULT gen_random_uuid() NOT NULL,
    "source_id" uuid NOT NULL,
    "score_type" text NOT NULL,
    "score_value" numeric NOT NULL,
    "evidence" jsonb,
    "llm_model" text NOT NULL,
    "prompt_version" text NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."sources" (
    "source_id" uuid NOT NULL,
    "name" character varying(255) NOT NULL,
    "code" character varying(50) NOT NULL,
    "tier" integer DEFAULT 2 NOT NULL,
    "language" character varying(10) DEFAULT 'en'::character varying NOT NULL,
    "country" character varying(3),
    "feed_url" text,
    "api_endpoint" text,
    "is_adversarial" boolean DEFAULT false NOT NULL,
    "is_active" boolean DEFAULT true NOT NULL,
    "calibration_score" numeric DEFAULT 0.5,
    "contradiction_rate" numeric DEFAULT 0.0,
    "total_documents" integer DEFAULT 0 NOT NULL,
    "last_ingested_at" timestamp with time zone,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "updated_at" timestamp with time zone
);

CREATE TABLE IF NOT EXISTS "news"."speech_acts" (
    "id" bigint DEFAULT nextval('news.speech_acts_id_seq'::regclass) NOT NULL,
    "code" text NOT NULL,
    "name" text NOT NULL,
    "description" text,
    "category" text NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."subclaims" (
    "id" bigint DEFAULT nextval('news.subclaims_id_seq'::regclass) NOT NULL,
    "claim_id" bigint NOT NULL,
    "subclaim_type" text NOT NULL,
    "subclaim_text" text NOT NULL,
    "subclaim_index" integer NOT NULL,
    "ambiguity_flags" jsonb,
    "verification_category" "text"[],
    "justification" text,
    "llm_model" text NOT NULL,
    "prompt_version" text NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL
);

CREATE TABLE IF NOT EXISTS "news"."text_blobs" (
    "id" bigint DEFAULT nextval('news.text_blobs_id_seq'::regclass) NOT NULL,
    "site_scrape_url_id" bigint NOT NULL,
    "text1_raw" text NOT NULL,
    "text2_html" text NOT NULL,
    "text3_dedup" text NOT NULL,
    "tags" jsonb NOT NULL,
    "kvp" jsonb NOT NULL,
    "status" text DEFAULT 'pending'::text NOT NULL,
    "extraction_method" text NOT NULL,
    "extraction_version" text NOT NULL,
    "created_at" timestamp with time zone DEFAULT now() NOT NULL,
    "retry_count" integer DEFAULT 0 NOT NULL,
    "last_error_at" timestamp with time zone,
    "error_message" text
);

CREATE TABLE IF NOT EXISTS "public"."alembic_version_news" (
    "version_num" character varying(32) NOT NULL
);

-- Primary keys and unique constraints
ALTER TABLE "news"."actor_aliases" ADD CONSTRAINT "actor_aliases_pkey" PRIMARY KEY (actor_alias_id);
ALTER TABLE "news"."actor_aliases" ADD CONSTRAINT "uq_actor_alias" UNIQUE (actor_id, alias_text);
ALTER TABLE "news"."actor_profiles" ADD CONSTRAINT "actor_profiles_pkey" PRIMARY KEY (actor_id);
ALTER TABLE "news"."actor_scores" ADD CONSTRAINT "actor_scores_pkey" PRIMARY KEY (actor_score_id);
ALTER TABLE "news"."actor_source_affiliations" ADD CONSTRAINT "actor_source_affiliations_pkey" PRIMARY KEY (actor_id, source_id, affiliation_role);
ALTER TABLE "news"."actors" ADD CONSTRAINT "actors_pkey" PRIMARY KEY (actor_id);
ALTER TABLE "news"."actors" ADD CONSTRAINT "uq_actor_type_name" UNIQUE (actor_type, canonical_name);
ALTER TABLE "news"."argument_assessments" ADD CONSTRAINT "argument_assessments_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."argument_link_fallacies" ADD CONSTRAINT "argument_link_fallacies_pkey" PRIMARY KEY (argument_link_id, fallacy_id);
ALTER TABLE "news"."argument_links" ADD CONSTRAINT "argument_links_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."argument_schemes" ADD CONSTRAINT "argument_schemes_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."argument_schemes" ADD CONSTRAINT "argument_schemes_scheme_name_key" UNIQUE (scheme_name);
ALTER TABLE "news"."claim_components" ADD CONSTRAINT "claim_components_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."claim_components" ADD CONSTRAINT "uq_claim_components_parent_index" UNIQUE (parent_claim_mention_id, component_index);
ALTER TABLE "news"."claim_mention_relations" ADD CONSTRAINT "claim_mention_relations_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."claim_mentions" ADD CONSTRAINT "claim_mentions_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."claim_mentions" ADD CONSTRAINT "uq_claim_mentions_url_index" UNIQUE (site_scrape_url_id, claim_index);
ALTER TABLE "news"."claim_scores" ADD CONSTRAINT "claim_scores_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."claims" ADD CONSTRAINT "claims_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."claims" ADD CONSTRAINT "claims_site_scrape_url_id_claim_index_key" UNIQUE (site_scrape_url_id, claim_index);
ALTER TABLE "news"."document_actor_mentions" ADD CONSTRAINT "document_actor_mentions_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."document_authors" ADD CONSTRAINT "document_authors_pkey" PRIMARY KEY (document_id, actor_id, author_role);
ALTER TABLE "news"."document_scores" ADD CONSTRAINT "document_scores_pkey" PRIMARY KEY (document_score_id);
ALTER TABLE "news"."documents" ADD CONSTRAINT "documents_pkey" PRIMARY KEY (document_id);
ALTER TABLE "news"."documents" ADD CONSTRAINT "uq_document_hash" UNIQUE (content_hash);
ALTER TABLE "news"."extraction_runs" ADD CONSTRAINT "extraction_runs_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."fallacies" ADD CONSTRAINT "fallacies_name_key" UNIQUE (name);
ALTER TABLE "news"."fallacies" ADD CONSTRAINT "fallacies_pkey" PRIMARY KEY (fallacy_id);
ALTER TABLE "news"."proposition_cluster_members" ADD CONSTRAINT "proposition_cluster_members_pkey" PRIMARY KEY (cluster_id, proposition_id);
ALTER TABLE "news"."proposition_clusters" ADD CONSTRAINT "proposition_clusters_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."proposition_relations" ADD CONSTRAINT "proposition_relations_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."proposition_relations" ADD CONSTRAINT "uq_prop_relations" UNIQUE (source_proposition_id, target_proposition_id);
ALTER TABLE "news"."propositions" ADD CONSTRAINT "propositions_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."quote_claim_links" ADD CONSTRAINT "quote_claim_links_pkey" PRIMARY KEY (quote_id, claim_mention_id);
ALTER TABLE "news"."quote_mentions" ADD CONSTRAINT "quote_mentions_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."raw_scrapes" ADD CONSTRAINT "raw_scrapes_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."scheme_cq_evaluations" ADD CONSTRAINT "scheme_cq_evaluations_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."scheme_cq_evaluations" ADD CONSTRAINT "scheme_cq_evaluations_scheme_instance_id_critical_question__key" UNIQUE (scheme_instance_id, critical_question_id);
ALTER TABLE "news"."scheme_critical_questions" ADD CONSTRAINT "scheme_critical_questions_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."scheme_critical_questions" ADD CONSTRAINT "scheme_critical_questions_scheme_id_question_order_key" UNIQUE (scheme_id, question_order);
ALTER TABLE "news"."scheme_instances" ADD CONSTRAINT "scheme_instances_argument_link_id_scheme_id_key" UNIQUE (argument_link_id, scheme_id);
ALTER TABLE "news"."scheme_instances" ADD CONSTRAINT "scheme_instances_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."site_scrape_urls" ADD CONSTRAINT "site_scrape_urls_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."site_scrape_urls" ADD CONSTRAINT "site_scrape_urls_source_id_url_key" UNIQUE (source_id, url);
ALTER TABLE "news"."site_scrape_urls" ADD CONSTRAINT "site_scrape_urls_uuid_source_id_url_key" UNIQUE (uuid_source_id, url);
ALTER TABLE "news"."source_scores" ADD CONSTRAINT "source_scores_pkey" PRIMARY KEY (source_score_id);
ALTER TABLE "news"."sources" ADD CONSTRAINT "sources_pkey" PRIMARY KEY (source_id);
ALTER TABLE "news"."sources" ADD CONSTRAINT "uq_source_code" UNIQUE (code);
ALTER TABLE "news"."sources" ADD CONSTRAINT "uq_source_name" UNIQUE (name);
ALTER TABLE "news"."speech_acts" ADD CONSTRAINT "speech_acts_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."speech_acts" ADD CONSTRAINT "uq_speech_acts_code" UNIQUE (code);
ALTER TABLE "news"."subclaims" ADD CONSTRAINT "subclaims_pkey" PRIMARY KEY (id);
ALTER TABLE "news"."text_blobs" ADD CONSTRAINT "text_blobs_pkey" PRIMARY KEY (id);
ALTER TABLE "public"."alembic_version_news" ADD CONSTRAINT "alembic_version_news_pkc" PRIMARY KEY (version_num);

-- Foreign keys
ALTER TABLE "news"."actor_aliases" ADD CONSTRAINT "actor_aliases_actor_id_fkey" FOREIGN KEY ("actor_id") REFERENCES "news"."actors" ("actor_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."actor_profiles" ADD CONSTRAINT "actor_profiles_actor_id_fkey" FOREIGN KEY ("actor_id") REFERENCES "news"."actors" ("actor_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."actor_scores" ADD CONSTRAINT "actor_scores_actor_id_fkey" FOREIGN KEY ("actor_id") REFERENCES "news"."actors" ("actor_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."actor_source_affiliations" ADD CONSTRAINT "actor_source_affiliations_actor_id_fkey" FOREIGN KEY ("actor_id") REFERENCES "news"."actors" ("actor_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."actor_source_affiliations" ADD CONSTRAINT "actor_source_affiliations_source_id_fkey" FOREIGN KEY ("source_id") REFERENCES "news"."sources" ("source_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."argument_assessments" ADD CONSTRAINT "argument_assessments_argument_link_id_fkey" FOREIGN KEY ("argument_link_id") REFERENCES "news"."argument_links" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."argument_link_fallacies" ADD CONSTRAINT "argument_link_fallacies_argument_link_id_fkey" FOREIGN KEY ("argument_link_id") REFERENCES "news"."argument_links" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."argument_link_fallacies" ADD CONSTRAINT "argument_link_fallacies_fallacy_id_fkey" FOREIGN KEY ("fallacy_id") REFERENCES "news"."fallacies" ("fallacy_id") ON UPDATE NO ACTION ON DELETE RESTRICT;
ALTER TABLE "news"."argument_links" ADD CONSTRAINT "argument_links_conclusion_claim_mention_id_fkey" FOREIGN KEY ("conclusion_claim_mention_id") REFERENCES "news"."claim_mentions" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."argument_links" ADD CONSTRAINT "argument_links_extraction_run_id_fkey" FOREIGN KEY ("extraction_run_id") REFERENCES "news"."extraction_runs" ("id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "news"."argument_links" ADD CONSTRAINT "argument_links_premise_claim_mention_id_fkey" FOREIGN KEY ("premise_claim_mention_id") REFERENCES "news"."claim_mentions" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."argument_links" ADD CONSTRAINT "argument_links_site_scrape_url_id_fkey" FOREIGN KEY ("site_scrape_url_id") REFERENCES "news"."site_scrape_urls" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."claim_components" ADD CONSTRAINT "claim_components_child_claim_mention_id_fkey" FOREIGN KEY ("child_claim_mention_id") REFERENCES "news"."claim_mentions" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."claim_components" ADD CONSTRAINT "claim_components_parent_claim_mention_id_fkey" FOREIGN KEY ("parent_claim_mention_id") REFERENCES "news"."claim_mentions" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."claim_mention_relations" ADD CONSTRAINT "claim_mention_relations_proposition_relation_id_fkey" FOREIGN KEY ("proposition_relation_id") REFERENCES "news"."proposition_relations" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."claim_mention_relations" ADD CONSTRAINT "claim_mention_relations_source_claim_mention_id_fkey" FOREIGN KEY ("source_claim_mention_id") REFERENCES "news"."claim_mentions" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."claim_mention_relations" ADD CONSTRAINT "claim_mention_relations_target_claim_mention_id_fkey" FOREIGN KEY ("target_claim_mention_id") REFERENCES "news"."claim_mentions" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."claim_mentions" ADD CONSTRAINT "claim_mentions_extraction_run_id_fkey" FOREIGN KEY ("extraction_run_id") REFERENCES "news"."extraction_runs" ("id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "news"."claim_mentions" ADD CONSTRAINT "claim_mentions_proposition_id_fkey" FOREIGN KEY ("proposition_id") REFERENCES "news"."propositions" ("id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "news"."claim_mentions" ADD CONSTRAINT "claim_mentions_site_scrape_url_id_fkey" FOREIGN KEY ("site_scrape_url_id") REFERENCES "news"."site_scrape_urls" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."claim_mentions" ADD CONSTRAINT "claim_mentions_speaker_actor_id_fkey" FOREIGN KEY ("speaker_actor_id") REFERENCES "news"."actors" ("actor_id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "news"."claim_mentions" ADD CONSTRAINT "claim_mentions_speech_act_id_fkey" FOREIGN KEY ("speech_act_id") REFERENCES "news"."speech_acts" ("id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "news"."claim_mentions" ADD CONSTRAINT "claim_mentions_text_blob_id_fkey" FOREIGN KEY ("text_blob_id") REFERENCES "news"."text_blobs" ("id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "news"."claim_scores" ADD CONSTRAINT "claim_scores_claim_id_fkey" FOREIGN KEY ("claim_id") REFERENCES "news"."claims" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."claim_scores" ADD CONSTRAINT "claim_scores_extraction_run_id_fkey" FOREIGN KEY ("extraction_run_id") REFERENCES "news"."extraction_runs" ("id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "news"."claims" ADD CONSTRAINT "claims_site_scrape_url_id_fkey" FOREIGN KEY ("site_scrape_url_id") REFERENCES "news"."site_scrape_urls" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."document_actor_mentions" ADD CONSTRAINT "document_actor_mentions_actor_id_fkey" FOREIGN KEY ("actor_id") REFERENCES "news"."actors" ("actor_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."document_actor_mentions" ADD CONSTRAINT "document_actor_mentions_document_id_fkey" FOREIGN KEY ("document_id") REFERENCES "news"."documents" ("document_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."document_authors" ADD CONSTRAINT "document_authors_actor_id_fkey" FOREIGN KEY ("actor_id") REFERENCES "news"."actors" ("actor_id") ON UPDATE NO ACTION ON DELETE RESTRICT;
ALTER TABLE "news"."document_authors" ADD CONSTRAINT "document_authors_document_id_fkey" FOREIGN KEY ("document_id") REFERENCES "news"."documents" ("document_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."document_scores" ADD CONSTRAINT "document_scores_document_id_fkey" FOREIGN KEY ("document_id") REFERENCES "news"."documents" ("document_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."documents" ADD CONSTRAINT "documents_source_id_fkey" FOREIGN KEY ("source_id") REFERENCES "news"."sources" ("source_id") ON UPDATE NO ACTION ON DELETE NO ACTION;
ALTER TABLE "news"."extraction_runs" ADD CONSTRAINT "extraction_runs_site_scrape_url_id_fkey" FOREIGN KEY ("site_scrape_url_id") REFERENCES "news"."site_scrape_urls" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."extraction_runs" ADD CONSTRAINT "extraction_runs_text_blob_id_fkey" FOREIGN KEY ("text_blob_id") REFERENCES "news"."text_blobs" ("id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "news"."proposition_cluster_members" ADD CONSTRAINT "proposition_cluster_members_cluster_id_fkey" FOREIGN KEY ("cluster_id") REFERENCES "news"."proposition_clusters" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."proposition_cluster_members" ADD CONSTRAINT "proposition_cluster_members_proposition_id_fkey" FOREIGN KEY ("proposition_id") REFERENCES "news"."propositions" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."proposition_relations" ADD CONSTRAINT "proposition_relations_extraction_run_id_fkey" FOREIGN KEY ("extraction_run_id") REFERENCES "news"."extraction_runs" ("id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "news"."proposition_relations" ADD CONSTRAINT "proposition_relations_source_proposition_id_fkey" FOREIGN KEY ("source_proposition_id") REFERENCES "news"."propositions" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."proposition_relations" ADD CONSTRAINT "proposition_relations_target_proposition_id_fkey" FOREIGN KEY ("target_proposition_id") REFERENCES "news"."propositions" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."quote_claim_links" ADD CONSTRAINT "quote_claim_links_claim_mention_id_fkey" FOREIGN KEY ("claim_mention_id") REFERENCES "news"."claim_mentions" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."quote_claim_links" ADD CONSTRAINT "quote_claim_links_quote_id_fkey" FOREIGN KEY ("quote_id") REFERENCES "news"."quote_mentions" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."quote_mentions" ADD CONSTRAINT "quote_mentions_document_id_fkey" FOREIGN KEY ("document_id") REFERENCES "news"."documents" ("document_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."quote_mentions" ADD CONSTRAINT "quote_mentions_extraction_run_id_fkey" FOREIGN KEY ("extraction_run_id") REFERENCES "news"."extraction_runs" ("id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "news"."quote_mentions" ADD CONSTRAINT "quote_mentions_speaker_actor_id_fkey" FOREIGN KEY ("speaker_actor_id") REFERENCES "news"."actors" ("actor_id") ON UPDATE NO ACTION ON DELETE SET NULL;
ALTER TABLE "news"."raw_scrapes" ADD CONSTRAINT "raw_scrapes_site_scrape_url_id_fkey" FOREIGN KEY ("site_scrape_url_id") REFERENCES "news"."site_scrape_urls" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."scheme_cq_evaluations" ADD CONSTRAINT "scheme_cq_evaluations_critical_question_id_fkey" FOREIGN KEY ("critical_question_id") REFERENCES "news"."scheme_critical_questions" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."scheme_cq_evaluations" ADD CONSTRAINT "scheme_cq_evaluations_scheme_instance_id_fkey" FOREIGN KEY ("scheme_instance_id") REFERENCES "news"."scheme_instances" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."scheme_critical_questions" ADD CONSTRAINT "scheme_critical_questions_scheme_id_fkey" FOREIGN KEY ("scheme_id") REFERENCES "news"."argument_schemes" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."scheme_instances" ADD CONSTRAINT "scheme_instances_argument_link_id_fkey" FOREIGN KEY ("argument_link_id") REFERENCES "news"."argument_links" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."scheme_instances" ADD CONSTRAINT "scheme_instances_scheme_id_fkey" FOREIGN KEY ("scheme_id") REFERENCES "news"."argument_schemes" ("id") ON UPDATE NO ACTION ON DELETE RESTRICT;
ALTER TABLE "news"."source_scores" ADD CONSTRAINT "source_scores_source_id_fkey" FOREIGN KEY ("source_id") REFERENCES "news"."sources" ("source_id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."subclaims" ADD CONSTRAINT "subclaims_claim_id_fkey" FOREIGN KEY ("claim_id") REFERENCES "news"."claims" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;
ALTER TABLE "news"."text_blobs" ADD CONSTRAINT "text_blobs_site_scrape_url_id_fkey" FOREIGN KEY ("site_scrape_url_id") REFERENCES "news"."site_scrape_urls" ("id") ON UPDATE NO ACTION ON DELETE CASCADE;

-- Indexes
CREATE INDEX idx_actor_aliases_norm ON news.actor_aliases USING btree (alias_norm);
CREATE INDEX idx_actor_aliases_text ON news.actor_aliases USING btree (alias_text);
CREATE INDEX idx_actor_scores_actor ON news.actor_scores USING btree (actor_id);
CREATE INDEX idx_actor_scores_type ON news.actor_scores USING btree (score_type);
CREATE INDEX idx_affil_source ON news.actor_source_affiliations USING btree (source_id);
CREATE INDEX idx_actors_name ON news.actors USING btree (canonical_name);
CREATE INDEX idx_argument_assessments_link ON news.argument_assessments USING btree (argument_link_id);
CREATE INDEX idx_arg_link_fallacies_fallacy ON news.argument_link_fallacies USING btree (fallacy_id);
CREATE INDEX idx_argument_links_conclusion ON news.argument_links USING btree (conclusion_claim_mention_id);
CREATE INDEX idx_argument_links_premise ON news.argument_links USING btree (premise_claim_mention_id);
CREATE INDEX idx_argument_links_run ON news.argument_links USING btree (extraction_run_id);
CREATE INDEX idx_argument_links_url ON news.argument_links USING btree (site_scrape_url_id);
CREATE INDEX idx_claim_components_child ON news.claim_components USING btree (child_claim_mention_id);
CREATE INDEX idx_claim_components_parent ON news.claim_components USING btree (parent_claim_mention_id);
CREATE INDEX idx_claim_mention_rels_prop ON news.claim_mention_relations USING btree (proposition_relation_id);
CREATE INDEX idx_claim_mention_rels_source ON news.claim_mention_relations USING btree (source_claim_mention_id);
CREATE INDEX idx_claim_mention_rels_target ON news.claim_mention_relations USING btree (target_claim_mention_id);
CREATE INDEX idx_claim_mentions_blob ON news.claim_mentions USING btree (text_blob_id);
CREATE INDEX idx_claim_mentions_prop ON news.claim_mentions USING btree (proposition_id);
CREATE INDEX idx_claim_mentions_run ON news.claim_mentions USING btree (extraction_run_id);
CREATE INDEX idx_claim_mentions_speaker_actor ON news.claim_mentions USING btree (speaker_actor_id);
CREATE INDEX idx_claim_mentions_speech_act ON news.claim_mentions USING btree (speech_act_id);
CREATE INDEX idx_claim_mentions_url ON news.claim_mentions USING btree (site_scrape_url_id);
CREATE INDEX idx_claim_scores_claim ON news.claim_scores USING btree (claim_id);
CREATE INDEX idx_claim_scores_run ON news.claim_scores USING btree (extraction_run_id);
CREATE INDEX idx_claim_scores_score ON news.claim_scores USING btree (bullshit_score);
CREATE INDEX idx_claims_url ON news.claims USING btree (site_scrape_url_id);
CREATE INDEX idx_doc_actor_mentions_actor ON news.document_actor_mentions USING btree (actor_id);
CREATE INDEX idx_doc_actor_mentions_composite ON news.document_actor_mentions USING btree (document_id, actor_id);
CREATE INDEX idx_doc_actor_mentions_doc ON news.document_actor_mentions USING btree (document_id);
CREATE INDEX idx_doc_authors_actor ON news.document_authors USING btree (actor_id);
CREATE INDEX idx_doc_authors_doc ON news.document_authors USING btree (document_id);
CREATE INDEX idx_doc_scores_created ON news.document_scores USING btree (created_at);
CREATE INDEX idx_doc_scores_doc ON news.document_scores USING btree (document_id);
CREATE INDEX idx_doc_scores_type ON news.document_scores USING btree (score_type);
CREATE INDEX idx_doc_scores_value ON news.document_scores USING btree (score_value);
CREATE INDEX idx_document_hash ON news.documents USING btree (content_hash);
CREATE INDEX idx_document_ingested ON news.documents USING btree (ingested_at);
CREATE INDEX idx_document_language ON news.documents USING btree (language);
CREATE INDEX idx_document_published ON news.documents USING btree (published_at);
CREATE INDEX idx_document_source ON news.documents USING btree (source_id);
CREATE INDEX idx_extraction_runs_blob ON news.extraction_runs USING btree (text_blob_id);
CREATE INDEX idx_extraction_runs_created ON news.extraction_runs USING btree (created_at);
CREATE INDEX idx_extraction_runs_url ON news.extraction_runs USING btree (site_scrape_url_id);
CREATE INDEX idx_mv_hover_doc ON news.mv_document_hover_card USING btree (document_id);
CREATE INDEX idx_mv_hover_published ON news.mv_document_hover_card USING btree (published_at);
CREATE INDEX idx_proposition_cluster_members_proposition ON news.proposition_cluster_members USING btree (proposition_id);
CREATE INDEX idx_prop_relations_extraction ON news.proposition_relations USING btree (extraction_run_id);
CREATE INDEX idx_prop_relations_source ON news.proposition_relations USING btree (source_proposition_id);
CREATE INDEX idx_prop_relations_target ON news.proposition_relations USING btree (target_proposition_id);
CREATE INDEX idx_prop_relations_type ON news.proposition_relations USING btree (relation_type);
CREATE INDEX idx_propositions_embedding ON news.propositions USING hnsw (embedding vector_cosine_ops) WITH (m='16', ef_construction='64');
CREATE UNIQUE INDEX uq_propositions_canonical ON news.propositions USING btree (canonical_text);
CREATE INDEX idx_quote_claim_links_claim ON news.quote_claim_links USING btree (claim_mention_id);
CREATE INDEX idx_quote_mentions_created ON news.quote_mentions USING btree (created_at);
CREATE INDEX idx_quote_mentions_document ON news.quote_mentions USING btree (document_id);
CREATE INDEX idx_quote_mentions_speaker ON news.quote_mentions USING btree (speaker_actor_id);
CREATE INDEX idx_raw_scrapes_pending ON news.raw_scrapes USING btree (scraped_at) WHERE (status = 'pending'::text);
CREATE INDEX idx_raw_scrapes_status ON news.raw_scrapes USING btree (status);
CREATE INDEX idx_raw_scrapes_url ON news.raw_scrapes USING btree (site_scrape_url_id);
CREATE INDEX idx_scheme_cq_evaluations_instance ON news.scheme_cq_evaluations USING btree (scheme_instance_id);
CREATE INDEX idx_scheme_instances_argument_link ON news.scheme_instances USING btree (argument_link_id);
CREATE INDEX idx_site_scrape_urls_code ON news.site_scrape_urls USING btree (code);
CREATE INDEX idx_site_scrape_urls_pending ON news.site_scrape_urls USING btree (created_at) WHERE (status = 'pending'::text);
CREATE INDEX idx_site_scrape_urls_status ON news.site_scrape_urls USING btree (status);
CREATE INDEX idx_source_scores_source ON news.source_scores USING btree (source_id);
CREATE INDEX idx_source_active ON news.sources USING btree (is_active);
CREATE INDEX idx_source_adversarial ON news.sources USING btree (is_adversarial);
CREATE INDEX idx_source_tier ON news.sources USING btree (tier);
CREATE INDEX idx_speech_acts_category ON news.speech_acts USING btree (category);
CREATE INDEX idx_subclaims_claim ON news.subclaims USING btree (claim_id);
CREATE INDEX idx_text_blobs_pending ON news.text_blobs USING btree (created_at) WHERE (status = 'pending'::text);
CREATE INDEX idx_text_blobs_status ON news.text_blobs USING btree (status);
CREATE INDEX idx_text_blobs_url ON news.text_blobs USING btree (site_scrape_url_id);

-- Table data

-- news.actor_aliases: empty

-- news.actor_profiles: empty

-- news.actor_scores: empty

-- news.actor_source_affiliations: empty

-- news.actors: empty

-- news.argument_assessments: empty

-- news.argument_link_fallacies: empty

-- news.argument_links: empty

-- news.argument_schemes: 8 rows
COPY "news"."argument_schemes" FROM stdin;
