# Omega Codex Reader

A private, Clean Architecture web application and snapshot ingestion pipeline for exploring pinned Git editions of the Omega Codex derivation DAG and the 24 Atlas artifacts under `atlas/`.

## Bounded-Context Layout

```text
omega_engine_applications/omega_codex_apps/codex_reader/
├── docs/                  # Architecture ADRs, self-contained design tokens, hosting guide
├── sql/migrations/        # PostgreSQL / Supabase schema, RPC functions, table & Storage RLS
├── ingest/                # Python 3.12 Clean Architecture snapshot builder & loader
└── web/                   # React + Vite + TypeScript Clean Architecture SPA
```

## Quick Start

### 1. Run Ingest Unit, Mutation, and Architecture Fitness Tests

```powershell
py -3.12 -m pytest omega_engine_applications/omega_codex_apps/codex_reader/ingest/tests -v
```

### 2. Inspect / Build a Committed Snapshot (Read-Only from Git)

```powershell
$env:PYTHONPATH = "omega_engine_applications/omega_codex_apps/codex_reader"
py -3.12 -m ingest.entrypoints.cli verify-parity --revision e742ac52d0a478788805d49b0b3acea889173d3c
py -3.12 -m ingest.entrypoints.cli export-preview --revision e742ac52d0a478788805d49b0b3acea889173d3c --out omega_engine_applications/omega_codex_apps/codex_reader/web/public/preview
```

### 3. Publish a Snapshot to Supabase Postgres + Storage

```powershell
$env:PYTHONPATH = "omega_engine_applications/omega_codex_apps/codex_reader"
$env:DATABASE_URL = "postgresql://..."
$env:SUPABASE_URL = "https://<project>.supabase.co"
$env:SUPABASE_SERVICE_ROLE_KEY = "<service-role-key>"
py -3.12 -m ingest.entrypoints.cli publish --revision e742ac52d0a478788805d49b0b3acea889173d3c
```

### 4. Run the Frontend Locally

```powershell
cd omega_engine_applications/omega_codex_apps/codex_reader/web
npm install
npm run lint
npm run test
npm run dev
```

## Non-Goals & Epistemic Boundaries

- Read-only snapshot explorer: never runs Lean or Cargo, never mutates `dag/derivation_dag.json`, and never upgrades a claim's status.
- Displayed statuses are transcribed directly from the snapshot's `(bucket, status_detail)`.
- Missing evidence paths are shown as missing; blobs larger than 256 KB display an explicit bounded head excerpt (`is_truncated = true`) alongside their Git path and blob SHA.
