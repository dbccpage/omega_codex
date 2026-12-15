# Agent Guide: PostgreSQL DAG Memory and Source Retrieval

- **Location:** `omega_engine_applications/omega_codex_apps/codex_search/` (also aliased via `code/python/` junction)
- **Target Audience:** Autonomous Agents, Swarms, and Human Researchers
- **Historical hosted-store inventory:** `18,306` indexed documents | `2.36 GB` indexed data | `0` attachment failures
- **Epistemic Rule (`AuthorityEffect: None`):** Vector search results, retrieved Markdown snapshots, and `gpt-6.2-astra` syntheses serve strictly as candidate pointers. Every result holds only on declared `Terms` (`holds_on` / `supplies_terms`) and requires a passing host `Receipt` from Lean `4.33.0` (`lake build`) or Rust (`cargo test --offline`).
- **Unified Gemini + PostgreSQL + FTS + Vector Workflow:** See [GEMINI_RESEARCH_MEMORY_WORKFLOW.md](GEMINI_RESEARCH_MEMORY_WORKFLOW.md) for the end-to-end operating playbook across local PostgreSQL (`omega_memory.*` and Studio), an optional explicit SQLite cache, `pgvector` / hosted vector stores, `atlas/papers/`, Lean/Rust source chunks, and Anomalon's Omega Engine.

The default DAG workflow is local PostgreSQL. Run the bounded direct sync
after committing, then request a source-pinned packet. The
[Atlas guide](atlas/README.md) describes the commands and input scope.
Paper intake and vector backfill are separate and remain paused. Hosted
store inventories below retain their historical context.

For read-only, token-budgeted passages from the local paper library
(`omega_library`, pgvector), use the CLI or MCP server described in
[pg_library/LIBRARY_READER.md](pg_library/LIBRARY_READER.md). It reads the
stored vectors only; it never embeds documents or writes to the database.

---

## 1. Quick Reference: The 4-Tier Retrieval Ladder

Agents must prioritize **zero-token** and **zero-LLM-generation** lookups before calling model synthesis:

```mermaid
flowchart TD
    T0["Tier 0: Standing Triage Shelf (0 tokens)\nCheck state/source_triage_registry.jsonl"] -->|"Already reviewed?"| Banked["Use banked verdict/defect note (Stop)"]
    T0 -->|"Unreviewed"| T1["Tier 1: vector_stores.search (0 LLM tokens)\nExtract file_id, similarity, ranked chunks"]
    T1 -->|"Candidate identified"| T2["Tier 2: vector_stores.files.content (0 LLM tokens)\nInspect exact text via read --file-id"]
    T2 -->|"Formulas/matrices ambiguous"| Primary["Inspect primary PDF on disk or JSON fixture"]
    T2 -->|"Cross-corpus synthesis needed"| T3["Tier 3: astra --balanced (~42k tokens once)\nExecute gpt-6.2-astra with file_search audit"]
    T3 --> Host["Host Verification: lake build + cargo test --offline"]
    Host --> Shelf["Bank verdict: triage add --file-id ..."]
```

| Tier | Operation | Cost | Command | Best Used For |
| --- | --- | ---: | --- | --- |
| **Tier 0** | **Standing Shelf** | `0` tokens | `python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py triage list` | Checking if paper/code was already reviewed or contains known traps |
| **Tier 1** | **Passage Search** | `0` LLM tokens | `python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py search --query "..."` | Semantic search for ranked chunks and `(store_id, file_id)` pointers |
| **Tier 2** | **File Read** | `0` LLM tokens | `python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py read --file-id <FID>` | Reading exact indexed text of a single document into working memory |
| **Tier 3** | **Astra Synthesis** | `~42k` tokens | `python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py astra --balanced ...` | Cross-corpus synthesis between `omega_codex`, `tfqm`, and external literature |

---

## 2. Active Vector Store Coordinates

Store IDs and capacities are managed in `omega_engine_applications/omega_codex_apps/codex_search/stores_config.json`:

| Store Name | Vector Store ID | Completed Files | Allocation / Purpose |
| --- | --- | ---: | --- |
| `anomalon_vec_store_001` (Primary) | `vs_6afe8c5b70008191b26eb42c46186f49` | `9,950` | `C:\.ana\library` core (`7,577`), `omega_codex` derivations/code/lean4 (`2,373`). Full by cap (`9,950`). |
| `anomalon_vec_store_002` (Overflow) | `vs_6aff20e304608191aae6483eab1d590b` | `8,356` | Remaining `C:\.ana\library` (`1,429`), `omega_codex` atlas, all `tfqm` (`3,046`), `010_relational` external papers (`276`), and notebook PDFs (`23`). **`1,594` slots available.** |

### Authentication

The CLI loads `OPENAI_API_KEY`
automatically from:

1. `c:\Users\a343o\source\repos\omega_codex\.env`
2. Environment variable `OPENAI_API_KEY`
*(Never commit API keys to git or log them in terminal traces.)*

---

## 3. Agent CLI Recipes (Copy-Paste)

Run all commands from the repository root (`c:\Users\a343o\source\repos\omega_codex`).

### 3.1 Tier 0: Standing Triage Shelf

Before reading any paper or embarking on literature search, inspect the Standing Shelf:

```powershell
# View all banked papers, dispositions, and host defect notes
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py triage list

# Bank a newly triaged paper (dispositions: PROMOTE_TO_SLICE, CONTEXT_ONLY, DEFECT_NOTE, SKIP)
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py triage add `
  --file-id file-B3wNimjBXcmFAao6t4ADjZ `
  --source-name "LIB-020889" `
  --disposition PROMOTE_TO_SLICE `
  --note "Lean 4 transitive Classical.choice dependency-stratification reference for OWE-8032"

# Bank a paper with a host-reproduced defect/trap
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py triage add `
  --file-id file-NYc6ZxKBSDg9c3miChfK4B `
  --source-name "LIB-001079 (Carù 2017)" `
  --disposition DEFECT_NOTE `
  --note "(2,2,4) Table 1 counterexample (caru10 in F_Z/F_{Z_2})" `
  --defect "Section 4 subscript warning: (a1,b1)->(1,0) absent from S_{a1,b1}"
```

### 3.2 Tier 1: Zero-LLM-Token Direct Semantic Search

Search across the entire `18,306`-document corpus without paying for model generation tokens:

```powershell
# 1. Search all external scientific literature
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py search `
  --corpus literature `
  --query "Page Wootters clock state relational time" `
  --max-results 5

# 2. Search omega_codex Lean 4 modules
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py search `
  --corpus omega_codex `
  --section lean4 `
  --query "AdmissionReplay PricedObservation" `
  --max-results 5

# 3. Search omega_codex Rust implementations
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py search `
  --corpus omega_codex `
  --section code `
  --query "evaluator defect trichotomy" `
  --max-results 5

# 4. Search Theory of Finite Quantum Mechanics (tfqm)
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py search `
  --corpus tfqm `
  --query "CHSH norm terms projector" `
  --max-results 5

# 5. Search specific newly added relational corpus
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py search `
  --store-id vs_6aff20e304608191aae6483eab1d590b `
  --query "Barbour Smolin extremal variety action" `
  --max-results 3
```

### 3.3 Tier 2: Zero-LLM-Token Text Reading

Once a candidate `file-id` is identified from Tier 1 search, inspect its exact text without polluting agent context with surrounding document noise:

```powershell
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py read `
  --file-id file-H6SdXrwSsNS2YQC2Dj2oVx `
  --max-chars 4000
```

### 3.4 Tier 3: Balanced Astra Synthesis (Milestone Kickoff Only)

Execute `gpt-6.2-astra` with tool-call auditing to cross-reference repository sources against external literature:

```powershell
# Cross-corpus synthesis: audits turnXfileY citations to file_search_call.results
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py astra `
  --balanced `
  --audit-out omega_engine_applications/omega_codex_apps/codex_search/state/last_astra_audit.json `
  --input "Compare omega_codex fm/lean/ProofChecks/CognitiveWarfare/Source/UnitCatalogue.lean against external literature on institutional knowledge correction."
```

### 3.5 Store Maintenance & Ingestion

```powershell
# Check live status and file counts across all configured stores
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py status

# Ingest an external directory of PDFs or Markdown directly into the store
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py upload-dir `
  --dir "path/to/papers" `
  --corpus literature `
  --section "external_series_name"

# Refresh local repository changes (SHA-256 diff sync: only re-uploads modified files)
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py sync --refresh-changed

# Backfill attributes on legacy Store 1 files (zero re-upload / zero re-embedding)
python omega_engine_applications/omega_codex_apps/codex_search/vector_store_workflow.py backfill-attributes
```

---

## 4. Operational Invariants for AI Agents

1. **Verify Before Formalizing (Operad `woland-unverified-source-claim-fails-host-check`):**
   - Never translate a claim or theorem from an external vector-store paper directly into a Lean proof or Rust kernel without running a fast deterministic host probe first.
   - External papers and headers frequently contain silent typos, subscript slips, or omitted boundary cases (e.g. `LIB-001079` Table 1 vs Section 4).
2. **Never Re-Read Settled Documents:**
   - Always check `omega_engine_applications/omega_codex_apps/codex_search/state/source_triage_registry.jsonl` first. If a paper has already been assigned `PROMOTE_TO_SLICE`, `CONTEXT_ONLY`, or `DEFECT_NOTE`, adopt the pinned verdict immediately.
3. **Keep Mathematical Invariants Exact:**
   - Vector store text is derived from Markdown conversions or OCR extractions.
   - When matrix signs, denominators, or subscripts are critical, verify directly against the primary PDF or raw JSON test fixtures (`dag/derivations/cw_migration/source/`).
4. **Idempotence & Rollover:**
   - Ingestion automatically routes to Store 2 (`vs_6aff20e304608191aae6483eab1d590b`).
   - If Store 2 reaches `9,950` files, `vector_store_workflow.py` will automatically provision `anomalon_vec_store_003` via OpenAI API and continue without data loss.

The upload ledger matches the archived filenames and SHA-256 values of all 273 removed PDFs. Upload records alone do not certify successful indexing. The original papers, index and checksums are available in the [pinned Git archive](https://github.com/dbccpage/omega_codex/tree/c60083738f8ac35ddf85a890563cd84e41aa1dfd/atlas/archive/150_external_papers/010_relational).
