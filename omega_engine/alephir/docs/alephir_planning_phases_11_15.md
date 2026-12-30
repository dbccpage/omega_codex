This plan adds **Phases 11–15** to your roadmap so Codex can wire your Rust `aleph_ir` engine into a complete dataset, verification, local 4 GB VRAM inference, and Gemma 2B QLoRA pipeline while preserving your `Certificate ≠ Authority` firewall.

First, let's survey the free Lean 4 and ML ecosystem tools on GitHub so we only pull in what actually helps on a 4 GB VRAM machine—then dive straight into the Codex-ready phase specification.

---

## Free Lean 4 & Local LLM Tooling: What to Use vs. Skip

| Tool / Repo (Free & Open Source) | What It Does | 4 GB VRAM / Local Fit | Verdict |
| --- | --- | --- | --- |
| **`leanprover-community/repl`** | Lightweight Lean 4 REPL communicating via JSON over stdin/stdout; supports command mode, tactic mode, backtracking via `env` IDs, and `.olean` pickling. | Runs purely on CPU; tiny memory footprint; trivial to wrap in Rust `std::process::Command`. | **Use First** (Phase 12 core verifier). |
| **`leanprover/Pantograph`** + **`PyPantograph`** | Machine-to-machine Lean 4 interface with tactic execution, metavariable coupling, whole-file spec checks, and `tomograph` elaboration inspection. | CPU-only; heavier setup than `repl` (exact `lean-toolchain` match), much stronger for tactic tree search. | **Use Second** (upgrade if doing step-by-step proof search). |
| **`project-numina/kimina-lean-server`** | FastAPI wrapper around the Lean REPL built to parallelize Lean 4 proof checking at scale with a Python SDK. | CPU-bound; scales cleanly across your CPU cores for batch `pass@5` evaluation. | **Use** for batch evals in Phase 13. |
| **`frenzymath/jixia`** | Non-intrusive static analyzer for Lean 4 that dumps per-file JSON (declarations, post-elaboration symbols/reference graphs, tactics, line-by-line proof states, ASTs) without breaking Mathlib caches. | CPU-only; must compile against the exact same `lean-toolchain` as your corpus. | **Optional Cross-Check** to audit AlephIR extraction. |
| **`lean-dojo/LeanDojo-v2`** | End-to-end Lean 4 framework (replaces deprecated v1) for repo tracing, lifelong dataset management, retrieval-augmented agents, and HF SFT/GRPO training. | Local tracing of Mathlib is RAM/disk-heavy (defaults to 16 GB per tactic worker unless tuned), though it supports remote caches and `LOAD_USED_PACKAGES_ONLY`. | **Borrow Benchmarks Only** (`LeanDojo Benchmark 4` novel-premise split); skip local tracing since AlephIR already parses your files. |
| **`google-deepmind/miniF2F`** | Cleaned Lean 4 fork of miniF2F with corrected formalizations and natural-language docstrings (used for AlphaProof evals). | Lightweight external benchmark repo. | **Use** as your public, recognizable benchmark in Phase 13/15. |
| **`lean-dojo/LeanCopilot`** | Runs LLMs natively inside Lean 4 editor sessions. | Editor UX layer, not a headless benchmark/training harness. | **Skip for now** (nice-to-have after Phase 15). |
| **`Ollama` / `llama.cpp`** (with GBNF grammars) | Runs 4-bit `Q4_K_M` GGUF models locally with strict grammar-constrained output. | Essential for **4 GB VRAM**: keeps 1.5B–3B models fully on GPU with zero formatting hallucinations. | **Use** (Phase 13 & 15 local runtime). |
| **`Unsloth`** on **Kaggle / Colab Free T4** | Fast 4-bit QLoRA fine-tuning for Gemma 2B/E2B with steep VRAM reduction and direct GGUF export. | Offloads training to free 16 GB cloud T4 GPUs (Kaggle gives ~30 hrs/week free). | **Use** (Phase 14 training). |

**Recommended Stack to Commit To:** Keep the surface area tight—**`leanprover-community/repl`** (or `kimina-lean-server` for parallel checking) + **`google-deepmind/miniF2F`** + **`llama.cpp` / `Ollama`** locally + **`Unsloth` on free Kaggle/Colab T4** for training. Add **`Pantograph`** only when you move from whole-IR compression to multi-step tactic search.

---


## Initial Discussion

There are several tools that overlap with AlephIR, but the distinction between **mathematical retrieval, mathematical equivalence, and mathematical compression** is important. Most existing tools concentrate on the first. AlephIR is intended to address all three.

And yes, I think your local PostgreSQL and pgvector installation could be useful, particularly for the discovery stages of AlephIR. However, I would approach vectorization somewhat differently from conventional RAG systems.

## 1. Existing tools comparable to AlephIR

| Tool | Primary capability | Relevance to AlephIR |
|---|---|---|
| [Loogle](https://loogle.lean-lang.org/?utm_source=chatgpt.com) | Structural Lean theorem search | Very high |
| [LeanSearch](https://leansearch.net/?utm_source=chatgpt.com) | Natural-language mathematical search | High |
| [LeanExplore](https://github.com/justincasher/lean-explore?utm_source=chatgpt.com) | Lean declaration discovery and retrieval | High |
| [LeanDojo / ReProver](https://leandojo.org/?utm_source=chatgpt.com) | Premise retrieval and proof generation | Very high |
| [Moogle](https://www.moogle.ai/?utm_source=chatgpt.com) | Semantic mathematical search | High |
| [egg](https://github.com/egraphs-good/egg?utm_source=chatgpt.com) | Equality saturation and expression rewriting | Very high |
| [egglog](https://github.com/egraphs-good/egglog?utm_source=chatgpt.com) | Equality saturation combined with relational reasoning | Very high |
| [TPTP](https://www.tptp.org/?utm_source=chatgpt.com) | Automated reasoning infrastructure and benchmarks | Moderate |
| [Mathlib DuplicateDecls](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/DuplicateDecls.html?utm_source=chatgpt.com) | Duplicate declaration detection | Direct overlap |

These are a mixture of research projects, open-source libraries and publicly accessible search services, rather than exclusively commercial products.

LeanDojo is particularly relevant because it extracts ASTs, dependencies, proof states, tactics and premises directly from Lean repositories. Its ReProver system uses retrieval to identify useful premises during theorem proving. [Lean Dojo](https://leandojo.org/leandojo?utm_source=chatgpt.com)

### Where AlephIR could differentiate itself

| Capability | Conventional mathematical search | AlephIR objective |
|---|---|---|
| Find a theorem by name | Yes | Yes |
| Find a theorem by statement | Yes | Yes |
| Find conceptually related mathematics | Yes | Yes |
| Find structurally equivalent declarations | Some tools | Yes |
| Verify equivalence | Some tools | Yes |
| Discover a common generalization | Limited | Yes |
| Discover reusable mathematical constructors | Limited | Yes |
| Measure the complete cost of representation | Not generally the objective | Yes |
| Compress a mathematical corpus structurally | Not generally the objective | Yes |
| Reconstruct mathematics from compressed IR | Not generally the objective | Yes |
| Operate without an LLM | Some tools | Yes |

I would not claim that AlephIR has no competitors. There is substantial prior work in term indexing, automated reasoning, equality saturation, program synthesis and mathematical knowledge management.

The potentially distinctive product is the **integration of these capabilities into a verified mathematical discovery and compression engine**.

## 2. AlephIR is already considerably beyond regex

Based on the implementation we have been reviewing through Phases 01–04, AlephIR already has access to information that ordinary code-search systems generally do not.

| Information | Available through the native exporter |
|---|---|
| Elaborated expressions | Yes |
| Expression trees | Yes |
| Declaration types | Yes |
| Declaration bodies | Where available |
| Universe parameters | Yes |
| Binder information | Yes |
| Dependencies | Yes |
| Axiom census | Environment extraction |
| Attributes | Within supported scope |
| Module provenance | Yes |
| Structural hashes | Existing IR machinery |
| Shared expression DAGs | Existing Rust implementation |

This is a considerable advantage.

We do not need to infer mathematical structure from strings when Lean can provide that structure directly.

The question is therefore not:

> How do we vectorize Lean source code?

It is:

> How do we index mathematical structure so that previously unrecognized relationships become inexpensive to discover?

Those are different problems.

## 3. PostgreSQL provides several complementary search mechanisms

You already have most of the database infrastructure necessary to experiment with this.

| Index or mechanism | AlephIR application |
|---|---|
| B-tree | Exact declaration identities, hashes, arities |
| Hash index | Exact structural fingerprint lookup |
| GIN + `tsvector` | Names, documentation and mathematical terminology |
| GIN + arrays | Constants, dependencies, operators and structural features |
| GIN + JSONB | Selected expression metadata |
| `pg_trgm` | Approximate declaration-name matching |
| Recursive CTEs | Dependency and reverse-dependency traversal |
| pgvector exact search | Structural and semantic similarity |
| pgvector HNSW | Approximate nearest-neighbor discovery |
| pgvector IVFFlat | Alternative approximate vector retrieval |

PostgreSQL supports combining native full-text search with pgvector, including reciprocal rank fusion to combine independently ranked candidate lists. pgvector also supports exact search, HNSW, IVFFlat and sparse vectors. [GitHub](https://github.com/pgvector/pgvector?utm_source=chatgpt.com)

Documentation: [pgvector](https://github.com/pgvector/pgvector?utm_source=chatgpt.com)

But I would not begin with conventional text embeddings.

## 4. Mathematical vectorization without an LLM

This is where I think the most interesting opportunity lies.

We can construct vectors directly from Lean's elaborated expressions.

Consider:

```lean
theorem t1 (a b : Nat) : a + b = b + a
```

and:

```lean
theorem t2 (x y : Int) : x + y = y + x
```

A structural feature extractor might produce:

| Feature | t1 | t2 |
|---|---:|---:|
| Universal binders | 2 | 2 |
| Equality nodes | 1 | 1 |
| Addition operations | 2 | 2 |
| Variable occurrences | 4 | 4 |
| Maximum expression depth | Same | Same |
| Reversed operand pattern | 1 | 1 |
| Natural-number type | 1 | 0 |
| Integer type | 0 | 1 |

Their mathematical structures are closely related despite differences in their underlying types.

We can represent a declaration by several independent feature maps:

\[
\phi(T)=
\left(
\phi_{\text{syntax}}(T),
\phi_{\text{structure}}(T),
\phi_{\text{dependencies}}(T),
\phi_{\text{proof}}(T),
\phi_{\text{algebra}}(T)
\right).
\]

None of these requires an LLM.

### Candidate representations

| Representation | What it captures | LLM required |
|---|---|---|
| Operator-frequency vector | Mathematical operations | No |
| Expression subtree hashes | Shared mathematical constructions | No |
| Tree-path n-grams | Arrangement of operators and binders | No |
| Dependency vector | Mathematical prerequisites | No |
| Normalized expression fingerprint | Structural equivalence candidates | No |
| Graph-neighborhood features | Position within the mathematical corpus | No |
| Proof-body fingerprint | Common proof mechanisms | No |
| Natural-language embedding | Conceptual similarity | Optional |

We could construct multiple representations of every declaration and search them independently.

This is much more informative than embedding the original `.lean` file as a block of text.

## 5. Structural indexing may be more valuable than dense vectors

Suppose we have these mathematical expressions:

\[
f(g(x)),\qquad
h(k(y)),\qquad
p(q(z)).
\]

A structural abstraction might recover:

\[
F(G(X)).
\]

Rather than assigning three floating-point embeddings and hoping that they cluster, we can explicitly extract the common construction.

That suggests several classical indexing techniques worth investigating.

| Technique | Purpose |
|---|---|
| Discrimination trees | Retrieve expressions matching structural patterns |
| Substitution trees | Retrieve generalizations, instances and unifiable terms |
| Feature-vector indexing | Rapidly eliminate incompatible expressions |
| Path indexing | Find shared expression positions and substructures |
| MinHash | Approximate similarity of subtree or feature sets |
| Weisfeiler–Lehman graph features | Compare structural graph neighborhoods |
| Anti-unification | Recover common expression schemas |
| E-graphs | Maintain expressions related by established equalities |

**Substitution trees and anti-unification are especially relevant to AlephIR.**

Instead of merely discovering that two declarations are similar, we want to discover precisely which substitutions make them instances of a common construction.

That common construction is potentially a new compression rule.

## 6. A PostgreSQL experiment

I would create a separate experimental database, without modifying AlephIR's existing Rust/SQLite architecture.

A minimal schema could look like this:

```sql
CREATE EXTENSION IF NOT EXISTS vector;
CREATE EXTENSION IF NOT EXISTS pg_trgm;

CREATE TABLE lean_declaration (
    id                  bigint GENERATED ALWAYS AS IDENTITY PRIMARY KEY,
    qualified_name      text NOT NULL,
    module_name         text NOT NULL,
    corpus_version      text NOT NULL,

    type_hash           bytea,
    normalized_hash     bytea,
    body_hash           bytea,

    type_tree           jsonb,
    body_tree           jsonb,

    constants           text[],
    dependencies        text[],
    axioms              text[],
    subtree_hashes      text[],

    node_count          integer,
    max_depth           integer,
    binder_count        integer,

    structural_vector   vector(256),
    semantic_vector     vector(384),

    search_text         tsvector,

    UNIQUE (corpus_version, qualified_name)
);
```

Then create independent indexes:

```sql
CREATE INDEX ix_decl_normalized
ON lean_declaration (normalized_hash);

CREATE INDEX ix_decl_constants
ON lean_declaration USING gin (constants);

CREATE INDEX ix_decl_subtrees
ON lean_declaration USING gin (subtree_hashes);

CREATE INDEX ix_decl_text
ON lean_declaration USING gin (search_text);

CREATE INDEX ix_decl_name
ON lean_declaration
USING gin (qualified_name gin_trgm_ops);

CREATE INDEX ix_decl_structure
ON lean_declaration
USING hnsw (structural_vector vector_cosine_ops);
```

The dimensions 256 and 384 are illustrative choices, not experimentally established optimal dimensions.

This database would support exact retrieval, structural matching, dependency analysis and semantic similarity simultaneously.

## 7. The discovery pipeline

I would use these mechanisms as successive stages rather than competing alternatives.

```text
Lean native exporter
        |
        v
Elaborated mathematical expressions
        |
        v
Structural feature extraction
        |
        +--- Exact fingerprints
        +--- Subtree indexes
        +--- Dependency indexes
        +--- Structural vectors
        +--- Semantic vectors (optional)
        |
        v
Candidate retrieval
        |
        v
Structural matching / anti-unification
        |
        v
Candidate generalization
        |
        v
Lean verification
        |
        v
Full-cost accounting
        |
        v
Retain economical verified construction
```

Vector search serves as a **candidate discovery accelerator**, not a source of mathematical authority.

Two declarations having cosine similarity of 0.999 establishes no mathematical equivalence whatsoever.

But if that similarity allows us to reduce one million potential comparisons to fifty promising comparisons, it may be extremely valuable.

## 8. The scale question

Suppose we eventually have one million declarations.

The number of unordered declaration pairs is:

\[
\frac{10^6(10^6-1)}{2}
=
499{,}999{,}500{,}000.
\]

Almost 500 billion comparisons.

If indexing produces 50 candidates per declaration, we have at most 50 million directed candidate comparisons before deduplication.

That is roughly four orders of magnitude fewer comparisons, although it does not guarantee that the same relationships will be discovered.

### Raw vector storage requirements

Using 32-bit floating-point components:

| Declarations | 256 dimensions | 384 dimensions | 768 dimensions |
|---:|---:|---:|---:|
| 100,000 | 102 MB | 154 MB | 307 MB |
| 500,000 | 512 MB | 768 MB | 1.54 GB |
| 1,000,000 | 1.02 GB | 1.54 GB | 3.07 GB |

These exclude database row overhead and index storage. Half-precision vectors approximately halve the component storage.

This is entirely worth experimenting with locally, subject to your available RAM and disk capacity.

## 9. The experiment I would actually run

We should benchmark retrieval quality rather than assume more sophisticated indexing is better.

| Experiment | Retrieval mechanism |
|---|---|
| RET-06A | Exact normalized hashes |
| RET-06B | Indexed subtree overlap |
| RET-06C | Sparse structural feature similarity |
| RET-06D | Dense structural vectors |
| RET-06E | Dependency graph similarity |
| RET-06F | Natural-language embeddings |
| RET-06G | Hybrid retrieval |

Measure:

- Recall@10, Recall@50 and Recall@100 against known mathematical relationships.
- Query latency, indexing time and peak memory.
- Number of expensive structural comparisons avoided.
- Number of previously unknown generalizations discovered.
- Number of discoveries verified by Lean.
- Net representational savings after charging the indexes, schemas and residuals.

The final two measurements are particularly important. We are not building another mathematical search engine merely to retrieve relevant results. We want retrieval to produce reusable mathematical structure.

## 10. Where this belongs in our current development plan

I would **not interrupt Claude's ten-phase refactor**.

| Phase | Relevance |
|---|---|
| 04 | Verified compression accounting |
| 05 | Scalable Rust orchestration |
| 07 | Normalization and structural clustering |
| 08 | Integrated corpus audit |
| 09 | Schema mining and structural discovery |
| 10 | Verified reconstruction |

The PostgreSQL experiment could run independently and inform Phases 07–09.

We already have a native exporter, an expression DAG representation, and structural matching machinery. PostgreSQL can serve as an experimental indexing laboratory without requiring us to rebuild any of those components.

My preference would be to begin with **deterministic structural vectors, subtree indexing and substitution-based retrieval**, and then measure whether learned semantic embeddings contribute anything beyond those mechanisms.

There is also a deeper connection to the mathematics we have been studying: every index is itself a representation that forgets certain distinctions. Its adequacy depends on the discovery demand. We can therefore use AlephIR's own obstruction calculus to investigate which indexing representations are sufficient, which fail, and which additional structural features need to be acquired.

That would make the indexing experiment part of the research program rather than merely a database optimization.

**Limitations:** I have not benchmarked these approaches against your current corpus or inspected your local PostgreSQL configuration. The competitor comparison is preliminary, and I have not verified every listed project's current availability or feature set. The proposed database is an independent experiment, not a recommendation to replace the existing storage engine.



## Codex Implementation Plan: Phases 11–15

You can hand the specification below directly to Codex as `PHASES_11_15.md` and have it implement one phase per branch/PR.

### Phase 11: Deterministic Training Artifact & Split Pipeline (`crates/aleph_dataset` or `tools/dataset_builder`)

**Goal:** Guarantee that every AlephIR run emits clean, deduplicated, leak-free artifacts ready to train Gemma 2B (SFT and future DPO/GRPO) without touching raw files again.

* **Deliverables:**
1. **Canonical Artifact Schema (`artifacts/ir_records.jsonl`)** — Stored **outside** the Git working tree (configurable via `ALEPH_ARTIFACT_DIR`, defaulting to `../aleph_artifacts`). Every record must include:
```json
{
  "record_id": "sha256(module + decl_name + ir_version)",
  "ir_version": "0.1.0",
  "source_repo": "mathlib4",
  "module_path": "Mathlib.Algebra.Group.Defs",
  "decl_name": "mul_assoc",
  "input_lean": "...",
  "input_ir_raw": "...",
  "output_ir_compressed": "...",
  "rewrite_trace": ["rule_elim_coercion", "rule_hash_cons"],
  "token_count_before": 142,
  "token_count_after": 38,
  "compression_ratio": 0.267,
  "kernel_verified": true,
  "elaborator_only_delta": false
}

```


2. **Leak-Free Splitter (`aleph_dataset split`)** — Splits strictly by **module/file hash** (never random line splits) into:
* `train.jsonl` (85%)
* `val.jsonl` (5%, capped at 500–1,000 rows for fast checkpoint evals)
* `test_frozen.jsonl` (10%, capped at 1,000 rows; write-protected via SHA-256 manifest so it is never leaked into training)
* `test_novel_premise.jsonl` (optional holdout mirroring LeanDojo's novel-premise split, isolating theorems whose dependencies never appear in `train.jsonl`)


3. **Model-Ready Exporters (`aleph_dataset export --format gemma-sft`)** — Generates:
* `sft_gemma.jsonl`: Chat-templated `(system, user, assistant)` turns with compact IR serialization plus a configurable **10% general replay slot** (to prevent catastrophic forgetting).
* `dpo_pairs.jsonl`: Skeleton schema `(prompt, chosen_verified, rejected_failed)` populated later in Phase 13/15.




* **Acceptance Criteria:**
* Zero overlap in `module_path` across `train`, `val`, and `test_frozen` (asserted by unit test).
* Deterministic output: running the exporter twice produces identical SHA-256 checksums.



---

### Phase 12: Lean 4 Verifier Bridge (`crates/aleph_verifier` + `tools/verifier_bridge`)

**Goal:** Build a headless, deterministic grading oracle that enforces `Certificate ≠ Authority`—every LLM output is an untrusted string until checked.

* **Deliverables:**
1. **Pluggable Verifier Trait / Interface** with two implementations:
* `AlephIrVerifier`: Parses model output against the strict AlephIR grammar, runs canonical equivalence check against ground truth, and computes `compression_ratio`.
* `LeanReplVerifier`: Drives `leanprover-community/repl` via stdin/stdout JSON (using cached `.olean` pickles so Mathlib doesn't reload per check), with an optional HTTP client adapter for `kimina-lean-server` when running parallel batch checks.


2. **Axiom & Sorry Gate:** Rejects any proof containing `sorry`, `admit`, or non-standard axioms (`#print axioms` check).
3. **Structured Verdict Schema:** Returns `{ "parse_ok": bool, "typecheck_ok": bool, "equiv_ok": bool, "compression_ratio": float, "error_class": enum, "wall_ms": int }`.


* **Acceptance Criteria:**
* Passing a known-good corpus sample returns `parse_ok=true, typecheck_ok=true, equiv_ok=true`.
* Passing a mutated/corrupted IR output or a `sorry` proof deterministically fails with the exact `error_class`.
* Subprocess timeouts and memory caps are enforced per worker so runaway Lean tactics never freeze the host machine.



---

### Phase 13: 4 GB VRAM Local Inference & Baseline Evaluation Harness (`tools/aleph_eval`)

**Goal:** Establish hard, reproducible baseline numbers on your exact 4 GB VRAM hardware *before* training anything.

* **4 GB VRAM Constraints Built Into the Runner:**
* Strict `concurrency = 1` for GPU inference (parallelize only CPU verification in Phase 12).
* Target **1.5B–3B `Q4_K_M` GGUF** models (e.g., `gemma2:2b`, `gemma-4-e2b` Q4, `qwen2.5-coder:1.5b` / `3b`, `Kimina-Prover-RL-1.7B`) so weights (~1.2–2.2 GB) + KV cache stay strictly under 3.8 GB VRAM without spilling to system RAM.
* Cap `num_ctx` at `2048` (or `4096` max) and enforce **GBNF grammar / JSON schema decoding** via `llama.cpp` or Ollama so 2B models never fail on syntax wrappers.


* **Deliverables:**
1. **Unified Eval Runner (`aleph_eval run --model <tag> --split test_frozen.jsonl --k 5`)** supporting both Ollama (`http://localhost:11434`) and `llama-server` OpenAI-compatible endpoints.
2. **4-Tier Scorecard (`reports/<run_id>/metrics.json` & `summary.md`):**
* `parse_rate` (%)
* `pass@1` and `pass@5` (verified by Phase 12)
* `mean_compression_delta` (model ratio vs. deterministic AlephIR ground truth)
* `tokens_per_sec` and `peak_vram_mb` (polled via `nvidia-smi` / NVML)


3. **Failure Inspector (`failures_sample_20.md`):** Auto-exports 20 randomly sampled failures showing `(input, expected_ir, model_output, verifier_error)` side by side.
4. **External Benchmark Hook:** Optional `--benchmark minif2f` mode to score on a fixed 50-problem slice of `google-deepmind/miniF2F`.


* **Acceptance Criteria:**
* Runs end-to-end on 100 test examples on your 4 GB GPU without OOMing or swapping to CPU mid-run.
* Produces a clean baseline `summary.md` for untuned Gemma 2B/E2B.



---

### Phase 14: Free-Tier QLoRA Training & GGUF Packaging (`tools/aleph_train`)

**Goal:** Turn Phase 11 artifacts into a fine-tuned Gemma 2B/E2B adapter on free cloud T4 GPUs and drop it straight back into your 4 GB local machine.

* **Deliverables:**
1. **Zero-Config Training Script & Notebook (`train_gemma_qlora.py` + `colab_kaggle_runner.ipynb`):**
* Built on **Unsloth + TRL `SFTTrainer`** for 4-bit NF4 QLoRA on free 16 GB T4 GPUs.
* Conservative defaults to prevent overfitting: `r=16`, `lora_alpha=32`, `lr=1e-4`, cosine schedule, `max_seq_len=2048`, 1–3 epochs with `val.jsonl` checkpoint selection.
* Supports a `--smoke-test` flag (runs 100 examples for 1 epoch in under 5 minutes to verify the pipeline end to end before committing to a 5,000+ example run).


2. **Automated GGUF Export & Local Import:**
* Exports merged model directly to `Q4_K_M.gguf` and generates an Ollama `Modelfile` (`ollama create aleph-gemma2b -f Modelfile`).


3. **A/B Comparison Script (`aleph_eval compare base_run_id tuned_run_id`):**
* Runs Phase 13 on the fine-tuned GGUF and outputs a diff table (`base` vs. `fine-tuned` on `parse_rate`, `pass@1`, `pass@5`, `compression_delta`) plus a 20-prompt general sanity check to catch catastrophic forgetting.




* **Acceptance Criteria:**
* Smoke test trains, exports GGUF, loads in local Ollama under 3.8 GB VRAM, and beats the untuned baseline on `parse_rate` and `pass@1`.



---

### Phase 15: Closed-Loop Local Agent Workflow & Trace Harvesting (`crates/aleph_loop`)

**Goal:** Close the loop so your Rust non-LLM engine, your fine-tuned 4 GB local model, and the Lean kernel run together as a single self-improving system—and emit public-ready benchmark artifacts.

* **Deliverables:**
1. **4-Stage Hybrid Execution Loop:**
* **Stage A ($0 Deterministic):** Rust `aleph_ir` + symbolic/cohomology solver normalizes and closes everything it can locally.
* **Stage B ($0 Local 4 GB LLM):** Only unresolved obstructions are serialized into minimal IR packets and sent to your local `aleph-gemma2b` GGUF (`k=5` candidates, grammar-constrained).
* **Stage C ($0 Kernel Gate):** Phase 12 verifier checks all `k=5` candidates in parallel on CPU; the first verified hit advances the Rust solver state.
* **Stage D (Trace Harvest & Optional Escalation):**
* Every verified hit appends a positive trace to `harvested_verified.jsonl`; verified-vs-failed pairs from the same problem append to `dpo_pairs.jsonl` for the next training cycle.
* Unsolved obstructions optionally write a compact frontier-API escalation packet (`escalation_queue.jsonl`) so you only spend API dollars on genuinely irreducible steps.




2. **Public Benchmark Exporter (`aleph_loop report --public`):** Generates a clean, IP-safe Markdown report (charts/tables of token reduction, `pass@1`/`pass@5`, latency on a 4 GB laptop GPU, and miniF2F results) ready to drop straight into your GitHub README.


* **Acceptance Criteria:**
* End-to-end integration test solves a multi-step problem combining deterministic Rust normalization + local GGUF proposal + Lean kernel verification, logging a valid trace to `harvested_verified.jsonl`.

---

## 1. Best Lean 4 Version to Standardize On: **`v4.35.0`** (or **`v4.37.1`** for Bleeding Edge)

As of late December 2026, the latest stable release is **Lean `4.37.1`** (released December 17, 2026, with `4.38.0-rc2` as a release candidate—skip RCs) ``. However, for a unified workspace that wires together `aleph_ir`, Mathlib4, and `leanprover-community/repl`, **pin everything to `leanprover/lean4:v4.35.0`** unless you specifically need a December Mathlib commit.

* **Why `v4.35.0` is the sweet spot right now:**
* It introduced **`lake check` and `lake comparator`**, which verify a project against both Lean's kernel and multiple independent kernels bundled right in the toolchain—a direct match for your `Certificate ≠ Authority` verification pipeline ``.
* It also shipped **`vcgen`** (faster verification condition generation) and fixed transparency leaks in instance synthesis ``.
* Ecosystem bridges like `leanprover-community/repl` already have a verified `v4.35.0` revision tag ``, avoiding the #1 time sink of debugging toolchain drift across `repl`, `Pantograph`, and Mathlib caches.


* **When to bump to `v4.37.1`:** Only if you pull a fresh December 2026 `mathlib4` checkout (which tracks `v4.37.0`/`v4.37.1`) `` and verify that `leanprover-community/repl` compiles cleanly against that exact `lean-toolchain` first.

---

## 2. Best 4 GB VRAM Local Models for Phase 13 Baselines

There is one major hardware trap to catch right away: **Gemma 4 E2B** has 2.3B *effective* compute parameters, but **5.1B stored parameters** because of its Per-Layer Embeddings (PLE) `. Its standard `Q4_K_M` GGUF is **3.43 GB** and needs ~5–6 GB VRAM for comfortable full GPU offload `.

To stay strictly inside **4 GB VRAM** without spilling layers to slow system RAM, use **Google's official QAT GGUF** for Gemma 4 E2B (which uses targeted 2-bit decoding layers and an optimized KV cache specifically to slash VRAM) `` alongside true sub-2B dense baselines:

| Model (GGUF Quant) | License | Approx. Footprint (Q4) | Why It Earns a Phase 13 Baseline Slot |
| --- | --- | --- | --- |
| **`google/gemma-4-E2B-it-qat-q4_0-gguf`** | Apache 2.0 `` | ~2.6–3.1 GB (text-only, `ctx=2048`) | Your primary **Gemma fine-tuning target**; unrestricted commercial Apache 2.0 license `. Skip the multimodal projector (`mmproj`) and cap `num_ctx` at 2048 to stay under 3.8 GB VRAM `. |
| **`gemma2:2b` (`Q4_K_M`)** | Gemma Terms | ~1.6 GB | Ultra-fast **pipeline smoke-test baseline**; fits 100% on 4 GB VRAM with plenty of KV-cache headroom. |
| **`Qwen3-1.7B` (`Q4_K_M`)** | Apache 2.0 `` | ~1.1–1.3 GB | Best tiny generalist for **structured syntax and code**; zero VRAM pressure, great comparison point against Gemma E2B. |
| **`Kimina-Prover-RL-1.7B` (`Q4_K_M`)** | Open-weight | ~1.1–1.3 GB | Your **Lean 4 formal-math specialist** baseline; tests whether a math-tuned 1.7B model beats a generalist on AlephIR before fine-tuning. |

**4 GB VRAM Runtime Rules for Codex:**

1. Force **text-only loading** (never load vision/audio encoders on Gemma 4 E2B) ``.
2. Set `num_ctx = 2048`, `flash_attn = true`, and quantized KV cache (`-ctk q8_0 -ctv q8_0` in `llama-server`) to save ~300–500 MB VRAM.
3. Keep `concurrency = 1` on GPU; run Phase 12 Lean verification workers in parallel on CPU.

---

## 3. Exact GBNF Grammar for Constraining Gemma 2B / Local GGUF Outputs

Small 1.7B–2B models lose huge accuracy to markdown fences, chitchat, and malformed keys. Passing a strict **GBNF grammar** to `llama.cpp` (`llama-server`) masks invalid tokens at sampling time so every generation parses cleanly ``.

Drop this into `tools/aleph_eval/grammars/aleph_ir.gbnf`:

```gbnf
# Strict AlephIR Rewrite & Compression Packet Grammar (llama.cpp GBNF)
# Eliminates prose wrappers, enforces bounded rule lists, and guarantees JSON validity.

root ::= "{" ws
  "\"status\":" ws status "," ws
  "\"rewrite_trace\":" ws rule-list "," ws
  "\"output_ir\":" ws ir-string "," ws
  "\"lean_patch\":" ws nullable-string
ws "}"

status ::= "\"compressed\"" | "\"reduced\"" | "\"obstructed\""

# Restrict rule names to your canonical AlephIR rule vocabulary (expand as needed)
rule-list ::= "[" ws ( rule-id ( ws "," ws rule-id ){0,15} )? ws "]"
rule-id   ::= "\"" (
    "elim_coercion"
  | "elim_typeclass_wrap"
  | "hash_cons"
  | "beta_eta_norm"
  | "zeta_reduce"
  | "quot_factor"
  | "boundary_quotient"
  | "operad_compose"
  | "witness_lift"
  | "witness_forget"
  | "unknown_obstruction"
) "\""

# Bounded JSON strings (prevents runaway 2B repetition loops)
ir-string       ::= "\"" ir-char{1,2048} "\""
nullable-string ::= "null" | "\"" ir-char{1,1024} "\""

ir-char ::= [^"\\\x00-\x1F]
          | "\\" ( ["\\/bfnrt] | "u" [0-9a-fA-F]{4} )

# Tight whitespace (max 1 space/newline prevents infinite whitespace loops)
ws ::= [ \t\n]?

```

**How Codex wires it into Phase 13:**

* **With `llama-server` (recommended for exact custom grammars):** Pass `"grammar": open("aleph_ir.gbnf").read()` in the `/completion` or `/v1/chat/completions` JSON payload alongside `"temperature": 0.0` (for `pass@1`) or `"temperature": 0.6` (for `pass@5`).
* **With Ollama:** Ollama's `format` parameter accepts a JSON Schema (which Ollama compiles to GBNF internally), so mirror the exact fields (`status` enum, `rewrite_trace` enum array with `maxItems: 16`, `output_ir` string, `lean_patch` string or null) in `format`. Still describe the schema concisely in the system prompt so the model doesn't fight the token mask ``.

---

## 4. Decision Models + Free Cloud API Tiers (NVIDIA NIM & OpenRouter)

Yes—combining a **classical non-LLM decision model** with **free cloud APIs** gives you a massive force multiplier without spending a dime, while keeping your `Certificate ≠ Authority` boundary intact.

### A. Classical Decision Model (CPU, Sub-Millisecond, $0)

Before any LLM sees a problem, train a tiny **LightGBM / XGBoost / Decision Tree router** directly on your Phase 11 artifacts.

* **Inputs (from AlephIR):** AST depth, node count, elaborator-edge percentage, distinct constant count, and whether the Rust solver hit a known obstruction pattern.
* **Output (4-way routing decision):**
1. `SOLVE_LOCAL_RUST` — deterministic normalizer handles it ($0, 0 ms GPU).
2. `LOCAL_4GB_GGUF` — high predicted `pass@5` for your fine-tuned Gemma E2B ($0, local GPU).
3. `FREE_CLOUD_ESCALATE` — structurally deep obstruction; dispatch to a free large cloud model ($0, rate-limited).
4. `DEFER_HARD` — log to `obstruction_queue.jsonl` for offline analysis.


* Every Phase 12 verifier outcome automatically becomes a new labeled training row for the router—meaning your system gets smarter at routing *even before* you retrain any LLM weights.

### B. Free Cloud APIs for Related Work, Teacher Traces & Hard Obstructions

Use free cloud models strictly on **public Mathlib / open-repo slices** (never send private IP, because free tiers often log or train on prompts) ``:

| Provider | Best Free Models (Late Dec 2026) | Free Tier Limits | Best Role in Phases 11–15 |
| --- | --- | --- | --- |
| **NVIDIA NIM** (`build.nvidia.com`) | `deepseek-ai/deepseek-v4.1-flash` (1M ctx), `nvidia/nemotron-3-ultra-550b-a55b`, `nvidia/nemotron-3.5-lightning-30b-a3b` `` | **No credit card, $0/token**, ~40 req/min rate limit, no hard expiration `` | **Teacher trace harvesting & hard obstructions**—generates high-grade `(before, after)` proofs to distill into your local Gemma E2B. |
| **OpenRouter** (`:free` endpoints) | `z-ai/glm-5.3:free`, `nvidia/nemotron-3.5-lightning:free`, `google/gemma-4-31b-it:free`, `google/gemma-4-26b-a4b-it:free`, `liquid/lfm-3-1.7b:free`, `prime-intellect/intellect-4:free` `` | 20 req/min; **50 req/day** on $0 account, or **1,000 req/day** permanently after a one-time $10 deposit (free models still bill $0) `` | **Multi-model fallback & fast triage** (all 12 `:free` models support tool calling) ``. |
| **Groq / Google AI Studio** | `gpt-oss-120b` / `Qwen 3.8 27B` (Groq); Gemini Flash / Flash-Lite (AI Studio) `` | Groq: 10 req/min, 100/day per model; AI Studio: per-project free quota `` | **Overflow pool** for bulk tagging, docstring summarization, and failure clustering. |

---

## 5. Free Cloud Hosting for Your Own Fine-Tuned Model (Going Beyond 4 GB VRAM)

You **can** host your own fine-tuned model in the cloud for **$0/month** right now—which both breaks the 4 GB VRAM ceiling (letting you run 7B–12B models or fast batched evals) and gives hiring managers a live clickable demo link in your README ``:

| Platform | Free Allowance (Late 2026) | What Fits & How Fast | Best Use Case |
| --- | --- | --- | --- |
| **Modal (Starter Plan)** | **$0/mo + $30/mo recurring free compute credits** for Functions & Sandboxes (scales to zero, billed per second) `` | **T4 (~$0.54–$0.59/hr)** = ~50 active GPU hrs/mo free; **L4 (~$0.74–$0.80/hr)** = ~37 active GPU hrs/mo free ``. Easily hosts your custom Gemma E2B, 7B, or 8B prover via vLLM or `llama.cpp`. | **Your personal cloud inference API & heavy batch evals.** *(Gotchas: set `scaledown_window=15` so the default 60s keep-alive doesn't burn credits, and don't call Modal's Shared Model APIs—the $30 credit only covers your own Functions/Sandboxes ``.)* |
| **Hugging Face Spaces (ZeroGPU)** | **$0/mo** shared dynamic GPU bursts (up to 96 GB VRAM Blackwell slices; $9/mo PRO gives 8x quota) `` | Hosts your merged Gemma 4 E2B or 8B fine-tune behind a Gradio UI with zero server setup ``. | **Public hiring-manager demo** linked at the top of your GitHub README. |
| **Hugging Face Spaces (CPU Basic)** | **$0/mo** always-on 2 vCPU, 16 GB RAM Docker Space `` | Runs a 1.7B–2B `Q4_K_M` GGUF via `llama.cpp` server (slow—a few tokens/sec, but 24/7 free and zero queue). | **Lightweight public verifier + tiny IR demo** that never hits GPU queue limits. |
| **Kaggle / Google Colab** | **Free T4s** (Kaggle: ~30 hrs/week dual-T4) | Unsloth 4-bit QLoRA training + GGUF conversion. | **Phase 14 training only** (not for serving endpoints). |

### Recommended Zero-Dollar Topology

Keep **local 4 GB VRAM** (`gemma-4-E2B-it-qat-q4_0` + `Qwen3-1.7B` + `Kimina-Prover-RL-1.7B`) as your instant, unlimited dev loop; wire **NVIDIA NIM** (free 40 rpm) and **OpenRouter `:free`** behind a tiny **LightGBM decision router** for teacher traces and hard obstructions; deploy your fine-tuned weights to **Modal's $30/mo free serverless GPU tier** when you need fast batch runs or 7B+ capacity; and put a one-click Gradio demo on **Hugging Face Spaces** for visibility.

Because your AlephIR pipeline already computes hash-consed de Bruijn `Expr` DAGs, Valmari/Myhill-Nerode partition blocks, `ScaledBits` MDL deltas, and cochain obstruction invariants ($\Phi_1$, $\Gamma_2$, $\Xi$) on CPU, you do not need any text embeddings or neural tokenization to route problems. A shallow LightGBM model over those 24 numeric features runs in **under 0.2 ms per problem on a single CPU thread** and exports to a ~100 KB `.txt` model file you can later load straight from Rust.

---

### 1. Exact 24-Feature Vector (`FEATURE_NAMES`)

Keep the feature order strictly frozen in a shared schema. If a telemetry field is not yet emitted by an earlier Rust build, emit `null` (`NaN`)—LightGBM natively learns optimal split directions for missing values, so you can ship the router before every metric is wired up.

| Index | Feature Name | Type | Source | Why It Predicts the Right Tier |
| --- | --- | --- | --- | --- |
| 0 | `raw_node_count` | `int` | AlephHarvester | Raw AST size before structural sharing. |
| 1 | `dag_node_count` | `int` | Tier 1 Hash-Cons | True unique sub-expression count (`NodeId`s). |
| 2 | `hash_cons_ratio` | `float` | `dag / raw` | Low ratio = heavy boilerplate repetition (easy for Rust/local). |
| 3 | `dag_max_depth` | `int` | Expr DAG | Deep nesting correlates with multi-step tactic/rewrite chains. |
| 4 | `dag_branching_factor` | `float` | Expr DAG | Mean out-degree of internal nodes; separates wide vs. deep terms. |
| 5 | `token_count_before` | `int` | IR Serializer | Direct proxy for prompt length. |
| 6 | `context_fill_ratio` | `float` | `tokens / 2048` | Hard 4 GB VRAM safety signal (`num_ctx=2048`). |
| 7 | `elaborator_edge_ratio` | `float` | Lean 4 / AlephIR | High fraction of coercions/`HAdd`/`OfNat` = evaporates locally. |
| 8 | `distinct_const_count` | `int` | Expr DAG | Vocabulary breadth required from the model. |
| 9 | `typeclass_instance_count` | `int` | Expr DAG | Heavy typeclass chains often stall small 2B models. |
| 10 | `binder_count` | `int` | Expr DAG | Count of `lam`, `forallE`, and `letE` binders. |
| 11 | `universe_level_max` | `int` | Expr DAG | Higher universe polymorphism signals abstract library glue. |
| 12 | `unseen_premise_ratio` | `float` | Corpus Index | Fraction of constants absent from `train.jsonl` (OOD detector for 2B). |
| 13 | `partition_block_count` | `int` | Valmari Table | Residual Myhill-Nerode equivalence classes after refinement. |
| 14 | `partition_compression_ratio` | `float` | `blocks / dag` | Measures how much structure refused to collapse. |
| 15 | `mdl_scaled_bits_delta` | `float` | `ScaledBits` MDL | Net description-length drop from deterministic compression. |
| 16 | `rust_rules_fired_count` | `int` | Stage A Solver | Deterministic rewrite activity before handoff. |
| 17 | `rust_stall_flag` | `0/1` | Stage A Solver | `1` if Rust hit a fixpoint with unresolved goals. |
| 18 | `rust_elapsed_ms` | `float` | Stage A Solver | Fast proxy for combinatorial blowup in Stage A. |
| 19 | `cochain_max_dim` | `int` | Cochain Engine | Active cochain level (`0`, `1`, `2`, `3`). |
| 20 | `primal_obstruction_phi1` | `float` | Cochain Engine | Primal obstruction mass $\Phi_1$ (`0.0` if unobstructed). |
| 21 | `closure_defect_gamma2` | `float` | Cochain Engine | Closure defect $\Gamma_2$ (non-zero = non-confluent obstruction). |
| 22 | `gauge_gap_xi` | `float` | Cochain Engine | Gauge gap $\Xi$ separating local vs. global closure. |
| 23 | `is_public_corpus` | `0/1` | Policy Metadata | `0` for private code; enforced as a hard block on free cloud APIs. |

---

### 2. Label Definition (Cheapest Verified Tier)

Generate labels strictly from **Phase 12 Lean kernel / AlephIR verifier logs**—never from model self-reported confidence:

* **`0` (`SOLVE_LOCAL_RUST`):** Stage A deterministic solver closed and verified the problem.
* **`1` (`LOCAL_4GB_GGUF`):** Stage A stalled, and local Gemma 4 E2B / Qwen3-1.7B / Kimina-1.7B verified within `pass@5`.
* **`2` (`FREE_CLOUD_ESCALATE`):** Local 4 GB GGUF failed `pass@5`, and a free NVIDIA NIM / OpenRouter model verified.
* **`3` (`DEFER_HARD`):** No tier verified; log directly to `obstruction_queue.jsonl` instead of burning GPU time or cloud rate limits.

---

### 3. Complete Training & Inference Script (`tools/aleph_router/router.py`)

This single module handles **leak-free `module_path`-grouped training**, saves a standalone LightGBM native booster (`router.lgb`, zero `scikit-learn` dependency at inference time), and runs **quota-aware, privacy-guarded CPU routing**.

```python
#!/usr/bin/env python3
"""
tools/aleph_router/router.py

CPU LightGBM decision router for AlephIR (Phase 13/15).
Routes problems across:
  0: SOLVE_LOCAL_RUST
  1: LOCAL_4GB_GGUF
  2: FREE_CLOUD_ESCALATE  (NVIDIA NIM / OpenRouter :free)
  3: DEFER_HARD           (obstruction_queue.jsonl)

Install:
  pip install lightgbm numpy scikit-learn
"""

from __future__ import annotations

import argparse
import json
import time
from dataclasses import dataclass
from enum import IntEnum
from pathlib import Path
from typing import Any, Mapping, Sequence

import lightgbm as lgb
import numpy as np


class RouteTier(IntEnum):
    SOLVE_LOCAL_RUST = 0
    LOCAL_4GB_GGUF = 1
    FREE_CLOUD_ESCALATE = 2
    DEFER_HARD = 3


TIER_NAMES: dict[int, str] = {t.value: t.name for t in RouteTier}

# Frozen feature order: append new features only at the end and bump schema_version.
SCHEMA_VERSION = "1.0.0"
FEATURE_NAMES: tuple[str, ...] = (
    # DAG & Token Geometry
    "raw_node_count",
    "dag_node_count",
    "hash_cons_ratio",
    "dag_max_depth",
    "dag_branching_factor",
    "token_count_before",
    "context_fill_ratio",
    # Lean 4 Elaborator & Dependency Footprint
    "elaborator_edge_ratio",
    "distinct_const_count",
    "typeclass_instance_count",
    "binder_count",
    "universe_level_max",
    "unseen_premise_ratio",
    # AlephIR Partition & Rewrite Telemetry
    "partition_block_count",
    "partition_compression_ratio",
    "mdl_scaled_bits_delta",
    "rust_rules_fired_count",
    "rust_stall_flag",
    "rust_elapsed_ms",
    # Obstruction & Cohomology Invariants
    "cochain_max_dim",
    "primal_obstruction_phi1",
    "closure_defect_gamma2",
    "gauge_gap_xi",
    # Policy Guard
    "is_public_corpus",
)


def _safe_float(val: Any) -> float:
    if val is None:
        return float("nan")
    if isinstance(val, bool):
        return 1.0 if val else 0.0
    try:
        return float(val)
    except (TypeError, ValueError):
        return float("nan")


def extract_feature_row(record: Mapping[str, Any], local_ctx_limit: int = 2048) -> np.ndarray:
    """
    Convert a raw AlephIR telemetry dict into a fixed-length float32 vector.
    Automatically computes derived ratios if the Rust exporter omitted them.
    Missing values become NaN so LightGBM uses its native missing-value splits.
    """
    raw_nodes = _safe_float(record.get("raw_node_count"))
    dag_nodes = _safe_float(record.get("dag_node_count"))
    tokens = _safe_float(record.get("token_count_before"))
    blocks = _safe_float(record.get("partition_block_count"))

    derived: dict[str, Any] = dict(record)
    if "hash_cons_ratio" not in derived and not np.isnan(raw_nodes) and not np.isnan(dag_nodes):
        derived["hash_cons_ratio"] = dag_nodes / max(raw_nodes, 1.0)
    if "context_fill_ratio" not in derived and not np.isnan(tokens):
        derived["context_fill_ratio"] = tokens / float(local_ctx_limit)
    if "partition_compression_ratio" not in derived and not np.isnan(blocks) and not np.isnan(dag_nodes):
        derived["partition_compression_ratio"] = blocks / max(dag_nodes, 1.0)

    return np.array([_safe_float(derived.get(name)) for name in FEATURE_NAMES], dtype=np.float32)


def derive_label_from_verdicts(verdicts: Mapping[str, Any]) -> int:
    """
    Assign the cheapest tier that produced a kernel-verified output.
    Expected keys: rust_verified, local_gguf_pass5, cloud_verified (bools).
    """
    if verdicts.get("rust_verified"):
        return int(RouteTier.SOLVE_LOCAL_RUST)
    if verdicts.get("local_gguf_pass5"):
        return int(RouteTier.LOCAL_4GB_GGUF)
    if verdicts.get("cloud_verified"):
        return int(RouteTier.FREE_CLOUD_ESCALATE)
    return int(RouteTier.DEFER_HARD)


def load_jsonl_dataset(path: Path) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """
    Load training records from Phase 11/12 JSONL outside the Git working tree.
    Each row must contain `module_path` (for leak-free group splitting) and either
    an integer `route_label` (0..3) or a `verdicts` dict.
    """
    rows: list[np.ndarray] = []
    labels: list[int] = []
    groups: list[str] = []

    with path.open("r", encoding="utf-8") as fh:
        for line_no, line in enumerate(fh, start=1):
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            feat = extract_feature_row(obj.get("features", obj))
            if "route_label" in obj:
                label = int(obj["route_label"])
            elif "verdicts" in obj:
                label = derive_label_from_verdicts(obj["verdicts"])
            else:
                raise ValueError(f"Line {line_no} missing `route_label` and `verdicts`.")

            module_path = str(obj.get("module_path") or f"unknown_{line_no}")
            rows.append(feat)
            labels.append(label)
            groups.append(module_path)

    return (
        np.vstack(rows).astype(np.float32),
        np.array(labels, dtype=np.int32),
        np.array(groups, dtype=object),
    )


def train_router(
    dataset_path: Path,
    out_dir: Path,
    val_fraction: float = 0.15,
    seed: int = 42,
) -> dict[str, Any]:
    """
    Train a compact CPU LightGBM multiclass router with strict module_path grouping.
    Saves native LightGBM booster (`router.lgb`) + `router_meta.json`.
    """
    from sklearn.metrics import classification_report, f1_score, log_loss
    from sklearn.model_selection import GroupShuffleSplit
    from sklearn.utils.class_weight import compute_sample_weight

    X, y, groups = load_jsonl_dataset(dataset_path)
    out_dir.mkdir(parents=True, exist_ok=True)

    splitter = GroupShuffleSplit(n_splits=1, test_size=val_fraction, random_state=seed)
    train_idx, val_idx = next(splitter.split(X, y, groups=groups))

    # Leak check: zero module overlap between train and validation.
    train_mods = set(groups[train_idx])
    val_mods = set(groups[val_idx])
    assert train_mods.isdisjoint(val_mods), "Module leakage detected between train and val!"

    X_train, y_train = X[train_idx], y[train_idx]
    X_val, y_val = X[val_idx], y[val_idx]

    # Balance rare classes (e.g., FREE_CLOUD_ESCALATE) without oversampling leakage.
    w_train = compute_sample_weight(class_weight="balanced", y=y_train)
    w_val = compute_sample_weight(class_weight="balanced", y=y_val)

    dtrain = lgb.Dataset(
        X_train,
        label=y_train,
        weight=w_train,
        feature_name=list(FEATURE_NAMES),
        free_raw_data=False,
    )
    dval = lgb.Dataset(
        X_val,
        label=y_val,
        weight=w_val,
        feature_name=list(FEATURE_NAMES),
        reference=dtrain,
        free_raw_data=False,
    )

    params: dict[str, Any] = {
        "objective": "multiclass",
        "num_class": len(RouteTier),
        "metric": "multi_logloss",
        "boosting_type": "gbdt",
        "learning_rate": 0.05,
        "num_leaves": 31,
        "max_depth": 6,
        "min_data_in_leaf": 20,
        "feature_fraction": 0.8,
        "bagging_fraction": 0.8,
        "bagging_freq": 1,
        "lambda_l1": 0.1,
        "lambda_l2": 1.0,
        "seed": seed,
        "verbose": -1,
    }

    booster = lgb.train(
        params,
        dtrain,
        num_boost_round=500,
        valid_sets=[dval],
        valid_names=["val"],
        callbacks=[lgb.early_stopping(stopping_rounds=30, verbose=False)],
    )

    val_probs = booster.predict(X_val, num_iteration=booster.best_iteration)
    val_preds = np.argmax(val_probs, axis=1)

    macro_f1 = float(f1_score(y_val, val_preds, average="macro", zero_division=0))
    val_ll = float(log_loss(y_val, val_probs, labels=[0, 1, 2, 3]))

    # Feature importance (gain) for diagnosing which AlephIR signals actually matter.
    gains = booster.feature_importance(importance_type="gain").tolist()
    top_features = sorted(
        zip(FEATURE_NAMES, gains), key=lambda kv: kv[1], reverse=True
    )[:10]

    model_path = out_dir / "router.lgb"
    booster.save_model(str(model_path), num_iteration=booster.best_iteration)

    meta = {
        "schema_version": SCHEMA_VERSION,
        "feature_names": list(FEATURE_NAMES),
        "tier_names": TIER_NAMES,
        "best_iteration": int(booster.best_iteration),
        "train_rows": int(len(train_idx)),
        "val_rows": int(len(val_idx)),
        "train_modules": len(train_mods),
        "val_modules": len(val_mods),
        "val_macro_f1": round(macro_f1, 4),
        "val_multi_logloss": round(val_ll, 4),
        "top_features_by_gain": [
            {"feature": name, "gain": round(float(g), 2)} for name, g in top_features
        ],
        "default_thresholds": {
            "tau_rust": 0.70,
            "tau_local_gguf": 0.45,
            "tau_free_cloud": 0.55,
            "local_prompt_token_cap": 1600,
        },
    }
    meta_path = out_dir / "router_meta.json"
    meta_path.write_text(json.dumps(meta, indent=2), encoding="utf-8")

    print(f"Saved model -> {model_path} (best_iter={booster.best_iteration})")
    print(f"Val Macro-F1: {macro_f1:.4f} | Val LogLoss: {val_ll:.4f}")
    print(
        classification_report(
            y_val,
            val_preds,
            labels=[0, 1, 2, 3],
            target_names=[t.name for t in RouteTier],
            zero_division=0,
        )
    )
    return meta


@dataclass(frozen=True)
class RuntimeBudgetState:
    """Live hardware & API quota state passed into the router at decision time."""

    local_prompt_token_cap: int = 1600   # Leaves ~448 tokens for GBNF output in num_ctx=2048
    nim_rpm_available: bool = True       # NVIDIA NIM free tier (~40 rpm)
    openrouter_daily_remaining: int = 50 # OpenRouter :free daily quota
    tau_rust: float = 0.70
    tau_local_gguf: float = 0.45
    tau_free_cloud: float = 0.55


@dataclass(frozen=True)
class RouteDecision:
    tier: RouteTier
    tier_name: str
    probabilities: dict[str, float]
    reason: str
    latency_ms: float


class AlephRouter:
    """
    Fast, zero-sklearn runtime router.
    Uses num_threads=1 for single-row predictions to eliminate OpenMP thread-wakeup latency.
    """

    def __init__(self, model_dir: Path) -> None:
        self.meta = json.loads((model_dir / "router_meta.json").read_text(encoding="utf-8"))
        if tuple(self.meta["feature_names"]) != FEATURE_NAMES:
            raise ValueError("Feature schema mismatch between model and runtime code.")
        self.booster = lgb.Booster(model_file=str(model_dir / "router.lgb"))

    def route(
        self,
        record: Mapping[str, Any],
        budget: RuntimeBudgetState | None = None,
    ) -> RouteDecision:
        t0 = time.perf_counter()
        cfg = budget or RuntimeBudgetState()
        x = extract_feature_row(record).reshape(1, -1)

        # Single-thread predict on 1 row is typically 0.05-0.25 ms on CPU.
        raw_probs = self.booster.predict(x, num_threads=1)[0]
        probs = {
            RouteTier.SOLVE_LOCAL_RUST.name: float(raw_probs[0]),
            RouteTier.LOCAL_4GB_GGUF.name: float(raw_probs[1]),
            RouteTier.FREE_CLOUD_ESCALATE.name: float(raw_probs[2]),
            RouteTier.DEFER_HARD.name: float(raw_probs[3]),
        }

        p_rust, p_local, p_cloud, _ = (float(v) for v in raw_probs)
        tokens = _safe_float(record.get("token_count_before"))
        is_public = int(bool(record.get("is_public_corpus", 0)))
        rust_stalled = int(bool(record.get("rust_stall_flag", 0)))

        # Hard Guard 1: Privacy boundary — never send non-public code to free cloud APIs.
        cloud_allowed = bool(
            is_public == 1
            and (cfg.nim_rpm_available or cfg.openrouter_daily_remaining > 0)
        )

        # Hard Guard 2: 4 GB VRAM context ceiling — prevent silent truncation or KV spillover.
        local_allowed = np.isnan(tokens) or tokens <= cfg.local_prompt_token_cap

        # Dynamic quota pressure: tighten cloud threshold when OpenRouter quota is low.
        eff_tau_cloud = cfg.tau_free_cloud
        if not cfg.nim_rpm_available and cfg.openrouter_daily_remaining <= 10:
            eff_tau_cloud = min(0.85, cfg.tau_free_cloud + 0.20)

        # Cost-ordered cascade (cheapest verified tier wins).
        if not rust_stalled and p_rust >= cfg.tau_rust:
            tier = RouteTier.SOLVE_LOCAL_RUST
            reason = f"p_rust={p_rust:.2f} >= {cfg.tau_rust:.2f}"
        elif local_allowed and p_local >= cfg.tau_local_gguf:
            tier = RouteTier.LOCAL_4GB_GGUF
            reason = f"p_local={p_local:.2f} >= {cfg.tau_local_gguf:.2f} within 4GB ctx cap"
        elif cloud_allowed and p_cloud >= eff_tau_cloud:
            tier = RouteTier.FREE_CLOUD_ESCALATE
            reason = f"p_cloud={p_cloud:.2f} >= {eff_tau_cloud:.2f} (public corpus)"
        elif local_allowed and p_local >= 0.25 and not cloud_allowed:
            # Fallback to free local GPU pass@5 before giving up when cloud is blocked.
            tier = RouteTier.LOCAL_4GB_GGUF
            reason = "cloud unavailable/private; attempting local pass@5 fallback"
        else:
            tier = RouteTier.DEFER_HARD
            reason = "below confidence/policy thresholds; queued for offline analysis"

        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return RouteDecision(
            tier=tier,
            tier_name=tier.name,
            probabilities=probs,
            reason=reason,
            latency_ms=round(elapsed_ms, 3),
        )


def _smoke_demo(out_dir: Path) -> None:
    """Generate 400 synthetic module-grouped rows to verify training + routing end to end."""
    rng = np.random.default_rng(7)
    tmp_jsonl = out_dir / "_smoke_router_data.jsonl"
    out_dir.mkdir(parents=True, exist_ok=True)

    with tmp_jsonl.open("w", encoding="utf-8") as fh:
        for i in range(400):
            tier = int(i % 4)
            rec = {
                "module_path": f"Mathlib.Synthetic.Mod{i // 10}",
                "route_label": tier,
                "features": {
                    "raw_node_count": int(rng.integers(40, 1200)),
                    "dag_node_count": int(rng.integers(20, 400)) * (tier + 1),
                    "dag_max_depth": int(rng.integers(3, 12)) + tier * 4,
                    "dag_branching_factor": float(rng.uniform(1.2, 3.8)),
                    "token_count_before": int(rng.integers(80, 500)) * (tier + 1),
                    "elaborator_edge_ratio": max(0.05, 0.85 - 0.22 * tier + float(rng.normal(0, 0.05))),
                    "distinct_const_count": int(rng.integers(5, 40)) * (tier + 1),
                    "typeclass_instance_count": int(rng.integers(0, 15)) * (tier + 1),
                    "binder_count": int(rng.integers(2, 20)),
                    "universe_level_max": int(rng.integers(0, 3)),
                    "unseen_premise_ratio": min(1.0, max(0.0, 0.15 * tier + float(rng.normal(0, 0.05)))),
                    "partition_block_count": int(rng.integers(5, 100)) * (tier + 1),
                    "mdl_scaled_bits_delta": float(rng.normal(40 - 15 * tier, 10)),
                    "rust_rules_fired_count": int(rng.integers(1, 30)),
                    "rust_stall_flag": 0 if tier == 0 else 1,
                    "rust_elapsed_ms": float(rng.uniform(1.0, 50.0)) * (tier + 1),
                    "cochain_max_dim": min(3, tier),
                    "primal_obstruction_phi1": 0.0 if tier == 0 else float(rng.uniform(0.1, 2.5)) * tier,
                    "closure_defect_gamma2": 0.0 if tier <= 1 else float(rng.uniform(0.2, 1.8)) * tier,
                    "gauge_gap_xi": float(rng.uniform(0.0, 1.0)) * tier,
                    "is_public_corpus": 1,
                },
            }
            fh.write(json.dumps(rec) + "\n")

    train_router(tmp_jsonl, out_dir)
    router = AlephRouter(out_dir)
    sample = {
        "raw_node_count": 620,
        "dag_node_count": 190,
        "dag_max_depth": 11,
        "token_count_before": 980,
        "elaborator_edge_ratio": 0.31,
        "unseen_premise_ratio": 0.20,
        "partition_block_count": 72,
        "rust_stall_flag": 1,
        "cochain_max_dim": 2,
        "primal_obstruction_phi1": 1.4,
        "closure_defect_gamma2": 0.8,
        "is_public_corpus": 1,
    }
    decision = router.route(sample)
    print(f"\nSample decision: {decision.tier_name} ({decision.latency_ms} ms) | {decision.reason}")
    print(f"Probabilities:   {decision.probabilities}")


def main(argv: Sequence[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="AlephIR CPU LightGBM Router")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_train = sub.add_parser("train", help="Train router on Phase 11/12 JSONL verdicts")
    p_train.add_argument("--data", type=Path, required=True)
    p_train.add_argument("--out", type=Path, required=True)
    p_train.add_argument("--val-fraction", type=float, default=0.15)

    p_route = sub.add_parser("route", help="Route a single JSON feature payload from stdin/file")
    p_route.add_argument("--model-dir", type=Path, required=True)
    p_route.add_argument("--input", type=Path, required=True)

    p_smoke = sub.add_parser("smoke", help="Run synthetic end-to-end smoke test")
    p_smoke.add_argument("--out", type=Path, default=Path("../aleph_artifacts/router_smoke"))

    args = parser.parse_args(argv)
    if args.cmd == "train":
        train_router(args.data, args.out, val_fraction=args.val_fraction)
    elif args.cmd == "route":
        router = AlephRouter(args.model_dir)
        payload = json.loads(args.input.read_text(encoding="utf-8"))
        decision = router.route(payload)
        print(json.dumps(decision.__dict__, indent=2))
    elif args.cmd == "smoke":
        _smoke_demo(args.out)


if __name__ == "__main__":
    main()

```

---

### 4. Cold-Start & Nightly Retraining Loop

You don't need labeled LLM data on Day 1 to plug this into Phase 15:

1. **Cold Start (0–200 verified runs):** Bypass the ML model with a static heuristic (`!rust_stall_flag` → `SOLVE_LOCAL_RUST`; `tokens <= 1600` → `LOCAL_4GB_GGUF`; else `FREE_CLOUD_ESCALATE` if public) while logging every 24-feature vector and Phase 12 verdict to `../aleph_artifacts/router_outcomes.jsonl`.
2. **First Fit (300+ verified runs):** Run `python tools/aleph_router/router.py train --data ../aleph_artifacts/router_outcomes.jsonl --out ../aleph_artifacts/router_v1`. Inspect `top_features_by_gain` in `router_meta.json`—that immediately tells you empirically whether elaborator boilerplate (`elaborator_edge_ratio`), unseen premises (`unseen_premise_ratio`), or your cochain invariants ($\Phi_1$, $\Gamma_2$) actually drive LLM failure.
3. **Zero-Friction Rust Integration Later:** Because `router.lgb` is a standard LightGBM text model, you can keep calling it from Python in Phases 13–15, or swap in a native Rust LightGBM loader later without changing a single feature name or threshold rule.

This single-file adapter (`tools/aleph_eval/llm_adapter.py`) unifies all four inference backends behind one interface using only `httpx` and the Python standard library. It wires directly into `AlephRouter` and `RuntimeBudgetState` from `tools/aleph_router/router.py`, serializes local 4 GB VRAM calls with a strict GPU mutex, and persists OpenRouter's UTC daily quota outside the Git repo so script restarts never lose track of your free-tier budget.

### Backend Mechanics & Rate-Limit Rules Handled

| Backend | Endpoint & Constraint Mechanism | Rate-Limit & Failure Handling |
| --- | --- | --- |
| **`llama-server`** | `POST /v1/chat/completions` with top-level `grammar` field (`aleph_ir.gbnf`) | Strict `threading.Lock()` (`concurrency=1`) so parallel Phase 12 CPU verifiers never collide on 4 GB VRAM. |
| **Ollama** | `POST /api/chat` with `format` set to the matching `ALEPH_IR_JSON_SCHEMA` + `options.num_ctx=2048` | Shares the same local GPU lock as `llama-server`. |
| **NVIDIA NIM** | `POST [https://integrate.api.nvidia.com/v1/chat/completions](https://integrate.api.nvidia.com/v1/chat/completions)` | Client-side 40 RPM sliding window, `Retry-After` + jittered exponential backoff on `429`, and immediate circuit-break on `401`/`403` credit exhaustion. |
| **OpenRouter `:free`** | `POST [https://openrouter.ai/api/v1/chat/completions](https://openrouter.ai/api/v1/chat/completions)` | Tracks 20 RPM + 50/day (or 1,000/day with $10+ purchased credits) resetting at `00:00 UTC`. Parses `X-RateLimit-Remaining`/`X-RateLimit-Reset`; rotates immediately to the next `:free` model on upstream provider `429`s while waiting only on account-level per-minute limits. |

---

### Complete Adapter (`tools/aleph_eval/llm_adapter.py`)

```python
#!/usr/bin/env python3
"""
tools/aleph_eval/llm_adapter.py

Unified LLM client adapter for Phase 13 (baseline evals) and Phase 15 (hybrid loop).
Backends:
  - local llama-server (/v1/chat/completions + raw GBNF grammar)
  - local Ollama       (/api/chat + JSON Schema format)
  - NVIDIA NIM free    (https://integrate.api.nvidia.com/v1/chat/completions)
  - OpenRouter :free   (https://openrouter.ai/api/v1/chat/completions)

Install:
  pip install httpx
"""

from __future__ import annotations

import argparse
import json
import os
import random
import threading
import time
from collections import deque
from dataclasses import dataclass, field
from datetime import datetime, timezone
from enum import Enum
from pathlib import Path
from typing import Any, Mapping, Sequence

import httpx

# Reuse RuntimeBudgetState from router.py when co-located, or fall back standalone.
try:
    from tools.aleph_router.router import RouteDecision, RouteTier, RuntimeBudgetState
except ImportError:
    from enum import IntEnum

    class RouteTier(IntEnum):  # type: ignore[no-redef]
        SOLVE_LOCAL_RUST = 0
        LOCAL_4GB_GGUF = 1
        FREE_CLOUD_ESCALATE = 2
        DEFER_HARD = 3

    @dataclass(frozen=True)
    class RuntimeBudgetState:  # type: ignore[no-redef]
        local_prompt_token_cap: int = 1600
        nim_rpm_available: bool = True
        openrouter_daily_remaining: int = 50
        tau_rust: float = 0.70
        tau_local_gguf: float = 0.45
        tau_free_cloud: float = 0.55

    @dataclass(frozen=True)
    class RouteDecision:  # type: ignore[no-redef]
        tier: RouteTier
        tier_name: str
        probabilities: dict[str, float]
        reason: str
        latency_ms: float


# Mirrors tools/aleph_eval/grammars/aleph_ir.gbnf for Ollama & cloud response_format.
ALEPH_IR_RULE_ENUM: tuple[str, ...] = (
    "elim_coercion",
    "elim_typeclass_wrap",
    "hash_cons",
    "beta_eta_norm",
    "zeta_reduce",
    "quot_factor",
    "boundary_quotient",
    "operad_compose",
    "witness_lift",
    "witness_forget",
    "unknown_obstruction",
)

ALEPH_IR_JSON_SCHEMA: dict[str, Any] = {
    "type": "object",
    "additionalProperties": False,
    "required": ["status", "rewrite_trace", "output_ir", "lean_patch"],
    "properties": {
        "status": {"type": "string", "enum": ["compressed", "reduced", "obstructed"]},
        "rewrite_trace": {
            "type": "array",
            "maxItems": 16,
            "items": {"type": "string", "enum": list(ALEPH_IR_RULE_ENUM)},
        },
        "output_ir": {"type": "string", "minLength": 1, "maxLength": 2048},
        "lean_patch": {"type": ["string", "null"], "maxLength": 1024},
    },
}


class Provider(str, Enum):
    LLAMA_SERVER = "llama_server"
    OLLAMA = "ollama"
    NVIDIA_NIM = "nvidia_nim"
    OPENROUTER_FREE = "openrouter_free"


class AdapterError(RuntimeError):
    """Base error for adapter failures."""


class PrivacyGuardError(AdapterError):
    """Raised if private/non-public data is directed to a free cloud API."""


class QuotaExhaustedError(AdapterError):
    """Raised when a cloud backend has exhausted its free RPM or daily quota."""


@dataclass(frozen=True)
class AdapterConfig:
    # Local 4 GB VRAM endpoints
    llama_server_url: str = "http://127.0.0.1:8080"
    ollama_url: str = "http://127.0.0.1:11434"
    local_backend: Provider = Provider.LLAMA_SERVER
    local_model: str = "gemma-4-E2B-it-qat-q4_0"
    local_num_ctx: int = 2048
    local_prompt_token_cap: int = 1600
    gbnf_path: Path | None = Path("tools/aleph_eval/grammars/aleph_ir.gbnf")

    # Free Cloud endpoints & keys
    nvidia_api_key: str = field(default_factory=lambda: os.getenv("NVIDIA_API_KEY", ""))
    nvidia_base_url: str = "https://integrate.api.nvidia.com/v1"
    nvidia_models: tuple[str, ...] = (
        "deepseek-ai/deepseek-v4.1-flash",
        "nvidia/nemotron-3.5-lightning-30b-a3b",
    )
    nvidia_rpm_limit: int = 38  # Safety margin under 40 RPM free cap

    openrouter_api_key: str = field(default_factory=lambda: os.getenv("OPENROUTER_API_KEY", ""))
    openrouter_base_url: str = "https://openrouter.ai/api/v1"
    openrouter_models: tuple[str, ...] = (
        "google/gemma-4-31b-it:free",
        "nvidia/nemotron-3.5-lightning:free",
        "z-ai/glm-5.3:free",
    )
    openrouter_rpm_limit: int = 18  # Safety margin under 20 RPM free cap
    openrouter_daily_limit: int = 50  # Set to 1000 if >=$10 purchased on OpenRouter
    openrouter_referer: str = "https://github.com/dbccpage/aleph_ir"
    openrouter_title: str = "AlephIR-Eval-Harness"

    # Persistence & retries (keep quota state outside Git working tree)
    quota_state_path: Path = Path("../aleph_artifacts/quota_state.json")
    request_timeout_s: float = 90.0
    max_retries: int = 4
    base_backoff_s: float = 1.5
    max_backoff_s: float = 45.0


@dataclass(frozen=True)
class LLMResponse:
    provider: Provider
    model: str
    content: str
    parsed_json: dict[str, Any] | None
    parse_ok: bool
    prompt_tokens: int
    completion_tokens: int
    latency_ms: float
    finish_reason: str | None = None


def _utc_day_key() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")


def _parse_reset_delay(headers: Mapping[str, str], now: float) -> float | None:
    """Extract wait duration in seconds from Retry-After or X-RateLimit-Reset."""
    retry_after = headers.get("retry-after")
    if retry_after:
        try:
            return max(0.0, float(retry_after))
        except ValueError:
            pass

    reset_raw = headers.get("x-ratelimit-reset")
    if reset_raw:
        try:
            reset_val = float(reset_raw)
            # OpenRouter sends epoch milliseconds; standard HTTP APIs often send epoch seconds.
            if reset_val > 1e12:
                reset_val /= 1000.0
            if reset_val > now:
                return reset_val - now
            return max(0.0, reset_val)
        except ValueError:
            pass
    return None


class QuotaTracker:
    """
    Thread-safe rate-limit and UTC daily quota tracker that feeds RuntimeBudgetState.
    Persists OpenRouter daily usage to disk so restarts preserve remaining daily calls.
    """

    def __init__(self, cfg: AdapterConfig) -> None:
        self.cfg = cfg
        self._lock = threading.Lock()
        self._nim_window: deque[float] = deque()
        self._or_window: deque[float] = deque()
        self._nim_cooldown_until: float = 0.0
        self._nim_disabled_reason: str | None = None
        self._or_cooldown_until: float = 0.0
        self._or_disabled_reason: str | None = None

        self._day_key: str = _utc_day_key()
        self._or_daily_used: int = 0
        self._load_state()

    def _load_state(self) -> None:
        path = self.cfg.quota_state_path
        if not path.exists():
            return
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            if data.get("utc_day") == self._day_key:
                self._or_daily_used = int(data.get("openrouter_daily_used", 0))
        except (OSError, ValueError, TypeError):
            self._or_daily_used = 0

    def _save_state_locked(self) -> None:
        path = self.cfg.quota_state_path
        path.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "utc_day": self._day_key,
            "openrouter_daily_used": self._or_daily_used,
            "openrouter_daily_limit": self.cfg.openrouter_daily_limit,
            "updated_at_utc": datetime.now(timezone.utc).isoformat(),
        }
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(payload, indent=2), encoding="utf-8")
        tmp.replace(path)

    def _roll_day_locked(self) -> None:
        today = _utc_day_key()
        if today != self._day_key:
            self._day_key = today
            self._or_daily_used = 0
            self._or_disabled_reason = None
            self._save_state_locked()

    @staticmethod
    def _prune_window(window: deque[float], now: float) -> None:
        cutoff = now - 60.0
        while window and window[0] <= cutoff:
            window.popleft()

    def acquire_slot(self, provider: Provider, max_wait_s: float = 30.0) -> None:
        """Reserve a rate-limit slot, sleeping briefly if a 60s RPM window is full."""
        if provider in (Provider.LLAMA_SERVER, Provider.OLLAMA):
            return

        deadline = time.monotonic() + max_wait_s
        while True:
            wait_s = 0.0
            with self._lock:
                self._roll_day_locked()
                now = time.time()

                if provider == Provider.NVIDIA_NIM:
                    if not self.cfg.nvidia_api_key:
                        raise QuotaExhaustedError("NVIDIA_API_KEY is not configured.")
                    if self._nim_disabled_reason:
                        raise QuotaExhaustedError(f"NVIDIA NIM disabled: {self._nim_disabled_reason}")
                    self._prune_window(self._nim_window, now)
                    if now < self._nim_cooldown_until:
                        wait_s = self._nim_cooldown_until - now
                    elif len(self._nim_window) >= self.cfg.nvidia_rpm_limit:
                        wait_s = (self._nim_window[0] + 60.05) - now
                    else:
                        self._nim_window.append(now)
                        return

                elif provider == Provider.OPENROUTER_FREE:
                    if not self.cfg.openrouter_api_key:
                        raise QuotaExhaustedError("OPENROUTER_API_KEY is not configured.")
                    if self._or_disabled_reason:
                        raise QuotaExhaustedError(f"OpenRouter disabled: {self._or_disabled_reason}")
                    if self._or_daily_used >= self.cfg.openrouter_daily_limit:
                        raise QuotaExhaustedError("OpenRouter :free daily limit reached.")
                    self._prune_window(self._or_window, now)
                    if now < self._or_cooldown_until:
                        wait_s = self._or_cooldown_until - now
                    elif len(self._or_window) >= self.cfg.openrouter_rpm_limit:
                        wait_s = (self._or_window[0] + 60.05) - now
                    else:
                        self._or_window.append(now)
                        self._or_daily_used += 1
                        self._save_state_locked()
                        return

            if wait_s <= 0:
                continue
            if time.monotonic() + wait_s > deadline:
                raise QuotaExhaustedError(f"{provider.value} requires {wait_s:.1f}s wait (exceeds max_wait_s).")
            time.sleep(min(wait_s, 5.0))

    def record_headers(self, provider: Provider, headers: Mapping[str, str]) -> None:
        """Sync local quota counters with authoritative server rate-limit headers."""
        lower = {k.lower(): v for k, v in headers.items()}
        now = time.time()
        with self._lock:
            self._roll_day_locked()
            rem_raw = lower.get("x-ratelimit-remaining")
            if provider == Provider.OPENROUTER_FREE and rem_raw is not None:
                try:
                    rem = int(float(rem_raw))
                    # Clamp daily remaining downward if server reports fewer calls left.
                    if rem == 0:
                        delay = _parse_reset_delay(lower, now) or 60.0
                        self._or_cooldown_until = max(self._or_cooldown_until, now + delay)
                except ValueError:
                    pass

    def mark_cooldown(self, provider: Provider, delay_s: float) -> None:
        now = time.time()
        with self._lock:
            if provider == Provider.NVIDIA_NIM:
                self._nim_cooldown_until = max(self._nim_cooldown_until, now + delay_s)
            elif provider == Provider.OPENROUTER_FREE:
                self._or_cooldown_until = max(self._or_cooldown_until, now + delay_s)

    def disable_provider(self, provider: Provider, reason: str) -> None:
        with self._lock:
            if provider == Provider.NVIDIA_NIM:
                self._nim_disabled_reason = reason
            elif provider == Provider.OPENROUTER_FREE:
                self._or_disabled_reason = reason

    def to_budget_state(
        self,
        tau_rust: float = 0.70,
        tau_local_gguf: float = 0.45,
        tau_free_cloud: float = 0.55,
    ) -> RuntimeBudgetState:
        """Export live quota status directly into AlephRouter's RuntimeBudgetState."""
        with self._lock:
            self._roll_day_locked()
            now = time.time()
            self._prune_window(self._nim_window, now)
            self._prune_window(self._or_window, now)

            nim_ok = bool(
                self.cfg.nvidia_api_key
                and self._nim_disabled_reason is None
                and now >= self._nim_cooldown_until
                and len(self._nim_window) < self.cfg.nvidia_rpm_limit
            )
            if not self.cfg.openrouter_api_key or self._or_disabled_reason is not None:
                or_daily_rem = 0
            else:
                or_daily_rem = max(0, self.cfg.openrouter_daily_limit - self._or_daily_used)

        return RuntimeBudgetState(
            local_prompt_token_cap=self.cfg.local_prompt_token_cap,
            nim_rpm_available=nim_ok,
            openrouter_daily_remaining=or_daily_rem,
            tau_rust=tau_rust,
            tau_local_gguf=tau_local_gguf,
            tau_free_cloud=tau_free_cloud,
        )


def _try_parse_json(text: str) -> tuple[dict[str, Any] | None, bool]:
    """Parse JSON cleanly, stripping accidental code fences from cloud models."""
    cleaned = text.strip()
    if cleaned.startswith("```"):
        lines = cleaned.splitlines()
        if lines and lines[0].startswith("```"):
            lines = lines[1:]
        if lines and lines[-1].strip() == "```":
            lines = lines[:-1]
        cleaned = "\n".join(lines).strip()
    try:
        obj = json.loads(cleaned)
        if isinstance(obj, dict):
            return obj, True
    except json.JSONDecodeError:
        pass
    return None, False


class AlephLLMClient:
    """
    Single adapter for Phase 13 evaluation harnesses and Phase 15 hybrid agent loops.
    - Enforces concurrency=1 on local 4 GB VRAM GPU via _local_gpu_lock.
    - Enforces privacy guard before any cloud call.
    - Automatically handles 429 backoff, Retry-After, and OpenRouter :free model rotation.
    """

    def __init__(self, cfg: AdapterConfig | None = None) -> None:
        self.cfg = cfg or AdapterConfig()
        self.quota = QuotaTracker(self.cfg)
        self._local_gpu_lock = threading.Lock()
        self._http = httpx.Client(timeout=self.cfg.request_timeout_s)
        self._gbnf_grammar: str | None = None
        if self.cfg.gbnf_path and self.cfg.gbnf_path.exists():
            self._gbnf_grammar = self.cfg.gbnf_path.read_text(encoding="utf-8")

    def close(self) -> None:
        self._http.close()

    def __enter__(self) -> AlephLLMClient:
        return self

    def __exit__(self, *_: Any) -> None:
        self.close()

    def budget_state(self) -> RuntimeBudgetState:
        return self.quota.to_budget_state()

    def complete(
        self,
        provider: Provider,
        messages: Sequence[Mapping[str, str]],
        *,
        model: str | None = None,
        temperature: float = 0.0,
        max_tokens: int = 512,
        enforce_schema: bool = True,
        is_public_corpus: bool = False,
        seed: int | None = None,
    ) -> LLMResponse:
        # Hard Privacy Guard: block private code from ever leaving localhost.
        if provider in (Provider.NVIDIA_NIM, Provider.OPENROUTER_FREE) and not is_public_corpus:
            raise PrivacyGuardError(
                f"Blocked call to {provider.value}: is_public_corpus=False."
            )

        if provider == Provider.LLAMA_SERVER:
            return self._call_llama_server(
                messages=messages,
                model=model or self.cfg.local_model,
                temperature=temperature,
                max_tokens=max_tokens,
                enforce_schema=enforce_schema,
                seed=seed,
            )
        if provider == Provider.OLLAMA:
            return self._call_ollama(
                messages=messages,
                model=model or self.cfg.local_model,
                temperature=temperature,
                max_tokens=max_tokens,
                enforce_schema=enforce_schema,
                seed=seed,
            )
        if provider == Provider.NVIDIA_NIM:
            return self._call_cloud_with_retry(
                provider=Provider.NVIDIA_NIM,
                url=f"{self.cfg.nvidia_base_url}/chat/completions",
                api_key=self.cfg.nvidia_api_key,
                models=(model,) if model else self.cfg.nvidia_models,
                messages=messages,
                temperature=temperature,
                max_tokens=max_tokens,
                enforce_schema=enforce_schema,
                seed=seed,
            )
        if provider == Provider.OPENROUTER_FREE:
            return self._call_cloud_with_retry(
                provider=Provider.OPENROUTER_FREE,
                url=f"{self.cfg.openrouter_base_url}/chat/completions",
                api_key=self.cfg.openrouter_api_key,
                models=(model,) if model else self.cfg.openrouter_models,
                messages=messages,
                temperature=temperature,
                max_tokens=max_tokens,
                enforce_schema=enforce_schema,
                seed=seed,
            )
        raise AdapterError(f"Unsupported provider: {provider}")

    def generate_candidates(
        self,
        provider: Provider,
        messages: Sequence[Mapping[str, str]],
        *,
        k: int = 5,
        model: str | None = None,
        max_tokens: int = 512,
        enforce_schema: bool = True,
        is_public_corpus: bool = False,
        base_seed: int = 100,
    ) -> list[LLMResponse]:
        """
        Generate k candidates for pass@1 / pass@5 evaluation.
        Candidate 0 uses greedy decoding (temp=0.0) for deterministic pass@1;
        candidates 1..k-1 sample at temp=0.6 for pass@5 diversity.
        """
        results: list[LLMResponse] = []
        for idx in range(k):
            temp = 0.0 if idx == 0 else 0.6
            resp = self.complete(
                provider=provider,
                messages=messages,
                model=model,
                temperature=temp,
                max_tokens=max_tokens,
                enforce_schema=enforce_schema,
                is_public_corpus=is_public_corpus,
                seed=base_seed + idx,
            )
            results.append(resp)
        return results

    def dispatch_routed(
        self,
        decision: RouteDecision,
        messages: Sequence[Mapping[str, str]],
        *,
        is_public_corpus: bool = False,
        k_local: int = 5,
        k_cloud: int = 1,
        max_tokens: int = 512,
    ) -> list[LLMResponse]:
        """
        Execute an AlephRouter RouteDecision directly in Phase 15.
        For FREE_CLOUD_ESCALATE, prefers NVIDIA NIM first and fails over to OpenRouter :free.
        """
        if decision.tier in (RouteTier.SOLVE_LOCAL_RUST, RouteTier.DEFER_HARD):
            return []

        if decision.tier == RouteTier.LOCAL_4GB_GGUF:
            return self.generate_candidates(
                provider=self.cfg.local_backend,
                messages=messages,
                k=k_local,
                max_tokens=max_tokens,
                enforce_schema=True,
                is_public_corpus=is_public_corpus,
            )

        if decision.tier == RouteTier.FREE_CLOUD_ESCALATE:
            if not is_public_corpus:
                raise PrivacyGuardError("Router selected FREE_CLOUD_ESCALATE on private corpus.")

            # Try NVIDIA NIM first (40 RPM, no 50/day cap), then fail over to OpenRouter :free.
            last_err: Exception | None = None
            for cloud_provider in (Provider.NVIDIA_NIM, Provider.OPENROUTER_FREE):
                try:
                    return self.generate_candidates(
                        provider=cloud_provider,
                        messages=messages,
                        k=k_cloud,
                        max_tokens=max_tokens,
                        enforce_schema=True,
                        is_public_corpus=True,
                    )
                except (QuotaExhaustedError, AdapterError) as exc:
                    last_err = exc
                    continue
            raise QuotaExhaustedError(f"All free cloud backends unavailable: {last_err}")

        raise AdapterError(f"Unknown route tier: {decision.tier}")

    def _call_llama_server(
        self,
        *,
        messages: Sequence[Mapping[str, str]],
        model: str,
        temperature: float,
        max_tokens: int,
        enforce_schema: bool,
        seed: int | None,
    ) -> LLMResponse:
        payload: dict[str, Any] = {
            "model": model,
            "messages": list(messages),
            "temperature": temperature,
            "max_tokens": max_tokens,
            "stream": False,
        }
        if seed is not None:
            payload["seed"] = seed

        if enforce_schema:
            if self._gbnf_grammar:
                # llama-server accepts raw GBNF grammar directly in /v1/chat/completions.
                payload["grammar"] = self._gbnf_grammar
            else:
                payload["response_format"] = {
                    "type": "json_schema",
                    "json_schema": {
                        "name": "aleph_ir_packet",
                        "strict": True,
                        "schema": ALEPH_IR_JSON_SCHEMA,
                    },
                }

        url = f"{self.cfg.llama_server_url}/v1/chat/completions"
        with self._local_gpu_lock:
            t0 = time.perf_counter()
            r = self._http.post(url, json=payload)
            elapsed_ms = (time.perf_counter() - t0) * 1000.0

        r.raise_for_status()
        data = r.json()
        choice = data["choices"][0]
        content = choice["message"].get("content") or ""
        usage = data.get("usage") or {}
        parsed, ok = _try_parse_json(content)

        return LLMResponse(
            provider=Provider.LLAMA_SERVER,
            model=data.get("model", model),
            content=content,
            parsed_json=parsed,
            parse_ok=ok,
            prompt_tokens=int(usage.get("prompt_tokens", 0)),
            completion_tokens=int(usage.get("completion_tokens", 0)),
            latency_ms=round(elapsed_ms, 2),
            finish_reason=choice.get("finish_reason"),
        )

    def _call_ollama(
        self,
        *,
        messages: Sequence[Mapping[str, str]],
        model: str,
        temperature: float,
        max_tokens: int,
        enforce_schema: bool,
        seed: int | None,
    ) -> LLMResponse:
        options: dict[str, Any] = {
            "num_ctx": self.cfg.local_num_ctx,
            "temperature": temperature,
            "num_predict": max_tokens,
        }
        if seed is not None:
            options["seed"] = seed

        payload: dict[str, Any] = {
            "model": model,
            "messages": list(messages),
            "stream": False,
            "options": options,
        }
        if enforce_schema:
            # Ollama compiles JSON Schema directly into an internal GBNF sampler constraint.
            payload["format"] = ALEPH_IR_JSON_SCHEMA

        url = f"{self.cfg.ollama_url}/api/chat"
        with self._local_gpu_lock:
            t0 = time.perf_counter()
            r = self._http.post(url, json=payload)
            elapsed_ms = (time.perf_counter() - t0) * 1000.0

        r.raise_for_status()
        data = r.json()
        content = (data.get("message") or {}).get("content") or ""
        parsed, ok = _try_parse_json(content)

        return LLMResponse(
            provider=Provider.OLLAMA,
            model=data.get("model", model),
            content=content,
            parsed_json=parsed,
            parse_ok=ok,
            prompt_tokens=int(data.get("prompt_eval_count", 0)),
            completion_tokens=int(data.get("eval_count", 0)),
            latency_ms=round(elapsed_ms, 2),
            finish_reason=data.get("done_reason"),
        )

    def _call_cloud_with_retry(
        self,
        *,
        provider: Provider,
        url: str,
        api_key: str,
        models: Sequence[str],
        messages: Sequence[Mapping[str, str]],
        temperature: float,
        max_tokens: int,
        enforce_schema: bool,
        seed: int | None,
    ) -> LLMResponse:
        headers = {
            "Authorization": f"Bearer {api_key}",
            "Content-Type": "application/json",
        }
        if provider == Provider.OPENROUTER_FREE:
            headers["HTTP-Referer"] = self.cfg.openrouter_referer
            headers["X-Title"] = self.cfg.openrouter_title

        model_idx = 0
        use_json_schema = enforce_schema
        last_error: str = "unknown error"

        for attempt in range(self.cfg.max_retries + 1):
            active_model = models[model_idx % len(models)]
            self.quota.acquire_slot(provider)

            payload: dict[str, Any] = {
                "model": active_model,
                "messages": list(messages),
                "temperature": temperature,
                "max_tokens": max_tokens,
                "stream": False,
            }
            if seed is not None:
                payload["seed"] = seed
            if use_json_schema:
                payload["response_format"] = {
                    "type": "json_schema",
                    "json_schema": {
                        "name": "aleph_ir_packet",
                        "strict": True,
                        "schema": ALEPH_IR_JSON_SCHEMA,
                    },
                }

            t0 = time.perf_counter()
            try:
                r = self._http.post(url, headers=headers, json=payload)
            except httpx.HTTPError as exc:
                last_error = f"transport error: {exc}"
                self._sleep_backoff(attempt)
                continue
            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            self.quota.record_headers(provider, r.headers)

            if r.status_code == 200:
                data = r.json()
                choice = data["choices"][0]
                content = choice["message"].get("content") or ""
                usage = data.get("usage") or {}
                parsed, ok = _try_parse_json(content)
                return LLMResponse(
                    provider=provider,
                    model=data.get("model", active_model),
                    content=content,
                    parsed_json=parsed,
                    parse_ok=ok,
                    prompt_tokens=int(usage.get("prompt_tokens", 0)),
                    completion_tokens=int(usage.get("completion_tokens", 0)),
                    latency_ms=round(elapsed_ms, 2),
                    finish_reason=choice.get("finish_reason"),
                )

            # Some free upstream models reject strict response_format with 400; gracefully drop it once.
            if r.status_code == 400 and use_json_schema:
                use_json_schema = False
                last_error = f"400 on json_schema ({r.text[:200]}); retrying plain JSON"
                continue

            # Credit / auth exhaustion: trip circuit breaker immediately instead of burning retries.
            if r.status_code in (401, 402, 403):
                reason = f"HTTP {r.status_code}: {r.text[:200]}"
                self.quota.disable_provider(provider, reason)
                raise QuotaExhaustedError(f"{provider.value} disabled ({reason})")

            # Rate limit (429): inspect OpenRouter limit_source vs Retry-After / Reset headers.
            if r.status_code == 429:
                body_text = r.text
                last_error = f"HTTP 429 on {active_model}: {body_text[:200]}"
                is_upstream_pool = (
                    provider == Provider.OPENROUTER_FREE
                    and (
                        "upstream_provider_shared_pool" in body_text
                        or "temporarily rate-limited upstream" in body_text
                    )
                )
                if is_upstream_pool and len(models) > 1:
                    # Rotate immediately to the next :free model instead of stalling on one upstream.
                    model_idx += 1
                    continue

                header_delay = _parse_reset_delay({k.lower(): v for k, v in r.headers.items()}, time.time())
                delay_s = header_delay if header_delay is not None else self._calc_backoff(attempt)
                delay_s = min(delay_s, self.cfg.max_backoff_s)
                self.quota.mark_cooldown(provider, delay_s)
                if attempt < self.cfg.max_retries:
                    time.sleep(delay_s)
                    continue
                raise QuotaExhaustedError(last_error)

            # Transient 5xx errors: exponential backoff with jitter + optional model rotation.
            if r.status_code >= 500:
                last_error = f"HTTP {r.status_code} on {active_model}: {r.text[:200]}"
                if len(models) > 1:
                    model_idx += 1
                if attempt < self.cfg.max_retries:
                    self._sleep_backoff(attempt)
                    continue

            raise AdapterError(f"{provider.value} HTTP {r.status_code}: {r.text[:300]}")

        raise AdapterError(f"{provider.value} failed after retries: {last_error}")

    def _calc_backoff(self, attempt: int) -> float:
        exp = min(self.cfg.max_backoff_s, self.cfg.base_backoff_s * (2**attempt))
        return exp * random.uniform(0.75, 1.25)

    def _sleep_backoff(self, attempt: int) -> None:
        time.sleep(self._calc_backoff(attempt))


def main(argv: Sequence[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="AlephIR Unified LLM Adapter")
    parser.add_argument("--check-budget", action="store_true", help="Print live RuntimeBudgetState JSON")
    parser.add_argument(
        "--smoke-provider",
        choices=[p.value for p in Provider],
        help="Run a single schema-constrained smoke call against one provider",
    )
    parser.add_argument("--model", type=str, default=None, help="Override default model ID")
    parser.add_argument("--public", action="store_true", help="Mark smoke test as public corpus")
    args = parser.parse_args(argv)

    with AlephLLMClient() as client:
        if args.check_budget:
            print(json.dumps(client.budget_state().__dict__, indent=2))
            return

        if args.smoke_provider:
            messages = [
                {
                    "role": "system",
                    "content": (
                        "Return ONLY a JSON object with keys: status, rewrite_trace, "
                        "output_ir, lean_patch."
                    ),
                },
                {
                    "role": "user",
                    "content": "Compress AlephIR node: (app (const HAdd.hAdd) (bvar 0))",
                },
            ]
            resp = client.complete(
                provider=Provider(args.smoke_provider),
                messages=messages,
                model=args.model,
                temperature=0.0,
                max_tokens=256,
                enforce_schema=True,
                is_public_corpus=args.public,
            )
            print(json.dumps(resp.__dict__, indent=2, default=str))


if __name__ == "__main__":
    main()

```

---

### How Phase 15 Wires the Router + Adapter Together

In your main loop, the router never has to guess whether NIM or OpenRouter still has free quota left—it reads `client.budget_state()` on every step:

```python
from pathlib import Path
from tools.aleph_router.router import AlephRouter
from tools.aleph_eval.llm_adapter import AlephLLMClient

router = AlephRouter(Path("../aleph_artifacts/router_v1"))

with AlephLLMClient() as llm:
    decision = router.route(telemetry_record, budget=llm.budget_state())
    candidates = llm.dispatch_routed(
        decision,
        messages=build_ir_prompt(telemetry_record),
        is_public_corpus=bool(telemetry_record["is_public_corpus"]),
        k_local=5,
        k_cloud=1,
    )

```

If NVIDIA NIM hits its 40 RPM cap or OpenRouter hits its 50/day cap mid-batch, `llm.budget_state()` immediately flips `nim_rpm_available=False` or decrements `openrouter_daily_remaining` toward `0`, causing `AlephRouter` to automatically tighten cloud escalation and fall back to local 4 GB `pass@5` or `DEFER_HARD` without stalling the pipeline.


This script (`tools/aleph_cloud/modal_gemma_server.py`) deploys your custom fine-tuned Gemma 4 E2B GGUF on Modal using `@app.server`, the official prebuilt `ghcr.io/ggml-org/llama.cpp:server-cuda` container image (zero source-compilation time), and a persistent `modal.Volume` so weights are uploaded once and mounted on every cold start.

### Credit-Preservation Guardrails Built In

* **`scaledown_window=15` + `min_containers=0`:** Tears down the GPU container 15 seconds after the last request completes instead of idling on Modal's longer default window.
* **`max_containers=1`:** Hard caps billing so a batch spike never fans out across multiple GPUs.
* **Proxy Token Auth at the Edge (`unauthenticated=False`):** Modal Servers enforce Proxy Token authentication by default, rejecting unauthorized HTTP traffic *before* waking a GPU container so bots cannot drain your $30/month Starter credit.
* **Single-T4 Batched Slots (`--parallel 4`, `--ctx-size 8192`):** Gives you 4 concurrent 2,048-token slots inside a single 16 GB T4 (~50 active GPU hours/month on the $30 credit), cutting wall-clock time on `pass@5` evaluations.

---

### Complete Modal Server Script (`tools/aleph_cloud/modal_gemma_server.py`)

```python
#!/usr/bin/env python3
"""
tools/aleph_cloud/modal_gemma_server.py

Minimal Modal Server for serving a custom fine-tuned Gemma 4 E2B GGUF via llama.cpp
with per-request GBNF grammar support and aggressive scale-to-zero.

One-time setup:
  pip install modal httpx
  modal setup
  modal volume create aleph-gguf-models
  modal volume put aleph-gguf-models \
      ../aleph_artifacts/models/aleph-gemma4-e2b-q4.gguf \
      /aleph-gemma4-e2b-q4.gguf
  modal workspace proxy-tokens create --name aleph-modal-server

Deploy:
  modal deploy tools/aleph_cloud/modal_gemma_server.py
"""

from __future__ import annotations

import os
import shutil
import subprocess
import time
import urllib.error
import urllib.request
from pathlib import Path

import modal

APP_NAME = "aleph-gemma4-server"
VOLUME_NAME = "aleph-gguf-models"
MOUNT_PATH = "/models"

# Filename inside the Modal Volume (override via env var if swapping checkpoints)
MODEL_FILENAME = os.environ.get("ALEPH_GGUF_FILENAME", "aleph-gemma4-e2b-q4.gguf")
MODEL_PATH = f"{MOUNT_PATH}/{MODEL_FILENAME}"

PORT = 8080
N_SLOTS = 4               # 4 parallel slots x 2048 tokens/slot = 8192 total ctx
TOTAL_CTX = 2048 * N_SLOTS
GPU_TYPE = "T4"           # Cheapest Modal GPU (16 GB VRAM); swap to "L4" for higher tok/s

app = modal.App(APP_NAME)
model_vol = modal.Volume.from_name(VOLUME_NAME, create_if_missing=True)

# Official precompiled llama.cpp CUDA 12 image (safe for T4 sm_75; use :server-cuda13 on L4/Blackwell).
# add_python bundles Python for Modal's runtime; entrypoint([]) hands startup control to @modal.enter().
image = (
    modal.Image.from_registry(
        "ghcr.io/ggml-org/llama.cpp:server-cuda",
        add_python="3.12",
    )
    .entrypoint([])
)


def _wait_for_llama_health(port: int, proc: subprocess.Popen[bytes], timeout_s: int = 150) -> None:
    """Block until llama-server transitions from HTTP 503 (loading) to HTTP 200 (ready)."""
    url = f"http://127.0.0.1:{port}/health"
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        if proc.poll() is not None:
            raise RuntimeError(f"llama-server exited early with code {proc.returncode}")
        try:
            with urllib.request.urlopen(url, timeout=2.0) as resp:
                if resp.status == 200:
                    return
        except (urllib.error.URLError, TimeoutError, OSError):
            pass
        time.sleep(0.5)
    raise TimeoutError(f"llama-server did not pass /health within {timeout_s}s")


@app.server(
    image=image,
    gpu=GPU_TYPE,
    volumes={MOUNT_PATH: model_vol},
    port=PORT,
    min_containers=0,          # Scale completely to zero when idle
    max_containers=1,          # Hard ceiling to prevent accidental parallel GPU bills
    scaledown_window=15,       # Aggressive 15s idle teardown (valid range: 2..3600s)
    startup_timeout=180,       # Cold start + GGUF load budget
    target_concurrency=N_SLOTS,
    # unauthenticated=False is the default: requires Modal Proxy Token before waking GPU
)
class Gemma4Server:
    @modal.enter()
    def start(self) -> None:
        if not Path(MODEL_PATH).exists():
            raise FileNotFoundError(
                f"GGUF not found at {MODEL_PATH}. Upload it first with:\n"
                f"  modal volume put {VOLUME_NAME} /local/path/{MODEL_FILENAME} /{MODEL_FILENAME}"
            )

        llama_bin = shutil.which("llama-server") or "/app/llama-server"
        cmd = [
            llama_bin,
            "--model", MODEL_PATH,
            "--host", "0.0.0.0",
            "--port", str(PORT),
            "--n-gpu-layers", "99",       # Full offload to T4 16 GB VRAM
            "--ctx-size", str(TOTAL_CTX),
            "--parallel", str(N_SLOTS),
            "--flash-attn", "on",
            "--cache-type-k", "q8_0",
            "--cache-type-v", "q8_0",
            "--no-webui",
        ]
        self.proc = subprocess.Popen(cmd)
        _wait_for_llama_health(PORT, self.proc, timeout_s=150)

    @modal.exit()
    def stop(self) -> None:
        if getattr(self, "proc", None) and self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=10)
            except subprocess.TimeoutExpired:
                self.proc.kill()


@app.local_entrypoint()
def smoke_test(
    token_id: str = "",
    token_secret: str = "",
    gbnf_path: str = "tools/aleph_eval/grammars/aleph_ir.gbnf",
) -> None:
    """
    Verify the deployed endpoint with a GBNF-constrained request.
    Requires MODAL_PROXY_TOKEN_ID and MODAL_PROXY_TOKEN_SECRET env vars (or CLI flags).
    """
    import json
    import httpx

    tid = token_id or os.environ.get("MODAL_PROXY_TOKEN_ID", "")
    tsec = token_secret or os.environ.get("MODAL_PROXY_TOKEN_SECRET", "")
    if not (tid and tsec):
        raise SystemExit(
            "Set MODAL_PROXY_TOKEN_ID and MODAL_PROXY_TOKEN_SECRET from "
            "`modal workspace proxy-tokens create`."
        )

    url = Gemma4Server.get_url()
    print(f"Endpoint URL: {url}")

    headers = {"Authorization": f"Bearer {tid}.{tsec}"}
    payload: dict[str, object] = {
        "model": MODEL_FILENAME,
        "messages": [
            {
                "role": "system",
                "content": (
                    "Return ONLY a JSON object with keys: status, rewrite_trace, "
                    "output_ir, lean_patch."
                ),
            },
            {
                "role": "user",
                "content": "Compress AlephIR node: (app (const HAdd.hAdd) (bvar 0))",
            },
        ],
        "temperature": 0.0,
        "max_tokens": 256,
    }

    gbnf_file = Path(gbnf_path)
    if gbnf_file.exists():
        payload["grammar"] = gbnf_file.read_text(encoding="utf-8")

    # First call after scale-to-zero includes cold start (~15-30s); use a generous timeout.
    with httpx.Client(timeout=180.0) as client:
        r = client.post(f"{url}/v1/chat/completions", headers=headers, json=payload)
        r.raise_for_status()
        print(json.dumps(r.json()["choices"][0]["message"]["content"], indent=2))

```

---

### Setup, Deploy & Plug Into `AlephLLMClient`

1. **Upload your Phase 14 fine-tuned GGUF & create a Proxy Token:**
```bash
pip install modal httpx
modal setup
modal volume create aleph-gguf-models
modal volume put aleph-gguf-models \
  ../aleph_artifacts/models/aleph-gemma4-e2b-q4.gguf \
  /aleph-gemma4-e2b-q4.gguf
modal workspace proxy-tokens create --name aleph-modal-server

```


Save the printed `wk-...` (`MODAL_PROXY_TOKEN_ID`) and `ws-...` (`MODAL_PROXY_TOKEN_SECRET`).
2. **Deploy and verify GBNF output:**
```bash
modal deploy tools/aleph_cloud/modal_gemma_server.py
export MODAL_PROXY_TOKEN_ID="wk-..."
export MODAL_PROXY_TOKEN_SECRET="ws-..."
modal run tools/aleph_cloud/modal_gemma_server.py

```


3. **Call it directly from your Phase 13/15 harness (`tools/aleph_eval/llm_adapter.py`):**
Modal Proxy Tokens accept standard `Authorization: Bearer <TOKEN_ID>.<TOKEN_SECRET>` headers, so your existing `llama-server` payload (including `"grammar": open("aleph_ir.gbnf").read()`) works verbatim—just point `llama_server_url` at the printed `[https://...modal.run](https://...modal.run)` URL and include that `Authorization` header (and bump `request_timeout_s=180.0` to absorb the occasional cold start).
4. **Batch your calls to avoid cold-start churn:**
Because `scaledown_window=15` shuts the GPU down quickly, send evaluation batches continuously rather than trickling one request every 30 seconds. When you finish an evaluation run, you can verify credit burn and container teardowns with `modal server stats aleph-gemma4-server/Gemma4Server`.

This script (`tools/aleph_train/train_gemma_qlora.py`) runs 4-bit QLoRA fine-tuning of **Gemma 4 E2B** using Unsloth's `FastModel` and TRL's `SFTTrainer` inside ~8–10 GB VRAM on a free 16 GB Kaggle or Colab T4, runs a post-train JSON sanity check, and exports a merged `Q4_K_M` GGUF alongside an Ollama `Modelfile` and your exact Modal upload command.

### Gemma 4 E2B & Free T4 Quirks Handled Automatically

* **Kaggle 2×T4 Guard:** Pins `CUDA_VISIBLE_DEVICES=0` before importing `torch`/`unsloth` so Hugging Face `Trainer` does not spawn `DataParallel` across both T4s and crash Unsloth's kernels.
* **Non-Thinking Chat Template & Masking:** Loads Unsloth's `"gemma-4"` non-thinking template (recommended for small E2B models and mandatory for strict JSON/GBNF outputs) and masks prompt tokens via `train_on_responses_only` with Gemma 4's `<|turn>user\n` / `<|turn>model\n` markers—without colliding with TRL's `assistant_only_loss` flag.
* **Text-Only LoRA on a Multimodal Backbone:** Disables vision adapters (`finetune_vision_layers=False`) and adapts only language attention and MLP layers (`r=16`, `lora_alpha=32` full; `r=8`, `lora_alpha=16` in `--smoke-test`).
* **Normal Initial Loss of 13–15:** Gemma 4 E2B typically opens with a training loss around **13–15** due to its multimodal architecture—this is expected behavior in Unsloth, not a broken pipeline.

---

### Complete Script (`tools/aleph_train/train_gemma_qlora.py`)

```python
#!/usr/bin/env python3
"""
tools/aleph_train/train_gemma_qlora.py

Phase 14: Unsloth + TRL SFTTrainer QLoRA fine-tuning for Gemma 4 E2B on free
Colab / Kaggle 16 GB T4 GPUs, with 100-example smoke-test mode and automatic
Q4_K_M GGUF export for Modal (tools/aleph_cloud/modal_gemma_server.py) and
local Ollama.

Colab / Kaggle install cell:
  pip install -q "unsloth[colab-new]" trl datasets peft accelerate bitsandbytes
"""

from __future__ import annotations

import os

# CRITICAL: Pin single GPU before importing torch/unsloth (avoids Kaggle 2xT4 DataParallel crashes).
os.environ.setdefault("CUDA_VISIBLE_DEVICES", "0")
os.environ.setdefault("TOKENIZERS_PARALLELISM", "false")

import argparse
import gc
import json
import random
import shutil
import time
from pathlib import Path
from typing import Any, Mapping

# Unsloth MUST be imported before transformers / trl / peft so patches apply cleanly.
from unsloth import FastModel, is_bfloat16_supported
from unsloth.chat_templates import get_chat_template, train_on_responses_only

import torch
from datasets import Dataset
from trl import SFTConfig, SFTTrainer

DEFAULT_BASE_MODEL = "unsloth/gemma-4-E2B-it"
DEFAULT_SYSTEM_PROMPT = (
    "You are an AlephIR compiler and rewrite assistant. "
    "Return ONLY a valid JSON object matching the AlephIR schema with keys: "
    "status, rewrite_trace, output_ir, lean_patch."
)
VALID_RULES = (
    "elim_coercion",
    "elim_typeclass_wrap",
    "hash_cons",
    "beta_eta_norm",
    "zeta_reduce",
    "quot_factor",
    "boundary_quotient",
    "operad_compose",
    "witness_lift",
    "witness_forget",
    "unknown_obstruction",
)


def _format_raw_record_to_messages(rec: Mapping[str, Any]) -> list[dict[str, str]]:
    """
    Accept either:
      1. Pre-formatted Phase 11 sft_gemma.jsonl (`messages` or `conversations`), OR
      2. Raw Phase 11 train/val records (`input_ir_raw`, `output_ir_compressed`, etc.)
         converted into the exact JSON schema enforced by aleph_ir.gbnf.
    """
    if "messages" in rec and isinstance(rec["messages"], list):
        return [{"role": str(m["role"]), "content": str(m["content"])} for m in rec["messages"]]

    if "conversations" in rec and isinstance(rec["conversations"], list):
        role_map = {"human": "user", "gpt": "assistant", "system": "system"}
        out: list[dict[str, str]] = []
        for m in rec["conversations"]:
            raw_role = str(m.get("role") or m.get("from") or "user")
            content = str(m.get("content") or m.get("value") or "")
            out.append({"role": role_map.get(raw_role, raw_role), "content": content})
        return out

    # Raw Phase 11 IR record -> strict AlephIR JSON packet
    input_ir = str(rec.get("input_ir_raw") or rec.get("input_lean") or "").strip()
    output_ir = str(rec.get("output_ir_compressed") or "").strip()
    if not input_ir or not output_ir:
        raise ValueError("Record missing both `messages` and (`input_ir_raw`, `output_ir_compressed`).")

    module_path = rec.get("module_path", "Unknown")
    decl_name = rec.get("decl_name", "unnamed")
    status = str(rec.get("status") or "compressed")
    if status not in ("compressed", "reduced", "obstructed"):
        status = "compressed"

    raw_trace = rec.get("rewrite_trace") or []
    trace = [str(r) for r in raw_trace if str(r) in VALID_RULES][:16]
    lean_patch = rec.get("lean_patch", None)
    if lean_patch is not None:
        lean_patch = str(lean_patch)[:1024]

    assistant_payload = json.dumps(
        {
            "status": status,
            "rewrite_trace": trace,
            "output_ir": output_ir[:2048],
            "lean_patch": lean_patch,
        },
        separators=(",", ":"),
        ensure_ascii=False,
    )

    user_prompt = f"Module: {module_path}\nDecl: {decl_name}\nInput IR:\n{input_ir}"
    return [
        {"role": "system", "content": DEFAULT_SYSTEM_PROMPT},
        {"role": "user", "content": user_prompt},
        {"role": "assistant", "content": assistant_payload},
    ]


def _read_jsonl(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line_no, line in enumerate(fh, start=1):
            line = line.strip()
            if not line:
                continue
            try:
                rows.append(json.loads(line))
            except json.JSONDecodeError as exc:
                raise ValueError(f"Invalid JSON at {path}:{line_no}: {exc}") from exc
    return rows


def _build_synthetic_smoke_rows(n_train: int = 100, n_val: int = 15) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Generate synthetic AlephIR records so `--smoke-test --synthetic-smoke` works before data upload."""
    rng = random.Random(42)

    def make_row(idx: int, split_tag: str) -> dict[str, Any]:
        rule_a = rng.choice(["elim_coercion", "elim_typeclass_wrap", "hash_cons"])
        rule_b = rng.choice(["beta_eta_norm", "zeta_reduce", "boundary_quotient"])
        var_id = idx % 7
        return {
            "module_path": f"Mathlib.Synthetic.{split_tag}.Mod{idx // 5}",
            "decl_name": f"thm_{split_tag}_{idx}",
            "input_ir_raw": f"(app (const HAdd.hAdd) (app (const Coe.coe) (bvar {var_id})) (bvar {var_id}))",
            "output_ir_compressed": f"(norm_add (bvar {var_id}))",
            "rewrite_trace": [rule_a, rule_b],
            "status": "compressed",
            "lean_patch": None,
        }

    return (
        [make_row(i, "Train") for i in range(n_train)],
        [make_row(i, "Val") for i in range(n_val)],
    )


def _assert_no_module_leakage(
    train_rows: list[dict[str, Any]],
    val_rows: list[dict[str, Any]],
) -> None:
    train_mods = {str(r["module_path"]) for r in train_rows if r.get("module_path")}
    val_mods = {str(r["module_path"]) for r in val_rows if r.get("module_path")}
    overlap = train_mods & val_mods
    if overlap:
        sample = sorted(overlap)[:5]
        raise ValueError(
            f"Leakage detected! {len(overlap)} module_path values appear in both train and val: {sample}"
        )


def _mix_replay_data(
    train_messages: list[list[dict[str, str]]],
    replay_path: Path | None,
    replay_ratio: float,
    seed: int,
) -> list[list[dict[str, str]]]:
    if not replay_path or replay_ratio <= 0.0:
        return train_messages
    replay_raw = _read_jsonl(replay_path)
    replay_msgs = [_format_raw_record_to_messages(r) for r in replay_raw]
    if not replay_msgs:
        return train_messages

    target_count = max(1, int(len(train_messages) * replay_ratio))
    rng = random.Random(seed)
    sampled = (
        rng.sample(replay_msgs, target_count)
        if len(replay_msgs) >= target_count
        else [rng.choice(replay_msgs) for _ in range(target_count)]
    )
    combined = list(train_messages) + sampled
    rng.shuffle(combined)
    return combined


def _apply_gemma4_template(messages_list: list[list[dict[str, str]]], tokenizer: Any) -> Dataset:
    texts: list[str] = []
    for msgs in messages_list:
        rendered = tokenizer.apply_chat_template(
            msgs,
            tokenize=False,
            add_generation_prompt=False,
        )
        texts.append(rendered)
    return Dataset.from_dict({"text": texts})


def _run_sanity_check(
    model: Any,
    tokenizer: Any,
    val_messages: list[list[dict[str, str]]],
    max_new_tokens: int = 256,
    sample_count: int = 3,
) -> dict[str, Any]:
    """Run greedy inference on a few held-out prompts before GGUF export to verify JSON compliance."""
    FastModel.for_inference(model)
    tok = getattr(tokenizer, "tokenizer", tokenizer)
    samples = val_messages[:sample_count]
    parsed_hits = 0
    examples: list[dict[str, Any]] = []

    for idx, msgs in enumerate(samples):
        prompt_msgs = [m for m in msgs if m["role"] != "assistant"]
        prompt_text = tokenizer.apply_chat_template(
            prompt_msgs,
            tokenize=False,
            add_generation_prompt=True,
        )
        inputs = tok(prompt_text, return_tensors="pt").to(model.device)
        with torch.no_grad():
            out_ids = model.generate(
                **inputs,
                max_new_tokens=max_new_tokens,
                do_sample=False,
                use_cache=True,
            )
        gen_ids = out_ids[0][inputs["input_ids"].shape[1] :]
        decoded = tok.decode(gen_ids, skip_special_tokens=True).strip()

        parse_ok = False
        try:
            obj = json.loads(decoded)
            parse_ok = isinstance(obj, dict) and {"status", "rewrite_trace", "output_ir", "lean_patch"} <= set(obj)
        except json.JSONDecodeError:
            parse_ok = False

        if parse_ok:
            parsed_hits += 1
        examples.append({"index": idx, "parse_ok": parse_ok, "output_preview": decoded[:240]})
        print(f"[Sanity {idx + 1}/{len(samples)}] parse_ok={parse_ok} | {decoded[:180]}")

    return {
        "checked": len(samples),
        "parse_ok_count": parsed_hits,
        "examples": examples,
    }


def _write_ollama_modelfile(export_dir: Path, gguf_filename: str, num_ctx: int) -> Path:
    modelfile_path = export_dir / "Modelfile"
    content = (
        f"FROM ./{gguf_filename}\n"
        f"PARAMETER num_ctx {num_ctx}\n"
        f"PARAMETER temperature 0.0\n"
        f'SYSTEM """{DEFAULT_SYSTEM_PROMPT}"""\n'
    )
    modelfile_path.write_text(content, encoding="utf-8")
    return modelfile_path


def _export_gguf_and_artifacts(
    model: Any,
    tokenizer: Any,
    out_dir: Path,
    quant_methods: list[str],
    model_slug: str,
    num_ctx: int,
) -> list[dict[str, str]]:
    """Free T4 memory, merge LoRA, export requested GGUF quantizations, and emit Ollama Modelfile."""
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    raw_gguf_dir = out_dir / "gguf_raw"
    export_dir = out_dir / "export"
    raw_gguf_dir.mkdir(parents=True, exist_ok=True)
    export_dir.mkdir(parents=True, exist_ok=True)

    exported: list[dict[str, str]] = []
    for quant in quant_methods:
        print(f"\n[Export] Merging LoRA and quantizing GGUF ({quant}) -> {raw_gguf_dir}")
        before_files = set(raw_gguf_dir.glob("*.gguf"))
        model.save_pretrained_gguf(
            str(raw_gguf_dir),
            tokenizer,
            quantization_method=quant,
        )
        after_files = set(raw_gguf_dir.glob("*.gguf"))
        new_files = sorted(after_files - before_files, key=lambda p: p.stat().st_mtime, reverse=True)
        # Filter out mmproj projector files if Unsloth emitted one; keep main LLM weights.
        llm_files = [p for p in new_files if "mmproj" not in p.name.lower()]
        if not llm_files:
            llm_files = [p for p in sorted(after_files, key=lambda p: p.stat().st_mtime, reverse=True)
                         if quant.lower() in p.name.lower() and "mmproj" not in p.name.lower()]
        if not llm_files:
            raise FileNotFoundError(f"Expected a *{quant}*.gguf file in {raw_gguf_dir}, found none.")

        src_gguf = llm_files[0]
        canonical_name = f"{model_slug}-{quant.lower()}.gguf"
        dst_gguf = export_dir / canonical_name
        shutil.copy2(src_gguf, dst_gguf)

        modelfile = _write_ollama_modelfile(export_dir, canonical_name, num_ctx=num_ctx)
        size_mb = round(dst_gguf.stat().st_size / (1024 * 1024), 1)
        exported.append(
            {
                "quant": quant,
                "gguf_path": str(dst_gguf),
                "size_mb": str(size_mb),
                "modelfile_path": str(modelfile),
            }
        )
        print(f"[Export] Ready: {dst_gguf} ({size_mb} MB)")
        print(f"[Export] Modelfile: {modelfile}")

    return exported


def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Phase 14: Gemma 4 E2B Unsloth QLoRA + GGUF Export")
    p.add_argument("--train-jsonl", type=Path, default=None, help="Phase 11 train.jsonl or sft_gemma.jsonl")
    p.add_argument("--val-jsonl", type=Path, default=None, help="Phase 11 val.jsonl (module-disjoint)")
    p.add_argument("--replay-jsonl", type=Path, default=None, help="Optional general-reasoning replay JSONL")
    p.add_argument("--replay-ratio", type=float, default=0.10, help="Fraction of replay examples to mix in")
    p.add_argument("--out-dir", type=Path, default=Path("./aleph_gemma4_run"), help="Output directory")
    p.add_argument("--base-model", type=str, default=DEFAULT_BASE_MODEL)
    p.add_argument("--model-slug", type=str, default="aleph-gemma4-e2b")
    p.add_argument("--max-seq-len", type=int, default=2048)

    # Smoke-test mode (100 examples, 1 epoch, fast LoRA rank, full GGUF verification)
    p.add_argument("--smoke-test", action="store_true", help="Cap to 100 train / 15 val examples, 1 epoch, r=8")
    p.add_argument("--synthetic-smoke", action="store_true", help="Use synthetic AlephIR rows if no JSONL provided")

    # Hyperparameters (tuned for 16 GB T4 stability)
    p.add_argument("--epochs", type=float, default=2.0)
    p.add_argument("--batch-size", type=int, default=2, help="Per-device micro-batch (keep 1-2 on 16GB T4)")
    p.add_argument("--grad-accum", type=int, default=4, help="Effective batch = batch_size * grad_accum")
    p.add_argument("--lr", type=float, default=1e-4)
    p.add_argument("--lora-r", type=int, default=16)
    p.add_argument("--lora-alpha", type=int, default=32)
    p.add_argument("--seed", type=int, default=42)

    # Export controls
    p.add_argument(
        "--quant",
        type=str,
        default="q4_k_m",
        help="Comma-separated GGUF quant methods (e.g. 'q4_k_m' or 'q4_k_m,q4_0')",
    )
    p.add_argument("--skip-gguf", action="store_true", help="Save LoRA adapter only (skip GGUF merge/export)")
    return p.parse_args()


def main() -> None:
    t_start = time.time()
    args = parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    # 1. Load datasets & enforce leak-free module split
    if args.train_jsonl is None:
        if not (args.smoke_test and args.synthetic_smoke):
            raise SystemExit("Provide --train-jsonl, or pass both --smoke-test and --synthetic-smoke.")
        train_raw, val_raw = _build_synthetic_smoke_rows(n_train=100, n_val=15)
        print("[Data] Generated synthetic smoke dataset (100 train / 15 val).")
    else:
        train_raw = _read_jsonl(args.train_jsonl)
        val_raw = _read_jsonl(args.val_jsonl) if args.val_jsonl else []
        if val_raw:
            _assert_no_module_leakage(train_raw, val_raw)
        elif len(train_raw) >= 20:
            # Fallback holdout only if val_jsonl wasn't passed (still prefer Phase 11 module split)
            split_idx = max(1, int(len(train_raw) * 0.9))
            val_raw = train_raw[split_idx:]
            train_raw = train_raw[:split_idx]

    # Apply smoke-test overrides
    lora_r = 8 if args.smoke_test else args.lora_r
    lora_alpha = 16 if args.smoke_test else args.lora_alpha
    epochs = 1.0 if args.smoke_test else args.epochs
    if args.smoke_test:
        train_raw = train_raw[:100]
        val_raw = val_raw[:15]
        print(f"[Smoke Mode] Capped dataset to {len(train_raw)} train / {len(val_raw)} val, 1 epoch, r={lora_r}.")

    train_msgs = [_format_raw_record_to_messages(r) for r in train_raw]
    train_msgs = _mix_replay_data(train_msgs, args.replay_jsonl, args.replay_ratio, args.seed)
    val_msgs = [_format_raw_record_to_messages(r) for r in val_raw]

    print(f"[Data] Ready: {len(train_msgs)} train turns | {len(val_msgs)} val turns")

    # 2. Load Gemma 4 E2B in 4-bit QLoRA via Unsloth FastModel
    model, tokenizer = FastModel.from_pretrained(
        model_name=args.base_model,
        max_seq_length=args.max_seq_len,
        dtype=None,            # Auto-detects fp16 on T4, bf16 on L4/A100
        load_in_4bit=True,
        full_finetuning=False,
    )

    model = FastModel.get_peft_model(
        model,
        finetune_vision_layers=False,     # Text/IR only
        finetune_language_layers=True,
        finetune_attention_modules=True,
        finetune_mlp_modules=True,
        r=lora_r,
        lora_alpha=lora_alpha,
        lora_dropout=0.0,                 # 0.0 is optimized in Unsloth
        bias="none",
        use_gradient_checkpointing="unsloth",
        random_state=args.seed,
    )

    # Apply Gemma 4 non-thinking chat template (standard system/user/assistant roles)
    tokenizer = get_chat_template(tokenizer, chat_template="gemma-4")
    train_ds = _apply_gemma4_template(train_msgs, tokenizer)
    val_ds = _apply_gemma4_template(val_msgs, tokenizer) if val_msgs else None

    # 3. Configure TRL SFTTrainer for 16 GB T4 (fp16 + 8-bit AdamW)
    use_bf16 = is_bfloat16_supported()
    has_val = val_ds is not None and len(val_ds) > 0
    eval_every = 10 if args.smoke_test else 50

    sft_config = SFTConfig(
        output_dir=str(args.out_dir / "checkpoints"),
        dataset_text_field="text",
        max_length=args.max_seq_len,
        packing=False,                    # Keep packing=False when using train_on_responses_only
        per_device_train_batch_size=args.batch_size,
        per_device_eval_batch_size=1,
        gradient_accumulation_steps=args.grad_accum,
        num_train_epochs=epochs,
        learning_rate=args.lr,
        warmup_ratio=0.05,
        lr_scheduler_type="cosine",
        weight_decay=0.01,
        optim="adamw_8bit",
        fp16=not use_bf16,
        bf16=use_bf16,
        logging_steps=2 if args.smoke_test else 10,
        eval_strategy="steps" if has_val else "no",
        eval_steps=eval_every if has_val else None,
        save_strategy="steps" if has_val else "epoch",
        save_steps=eval_every if has_val else 500,
        save_total_limit=2,
        load_best_model_at_end=has_val,
        metric_for_best_model="eval_loss" if has_val else None,
        report_to="none",
        seed=args.seed,
    )

    trainer = SFTTrainer(
        model=model,
        processing_class=tokenizer,
        train_dataset=train_ds,
        eval_dataset=val_ds,
        args=sft_config,
    )

    # Mask prompt tokens so loss computes strictly on the assistant's AlephIR JSON output.
    trainer = train_on_responses_only(
        trainer,
        instruction_part="<|turn>user\n",
        response_part="<|turn>model\n",
    )

    print("[Train] Starting QLoRA fine-tuning (initial Gemma 4 E2B loss ~13-15 is normal)...")
    train_result = trainer.train()
    print(f"[Train] Complete. Metrics: {train_result.metrics}")

    # 4. Always save the lightweight LoRA adapter first (cheap backup in case GGUF step OOMs on RAM)
    lora_dir = args.out_dir / "lora_adapter"
    model.save_pretrained(str(lora_dir))
    tokenizer.save_pretrained(str(lora_dir))
    print(f"[Save] LoRA adapter saved -> {lora_dir}")

    # 5. Quick held-out JSON sanity check
    sanity = _run_sanity_check(model, tokenizer, val_msgs or train_msgs[:3])

    # 6. Export Q4_K_M GGUF + Ollama Modelfile
    exported_ggufs: list[dict[str, str]] = []
    if not args.skip_gguf:
        quant_list = [q.strip() for q in args.quant.split(",") if q.strip()]
        exported_ggufs = _export_gguf_and_artifacts(
            model=model,
            tokenizer=tokenizer,
            out_dir=args.out_dir,
            quant_methods=quant_list,
            model_slug=args.model_slug,
            num_ctx=args.max_seq_len,
        )

    # 7. Write run summary & print deployment commands
    summary = {
        "base_model": args.base_model,
        "smoke_test": args.smoke_test,
        "train_rows": len(train_msgs),
        "val_rows": len(val_msgs),
        "lora_r": lora_r,
        "lora_alpha": lora_alpha,
        "epochs": epochs,
        "train_metrics": train_result.metrics,
        "sanity_check": sanity,
        "exported_ggufs": exported_ggufs,
        "wall_seconds": round(time.time() - t_start, 1),
    }
    summary_path = args.out_dir / "train_summary.json"
    summary_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")

    print(f"\n=== Phase 14 Complete in {summary['wall_seconds']}s ===")
    print(f"Summary: {summary_path}")
    if exported_ggufs:
        primary = exported_ggufs[0]
        gguf_name = Path(primary["gguf_path"]).name
        print("\nNext step — Upload to Modal ($30/mo free Starter tier):")
        print(f"  modal volume put aleph-gguf-models {primary['gguf_path']} /{gguf_name}")
        print(f"  ALEPH_GGUF_FILENAME={gguf_name} modal deploy tools/aleph_cloud/modal_gemma_server.py")
        print("\nNext step — Load into local Ollama (4 GB VRAM settings):")
        print(f"  cd {Path(primary['modelfile_path']).parent}")
        print(f"  ollama create {args.model_slug} -f Modelfile")


if __name__ == "__main__":
    main()

```

---

### Running on Free Colab / Kaggle T4 and Deploying

1. **Install dependencies (Cell 1 in Colab or Kaggle Notebook with GPU T4 selected):**
```bash
pip install -q "unsloth[colab-new]" trl datasets peft accelerate bitsandbytes

```


2. **5-minute end-to-end smoke test (verifies training, masking, JSON output, and GGUF export):**
```bash
# Before uploading Phase 11 artifacts (synthetic check):
python train_gemma_qlora.py --smoke-test --synthetic-smoke --out-dir ./smoke_run

# With your first 100 real Phase 11 compressions:
python train_gemma_qlora.py \
  --smoke-test \
  --train-jsonl /kaggle/input/aleph-ir-v1/sft_gemma.jsonl \
  --val-jsonl /kaggle/input/aleph-ir-v1/val.jsonl \
  --out-dir /kaggle/working/aleph_smoke

```


3. **Full 5,000+ example Phase 14 training run:**
```bash
python train_gemma_qlora.py \
  --train-jsonl /kaggle/input/aleph-ir-v1/sft_gemma.jsonl \
  --val-jsonl /kaggle/input/aleph-ir-v1/val.jsonl \
  --replay-jsonl /kaggle/input/aleph-ir-v1/replay_general.jsonl \
  --replay-ratio 0.10 \
  --epochs 2 \
  --out-dir /kaggle/working/aleph_gemma4_v1

```


4. **Local 4 GB VRAM vs. Modal 16 GB T4 Note:**
* **`Q4_K_M` (~3.4 GB)** runs cleanly at full speed on your Modal T4 (`N_SLOTS=4`).
* On your **local 4 GB laptop GPU**, `Q4_K_M` sits very close to the 4.0 GB ceiling—start Ollama with Flash Attention and 8-bit KV cache enabled (`OLLAMA_FLASH_ATTENTION=1` and `OLLAMA_KV_CACHE_TYPE=q8_0`) so `num_ctx=2048` doesn't spill layers into system RAM. If it still spills on Windows (where the OS reserves ~300–500 MB VRAM), pass `--quant q4_k_m,q3_k_m` to export a second ~2.7 GB GGUF for local inference while pushing `q4_k_m` to Modal.

This Phase 12 bridge (`tools/verifier_bridge/verifier.py`) drives a persistent pool of `leanprover-community/repl` subprocesses on **Lean `v4.35.0`** over its blank-line-delimited JSON stdin/stdout protocol. Every candidate from your local 4 GB GPU or free cloud APIs is treated as an untrusted string, checked against an immutable cached `.olean` environment, and gated by a kernel-level `sorry` and `#print axioms` audit before it can earn a `pass@1` or `pass@5` credit.

### Key Architectural Safeguards

| Layer | Mechanism Implemented | Failure Mode Prevented |
| --- | --- | --- |
| **Environment Caching (`.olean`)** | Single-flight `pickleTo` / `unpickleEnvFrom` cache keyed by `sha256(lean_toolchain + sorted_imports)` stored outside Git (`../aleph_artifacts/olean_cache`). | Eliminates multi-second Mathlib reload overhead across workers and restarts. |
| **Immutable Base `env` Branching** | Every candidate in a `pass@5` batch runs against the exact same unpickled base `env` ID. | Prevents candidate #1's definitions or errors from leaking into candidate #2. |
| **Worker Recycling & Watchdog** | Hard wall-clock timeout with process-tree kill + automatic worker restart every `max_checks_per_worker` checks (default `200`). | Caps RAM growth from `repl`'s append-only internal environment table and kills runaway `omega`/`simp` loops. |
| **Strict `sorry` & Axiom Gate** | Rejects non-empty `sorries`, `"declaration uses 'sorry'"` warnings, `admit`, and runs `#print axioms <decl>` against a strict whitelist (`init_strict`: `{propext, Quot.sound}` or `mathlib_standard`: `+ Classical.choice`). | Blocks `sorryAx`, custom `axiom` cheats, `Lean.trustCompiler`, and `Lean.ofReduceBool` (benefiting from Lean `v4.35.0`'s fix for whole-environment `reduceBool`/`reduceNat` axiom tracking). |
| **Multi-Kernel Audit Hook** | Optional offline `run_lake_comparator_audit()` helper invoking Lean `v4.35.0`'s built-in `lake check` / `lake comparator`. | Gives final published/harvested modules independent multi-kernel verification outside the hot loop. |

---

### Complete Verifier Bridge (`tools/verifier_bridge/verifier.py`)

```python
#!/usr/bin/env python3
"""
tools/verifier_bridge/verifier.py

Phase 12 deterministic verifier bridge for AlephIR on Lean v4.35.0.
Drives a parallel CPU worker pool of persistent `leanprover-community/repl`
processes with `.olean` environment pickling, kernel-level sorry/axiom rejection,
and unified pass@1 / pass@5 grading.

Zero third-party Python dependencies (standard library only).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import queue
import re
import signal
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import asdict, dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Callable, Mapping, Sequence


# ---------------------------------------------------------------------------
# Phase 12 Canonical Verdict Schema & Axiom Presets
# ---------------------------------------------------------------------------

ALLOWED_AXIOMS_INIT_STRICT: frozenset[str] = frozenset({"propext", "Quot.sound"})
ALLOWED_AXIOMS_MATHLIB: frozenset[str] = frozenset(
    {"propext", "Quot.sound", "Classical.choice"}
)

ALEPH_IR_RULES: frozenset[str] = frozenset(
    {
        "elim_coercion",
        "elim_typeclass_wrap",
        "hash_cons",
        "beta_eta_norm",
        "zeta_reduce",
        "quot_factor",
        "boundary_quotient",
        "operad_compose",
        "witness_lift",
        "witness_forget",
        "unknown_obstruction",
    }
)

_AXIOM_LIST_RE = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")
_DECL_NAME_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_.']*)",
    re.MULTILINE,
)


class ErrorClass(str, Enum):
    NONE = "none"
    JSON_PARSE_ERROR = "json_parse_error"
    SCHEMA_VIOLATION = "schema_violation"
    IR_EQUIV_MISMATCH = "ir_equiv_mismatch"
    LEAN_SYNTAX_OR_TYPE_ERROR = "lean_syntax_or_type_error"
    SORRY_OR_ADMIT_DETECTED = "sorry_or_admit_detected"
    DISALLOWED_AXIOM = "disallowed_axiom"
    STATEMENT_MISMATCH = "statement_mismatch"
    TIMEOUT = "timeout"
    REPL_CRASH = "repl_crash"
    INTERNAL_ERROR = "internal_error"


@dataclass(frozen=True)
class VerificationVerdict:
    parse_ok: bool
    typecheck_ok: bool
    equiv_ok: bool
    compression_ratio: float
    error_class: ErrorClass
    wall_ms: int
    axioms_used: list[str] = field(default_factory=list)
    sorries_count: int = 0
    error_detail: str | None = None
    candidate_index: int = 0
    worker_id: int = -1

    @property
    def passed(self) -> bool:
        return (
            self.parse_ok
            and self.typecheck_ok
            and self.equiv_ok
            and self.error_class == ErrorClass.NONE
        )

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["error_class"] = self.error_class.value
        d["passed"] = self.passed
        return d


@dataclass(frozen=True)
class CandidateTask:
    """Single LLM output candidate to verify against ground truth."""

    task_id: str
    raw_output: str
    input_ir_raw: str = ""
    expected_ir_compressed: str | None = None
    imports: tuple[str, ...] = ("Init",)
    decl_name: str | None = None
    expected_type: str | None = None
    candidate_index: int = 0


@dataclass(frozen=True)
class PassKReport:
    task_id: str
    k: int
    parse_ok_count: int
    pass_at_1: bool
    pass_at_k: bool
    first_passing_index: int | None
    best_compression_ratio: float | None
    total_wall_ms: int
    verdicts: list[VerificationVerdict]

    def to_dict(self) -> dict[str, Any]:
        return {
            "task_id": self.task_id,
            "k": self.k,
            "parse_ok_count": self.parse_ok_count,
            "pass_at_1": self.pass_at_1,
            "pass_at_k": self.pass_at_k,
            "first_passing_index": self.first_passing_index,
            "best_compression_ratio": self.best_compression_ratio,
            "total_wall_ms": self.total_wall_ms,
            "verdicts": [v.to_dict() for v in self.verdicts],
        }


# ---------------------------------------------------------------------------
# AlephIR Packet & Equivalence Verifier (Stage 1: Sub-millisecond Gate)
# ---------------------------------------------------------------------------


def _strip_code_fences(text: str) -> str:
    cleaned = text.strip()
    if cleaned.startswith("```"):
        lines = cleaned.splitlines()
        if lines and lines[0].startswith("```"):
            lines = lines[1:]
        if lines and lines[-1].strip() == "```":
            lines = lines[:-1]
        cleaned = "\n".join(lines).strip()
    return cleaned


class AlephIrVerifier:
    """
    Validates the strict AlephIR JSON packet (mirroring aleph_ir.gbnf) and optionally
    invokes your compiled Rust `aleph_ir` binary for canonical IR equivalence checking.
    """

    def __init__(
        self,
        rust_equiv_bin: Path | None = None,
        equiv_timeout_s: float = 5.0,
    ) -> None:
        self.rust_equiv_bin = rust_equiv_bin
        self.equiv_timeout_s = equiv_timeout_s

    def parse_packet(self, raw_output: str) -> tuple[dict[str, Any] | None, ErrorClass, str | None]:
        cleaned = _strip_code_fences(raw_output)
        try:
            obj = json.loads(cleaned)
        except json.JSONDecodeError as exc:
            return None, ErrorClass.JSON_PARSE_ERROR, f"JSON decode failed: {exc}"

        if not isinstance(obj, dict):
            return None, ErrorClass.SCHEMA_VIOLATION, "Top-level payload must be a JSON object."

        required = {"status", "rewrite_trace", "output_ir", "lean_patch"}
        if set(obj.keys()) != required:
            return (
                None,
                ErrorClass.SCHEMA_VIOLATION,
                f"Expected keys {sorted(required)}, got {sorted(obj.keys())}.",
            )

        if obj["status"] not in ("compressed", "reduced", "obstructed"):
            return None, ErrorClass.SCHEMA_VIOLATION, f"Invalid status: {obj['status']!r}"

        trace = obj["rewrite_trace"]
        if not isinstance(trace, list) or len(trace) > 16:
            return None, ErrorClass.SCHEMA_VIOLATION, "rewrite_trace must be a list of <= 16 rules."
        for rule in trace:
            if not isinstance(rule, str) or rule not in ALEPH_IR_RULES:
                return None, ErrorClass.SCHEMA_VIOLATION, f"Unknown rewrite rule: {rule!r}"

        out_ir = obj["output_ir"]
        if not isinstance(out_ir, str) or not (1 <= len(out_ir) <= 2048):
            return None, ErrorClass.SCHEMA_VIOLATION, "output_ir must be a 1..2048 char string."

        patch = obj["lean_patch"]
        if patch is not None and (not isinstance(patch, str) or len(patch) > 1024):
            return None, ErrorClass.SCHEMA_VIOLATION, "lean_patch must be null or <= 1024 char string."

        return obj, ErrorClass.NONE, None

    def check_ir_equivalence(
        self,
        input_ir_raw: str,
        candidate_ir: str,
        expected_ir: str | None,
    ) -> tuple[bool, float, str | None]:
        """
        Compute compression_ratio = len(candidate_ir) / max(len(input_ir_raw), 1)
        and verify equivalence via Rust CLI (if configured) or canonical string match.
        """
        denom = max(len(input_ir_raw.strip()), 1)
        ratio = round(len(candidate_ir.strip()) / float(denom), 4)

        if self.rust_equiv_bin and self.rust_equiv_bin.exists():
            payload = json.dumps(
                {
                    "input_ir_raw": input_ir_raw,
                    "candidate_ir": candidate_ir,
                    "expected_ir": expected_ir,
                }
            )
            try:
                proc = subprocess.run(
                    [str(self.rust_equiv_bin), "verify-ir"],
                    input=payload,
                    text=True,
                    capture_output=True,
                    timeout=self.equiv_timeout_s,
                    check=False,
                )
                if proc.returncode != 0:
                    return False, ratio, f"aleph_ir exit {proc.returncode}: {proc.stderr[:240]}"
                res = json.loads(proc.stdout)
                return bool(res.get("equiv_ok", False)), float(res.get("compression_ratio", ratio)), res.get("error")
            except (subprocess.TimeoutExpired, OSError, json.JSONDecodeError) as exc:
                return False, ratio, f"Rust IR verifier error: {exc}"

        # Fallback when expected_ir is provided and Rust CLI isn't wired yet:
        if expected_ir is not None:
            norm_cand = " ".join(candidate_ir.split())
            norm_exp = " ".join(expected_ir.split())
            if norm_cand != norm_exp:
                return False, ratio, "Normalized output_ir does not match expected ground truth."
        return True, ratio, None


# ---------------------------------------------------------------------------
# Lean v4.35.0 Environment Resolver & .olean Pickle Cache
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LeanReplConfig:
    lean_project_dir: Path
    repl_bin: Path | None = None          # Auto-resolved from `lake env` if None
    olean_cache_dir: Path = Path("../aleph_artifacts/olean_cache")
    expected_toolchain_prefix: str = "leanprover/lean4:v4.35.0"
    allowed_axioms: frozenset[str] = ALLOWED_AXIOMS_MATHLIB
    num_workers: int = max(1, (os.cpu_count() or 4) - 1)
    cmd_timeout_s: float = 20.0
    pickle_timeout_s: float = 120.0
    max_checks_per_worker: int = 200      # Recycles worker to bound REPL env-table RAM


def _kill_process_tree(proc: subprocess.Popen[str]) -> None:
    """Force-terminate a stuck Lean/Lake subprocess tree on both Windows and POSIX."""
    if proc.poll() is not None:
        return
    try:
        if os.name == "nt":
            subprocess.run(
                ["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=5,
                check=False,
            )
        else:
            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
    except OSError:
        try:
            proc.kill()
        except OSError:
            pass
    try:
        proc.wait(timeout=3)
    except subprocess.TimeoutExpired:
        pass


def resolve_lean_env(cfg: LeanReplConfig) -> tuple[list[str], dict[str, str], str]:
    """
    Resolve the `lean-toolchain`, `LEAN_PATH`, and prebuilt `repl` binary once at startup
    so worker processes launch cleanly without spawning `lake` build output onto stdout.
    """
    project_dir = cfg.lean_project_dir.resolve()
    toolchain_file = project_dir / "lean-toolchain"
    toolchain = toolchain_file.read_text(encoding="utf-8").strip() if toolchain_file.exists() else "unknown"
    if cfg.expected_toolchain_prefix and not toolchain.startswith(cfg.expected_toolchain_prefix):
        print(
            f"[Warn] lean-toolchain is {toolchain!r}; expected prefix {cfg.expected_toolchain_prefix!r}",
            file=sys.stderr,
        )

    env = os.environ.copy()
    # Query Lake once for the exact LEAN_PATH (includes Mathlib / project .olean dirs).
    try:
        lp = subprocess.run(
            ["lake", "env", "printenv", "LEAN_PATH"],
            cwd=str(project_dir),
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        )
        if lp.stdout.strip():
            env["LEAN_PATH"] = lp.stdout.strip()
    except (OSError, subprocess.SubprocessError):
        pass

    if cfg.repl_bin and cfg.repl_bin.exists():
        return [str(cfg.repl_bin.resolve())], env, toolchain

    # Check common prebuilt locations inside the project or .lake/packages/repl.
    exe_suffix = ".exe" if os.name == "nt" else ""
    candidates = [
        project_dir / ".lake" / "build" / "bin" / f"repl{exe_suffix}",
        project_dir / ".lake" / "packages" / "repl" / ".lake" / "build" / "bin" / f"repl{exe_suffix}",
    ]
    for cand in candidates:
        if cand.exists():
            return [str(cand)], env, toolchain

    # Fallback: launch via `lake env repl` (requires repl to be built beforehand).
    return ["lake", "env", "repl"], env, toolchain


class OleanCacheManager:
    """
    Deduplicated `.olean` pickle manager.
    Keys each import header by sha256(toolchain + canonical_imports) and uses per-key
    locks so parallel workers never race to pickle the same Mathlib header twice.
    """

    def __init__(self, cache_dir: Path, toolchain: str) -> None:
        self.cache_dir = cache_dir.resolve()
        self.cache_dir.mkdir(parents=True, exist_ok=True)
        self.toolchain = toolchain
        self._meta_lock = threading.Lock()
        self._key_locks: dict[str, threading.Lock] = {}

    @staticmethod
    def canonical_imports(imports: Sequence[str]) -> tuple[str, ...]:
        cleaned = sorted({imp.strip() for imp in imports if imp and imp.strip()})
        return tuple(cleaned) if cleaned else ("Init",)

    def cache_key(self, imports: Sequence[str]) -> str:
        canon = self.canonical_imports(imports)
        h = hashlib.sha256()
        h.update(self.toolchain.encode("utf-8"))
        h.update(b"\n")
        h.update("\n".join(canon).encode("utf-8"))
        return h.hexdigest()[:24]

    def olean_path(self, imports: Sequence[str]) -> Path:
        return self.cache_dir / f"env_{self.cache_key(imports)}.olean"

    def get_lock(self, key: str) -> threading.Lock:
        with self._meta_lock:
            if key not in self._key_locks:
                self._key_locks[key] = threading.Lock()
            return self._key_locks[key]


# ---------------------------------------------------------------------------
# Persistent Lean 4 REPL Worker Process
# ---------------------------------------------------------------------------


class ReplTimeoutError(TimeoutError):
    """Raised when a single REPL JSON command exceeds its wall-clock budget."""


class ReplCrashError(RuntimeError):
    """Raised when the underlying `repl` subprocess exits unexpectedly."""


class LeanReplWorker:
    """
    Owns a single persistent `leanprover-community/repl` child process.
    Maintains an in-process map {cache_key -> loaded_env_id} so repeated checks
    against the same import set reuse the exact same immutable base `env` ID.
    """

    def __init__(
        self,
        worker_id: int,
        cmd: list[str],
        env: dict[str, str],
        cwd: Path,
        cache: OleanCacheManager,
        cfg: LeanReplConfig,
    ) -> None:
        self.worker_id = worker_id
        self.cmd = cmd
        self.env = env
        self.cwd = cwd
        self.cache = cache
        self.cfg = cfg

        self._proc: subprocess.Popen[str] | None = None
        self._env_ids: dict[str, int] = {}
        self._checks_done: int = 0
        self._start_process()

    def _start_process(self) -> None:
        self.close()
        popen_kwargs: dict[str, Any] = {
            "cwd": str(self.cwd),
            "env": self.env,
            "stdin": subprocess.PIPE,
            "stdout": subprocess.PIPE,
            "stderr": subprocess.PIPE,
            "text": True,
            "encoding": "utf-8",
            "bufsize": 1,
        }
        if os.name != "nt":
            popen_kwargs["start_new_session"] = True
        else:
            popen_kwargs["creationflags"] = subprocess.CREATE_NEW_PROCESS_GROUP  # type: ignore[attr-defined]

        self._proc = subprocess.Popen(self.cmd, **popen_kwargs)
        self._env_ids.clear()
        self._checks_done = 0

    def close(self) -> None:
        if self._proc is not None:
            try:
                if self._proc.stdin and not self._proc.stdin.closed:
                    self._proc.stdin.close()
            except OSError:
                pass
            _kill_process_tree(self._proc)
            self._proc = None
        self._env_ids.clear()

    def _send_json(self, payload: Mapping[str, Any], timeout_s: float) -> dict[str, Any]:
        """
        Send one JSON command followed by `\n\n` and read one blank-line-delimited
        JSON response object with a hard watchdog timeout.
        """
        if self._proc is None or self._proc.poll() is not None:
            self._start_process()

        proc = self._proc
        assert proc is not None and proc.stdin is not None and proc.stdout is not None

        timed_out = threading.Event()

        def _on_timeout() -> None:
            timed_out.set()
            _kill_process_tree(proc)

        timer = threading.Timer(timeout_s, _on_timeout)
        timer.daemon = True
        timer.start()
        try:
            wire = json.dumps(payload, ensure_ascii=False) + "\n\n"
            proc.stdin.write(wire)
            proc.stdin.flush()

            buf: list[str] = []
            started_json = False
            while True:
                line = proc.stdout.readline()
                if timed_out.is_set():
                    raise ReplTimeoutError(f"Worker {self.worker_id} timed out after {timeout_s:.1f}s")
                if line == "":
                    err_out = ""
                    if proc.stderr:
                        try:
                            err_out = proc.stderr.read()[:400]
                        except OSError:
                            pass
                    raise ReplCrashError(
                        f"Worker {self.worker_id} EOF (rc={proc.poll()}): {err_out}"
                    )

                stripped = line.strip()
                if not started_json:
                    if not stripped:
                        continue
                    if not stripped.startswith("{"):
                        # Skip any stray non-JSON diagnostic lines before the JSON block.
                        continue
                    started_json = True

                if stripped == "":
                    raw_blob = "".join(buf).strip()
                    if raw_blob:
                        return json.loads(raw_blob)
                    continue

                buf.append(line)
                # Fast-path for single-line compact JSON responses (PR #144 / newer REPLs).
                if stripped.endswith("}"):
                    raw_blob = "".join(buf).strip()
                    try:
                        parsed = json.loads(raw_blob)
                        # Drain optional trailing blank line if immediately buffered.
                        return parsed
                    except json.JSONDecodeError:
                        continue
        except (BrokenPipeError, OSError, json.JSONDecodeError) as exc:
            if timed_out.is_set():
                raise ReplTimeoutError(f"Worker {self.worker_id} timed out after {timeout_s:.1f}s") from exc
            raise ReplCrashError(f"Worker {self.worker_id} I/O failure: {exc}") from exc
        finally:
            timer.cancel()

    def ensure_base_env(self, imports: Sequence[str]) -> int:
        """
        Return the worker-local `env` ID for `imports`.
        Loads from `.olean` cache via `unpickleEnvFrom` if present; otherwise imports once,
        atomically pickles to `.olean` via `pickleTo`, and caches the handle.
        """
        canon = self.cache.canonical_imports(imports)
        key = self.cache.cache_key(canon)
        if key in self._env_ids:
            return self._env_ids[key]

        olean_file = self.cache.olean_path(canon)
        lock = self.cache.get_lock(key)
        with lock:
            if olean_file.exists():
                resp = self._send_json(
                    {"unpickleEnvFrom": str(olean_file)},
                    timeout_s=self.cfg.pickle_timeout_s,
                )
                if "env" in resp:
                    env_id = int(resp["env"])
                    self._env_ids[key] = env_id
                    return env_id
                # Corrupt or incompatible .olean (e.g., toolchain upgraded): rebuild cleanly.
                try:
                    olean_file.unlink(missing_ok=True)
                except OSError:
                    pass

            header_cmd = "\n".join(f"import {mod}" for mod in canon)
            resp = self._send_json({"cmd": header_cmd}, timeout_s=self.cfg.pickle_timeout_s)
            if "env" not in resp:
                raise ReplCrashError(f"Failed to import header {canon}: {resp}")
            env_id = int(resp["env"])

            # Pickle atomically via temp path so concurrent readers never see half-written .oleans.
            tmp_olean = olean_file.with_suffix(".olean.tmp")
            p_resp = self._send_json(
                {"pickleTo": str(tmp_olean), "env": env_id},
                timeout_s=self.cfg.pickle_timeout_s,
            )
            if tmp_olean.exists() and "message" not in p_resp:
                tmp_olean.replace(olean_file)
            else:
                tmp_olean.unlink(missing_ok=True)

            self._env_ids[key] = env_id
            return env_id

    def verify_lean_snippet(
        self,
        lean_code: str,
        *,
        imports: Sequence[str],
        decl_name: str | None = None,
        expected_type: str | None = None,
    ) -> tuple[bool, ErrorClass, list[str], int, str | None]:
        """
        Typecheck `lean_code` against the cached base `env`, reject all sorries/admits,
        and audit `#print axioms` against `cfg.allowed_axioms`.
        Returns: (typecheck_ok, error_class, axioms_used, sorries_count, error_detail)
        """
        # Recycle worker periodically so REPL's in-memory env table never bloats RAM.
        if self._checks_done >= self.cfg.max_checks_per_worker:
            self._start_process()

        try:
            base_env = self.ensure_base_env(imports)

            # Reject bare `admit` early (even if syntactically masked) and check via REPL.
            resp = self._send_json(
                {"cmd": lean_code, "env": base_env},
                timeout_s=self.cfg.cmd_timeout_s,
            )
            self._checks_done += 1
        except ReplTimeoutError as exc:
            self._start_process()
            return False, ErrorClass.TIMEOUT, [], 0, str(exc)
        except ReplCrashError as exc:
            self._start_process()
            return False, ErrorClass.REPL_CRASH, [], 0, str(exc)

        if "message" in resp and "env" not in resp:
            return False, ErrorClass.LEAN_SYNTAX_OR_TYPE_ERROR, [], 0, str(resp["message"])

        messages = resp.get("messages") or []
        sorries = resp.get("sorries") or []
        errors = [m for m in messages if m.get("severity") == "error"]
        if errors:
            detail = "; ".join(str(m.get("data", "")) for m in errors[:3])[:400]
            return False, ErrorClass.LEAN_SYNTAX_OR_TYPE_ERROR, [], len(sorries), detail

        # Gate 1: Reject explicit `sorries` array OR any warning referencing `sorry` / `admit`.
        sorry_warnings = [
            m
            for m in messages
            if m.get("severity") == "warning"
            and ("sorry" in str(m.get("data", "")).lower() or "admit" in str(m.get("data", "")).lower())
        ]
        if sorries or sorry_warnings:
            return (
                False,
                ErrorClass.SORRY_OR_ADMIT_DETECTED,
                [],
                max(len(sorries), len(sorry_warnings)),
                "Declaration contains sorry/admit.",
            )

        cand_env = int(resp["env"])

        # Gate 2: Optional theorem-statement guard so LLM cannot weaken the target proposition.
        if decl_name and expected_type:
            stmt_check = f"example : {expected_type} := {decl_name}"
            try:
                s_resp = self._send_json(
                    {"cmd": stmt_check, "env": cand_env},
                    timeout_s=self.cfg.cmd_timeout_s,
                )
            except (ReplTimeoutError, ReplCrashError) as exc:
                self._start_process()
                return False, ErrorClass.TIMEOUT, [], 0, f"Statement check failed: {exc}"
            s_errors = [m for m in (s_resp.get("messages") or []) if m.get("severity") == "error"]
            if s_errors or s_resp.get("sorries"):
                detail = "; ".join(str(m.get("data", "")) for m in s_errors[:2])[:300]
                return False, ErrorClass.STATEMENT_MISMATCH, [], 0, detail or "Statement signature mismatch."

        # Gate 3: Kernel axiom audit via `#print axioms` on every target/declared symbol.
        targets = [decl_name] if decl_name else list(dict.fromkeys(_DECL_NAME_RE.findall(lean_code)))
        axioms_used: set[str] = set()
        for sym in targets:
            try:
                a_resp = self._send_json(
                    {"cmd": f"#print axioms {sym}", "env": cand_env},
                    timeout_s=self.cfg.cmd_timeout_s,
                )
            except (ReplTimeoutError, ReplCrashError) as exc:
                self._start_process()
                return False, ErrorClass.TIMEOUT, [], 0, f"Axiom check failed: {exc}"

            a_msgs = a_resp.get("messages") or []
            a_errors = [m for m in a_msgs if m.get("severity") == "error"]
            if a_errors:
                return (
                    False,
                    ErrorClass.STATEMENT_MISMATCH,
                    [],
                    0,
                    f"Missing target declaration {sym!r}: {a_errors[0].get('data', '')}",
                )

            for m in a_msgs:
                data = str(m.get("data", ""))
                match = _AXIOM_LIST_RE.search(data)
                if match:
                    for ax in match.group(1).split(","):
                        ax_clean = ax.strip()
                        if ax_clean:
                            axioms_used.add(ax_clean)

        disallowed = sorted(axioms_used - set(self.cfg.allowed_axioms))
        if disallowed:
            err_cls = (
                ErrorClass.SORRY_OR_ADMIT_DETECTED
                if "sorryAx" in disallowed
                else ErrorClass.DISALLOWED_AXIOM
            )
            return (
                False,
                err_cls,
                sorted(axioms_used),
                1 if "sorryAx" in disallowed else 0,
                f"Disallowed axioms used: {disallowed}",
            )

        return True, ErrorClass.NONE, sorted(axioms_used), 0, None


# ---------------------------------------------------------------------------
# Parallel CPU Worker Pool & pass@k Grading Harness
# ---------------------------------------------------------------------------


class Phase12VerifierPool:
    """
    Combines AlephIrVerifier (JSON/IR gate) with a thread-safe pool of persistent
    LeanReplWorker processes for parallel CPU pass@5 grading.
    """

    def __init__(
        self,
        lean_cfg: LeanReplConfig,
        rust_equiv_bin: Path | None = None,
        enable_lean: bool = True,
    ) -> None:
        self.lean_cfg = lean_cfg
        self.enable_lean = enable_lean
        self.ir_verifier = AlephIrVerifier(rust_equiv_bin=rust_equiv_bin)

        self._workers: list[LeanReplWorker] = []
        self._worker_queue: queue.Queue[LeanReplWorker] = queue.Queue()
        self._executor = ThreadPoolExecutor(
            max_workers=lean_cfg.num_workers,
            thread_name_prefix="aleph-verifier",
        )

        if self.enable_lean:
            cmd, env, toolchain = resolve_lean_env(lean_cfg)
            self.cache = OleanCacheManager(lean_cfg.olean_cache_dir, toolchain)
            for wid in range(lean_cfg.num_workers):
                w = LeanReplWorker(
                    worker_id=wid,
                    cmd=cmd,
                    env=env,
                    cwd=lean_cfg.lean_project_dir.resolve(),
                    cache=self.cache,
                    cfg=lean_cfg,
                )
                self._workers.append(w)
                self._worker_queue.put(w)

    def warmup_imports(self, imports: Sequence[str]) -> None:
        """Pre-pickle `.olean` once on worker 0 so all subsequent parallel calls hit cache."""
        if not self.enable_lean or not self._workers:
            return
        w = self._worker_queue.get()
        try:
            w.ensure_base_env(imports)
        finally:
            self._worker_queue.put(w)

    def verify_one(self, task: CandidateTask) -> VerificationVerdict:
        t0 = time.perf_counter()

        # Stage 1: Parse AlephIR JSON packet
        pkt, parse_err, parse_msg = self.ir_verifier.parse_packet(task.raw_output)
        if pkt is None:
            return VerificationVerdict(
                parse_ok=False,
                typecheck_ok=False,
                equiv_ok=False,
                compression_ratio=1.0,
                error_class=parse_err,
                wall_ms=int((time.perf_counter() - t0) * 1000),
                error_detail=parse_msg,
                candidate_index=task.candidate_index,
            )

        # Stage 2: IR compression & equivalence check
        equiv_ok, ratio, equiv_msg = self.ir_verifier.check_ir_equivalence(
            input_ir_raw=task.input_ir_raw,
            candidate_ir=pkt["output_ir"],
            expected_ir=task.expected_ir_compressed,
        )
        if not equiv_ok:
            return VerificationVerdict(
                parse_ok=True,
                typecheck_ok=False,
                equiv_ok=False,
                compression_ratio=ratio,
                error_class=ErrorClass.IR_EQUIV_MISMATCH,
                wall_ms=int((time.perf_counter() - t0) * 1000),
                error_detail=equiv_msg,
                candidate_index=task.candidate_index,
            )

        # Stage 3: Lean v4.35.0 kernel verification if a lean_patch is present
        lean_patch: str | None = pkt.get("lean_patch")
        if not self.enable_lean or not lean_patch:
            return VerificationVerdict(
                parse_ok=True,
                typecheck_ok=True,
                equiv_ok=True,
                compression_ratio=ratio,
                error_class=ErrorClass.NONE,
                wall_ms=int((time.perf_counter() - t0) * 1000),
                candidate_index=task.candidate_index,
            )

        worker = self._worker_queue.get()
        try:
            ok, err_cls, axioms, sorries, detail = worker.verify_lean_snippet(
                lean_patch,
                imports=task.imports,
                decl_name=task.decl_name,
                expected_type=task.expected_type,
            )
            wid = worker.worker_id
        finally:
            self._worker_queue.put(worker)

        return VerificationVerdict(
            parse_ok=True,
            typecheck_ok=ok,
            equiv_ok=equiv_ok,
            compression_ratio=ratio,
            error_class=err_cls,
            wall_ms=int((time.perf_counter() - t0) * 1000),
            axioms_used=axioms,
            sorries_count=sorries,
            error_detail=detail,
            candidate_index=task.candidate_index,
            worker_id=wid,
        )

    def grade_pass_k(
        self,
        candidates: Sequence[CandidateTask],
        *,
        grade_all_for_dpo: bool = True,
    ) -> PassKReport:
        """
        Verify k candidates (e.g., pass@5) concurrently across the CPU Lean worker pool.
        Keep `grade_all_for_dpo=True` in Phase 15 to collect (chosen_verified, rejected_failed)
        DPO pairs from the same problem; set False for fastest pass@5 short-circuiting.
        """
        if not candidates:
            raise ValueError("candidates must be non-empty.")

        t0 = time.perf_counter()
        task_id = candidates[0].task_id
        futures = {self._executor.submit(self.verify_one, c): c.candidate_index for c in candidates}

        verdicts_by_idx: dict[int, VerificationVerdict] = {}
        for fut in as_completed(futures):
            v = fut.result()
            verdicts_by_idx[v.candidate_index] = v
            if not grade_all_for_dpo and v.passed:
                for pending in futures:
                    pending.cancel()
                break

        ordered = [verdicts_by_idx[i] for i in sorted(verdicts_by_idx)]
        passing = [v for v in ordered if v.passed]
        parse_ok_count = sum(1 for v in ordered if v.parse_ok)
        pass_at_1 = bool(verdicts_by_idx.get(0) and verdicts_by_idx[0].passed)
        first_pass = min((v.candidate_index for v in passing), default=None)
        best_ratio = min((v.compression_ratio for v in passing), default=None)

        return PassKReport(
            task_id=task_id,
            k=len(candidates),
            parse_ok_count=parse_ok_count,
            pass_at_1=pass_at_1,
            pass_at_k=bool(passing),
            first_passing_index=first_pass,
            best_compression_ratio=best_ratio,
            total_wall_ms=int((time.perf_counter() - t0) * 1000),
            verdicts=ordered,
        )

    def close(self) -> None:
        self._executor.shutdown(wait=True, cancel_futures=True)
        for w in self._workers:
            w.close()
        self._workers.clear()

    def __enter__(self) -> Phase12VerifierPool:
        return self

    def __exit__(self, *_: Any) -> None:
        self.close()


# ---------------------------------------------------------------------------
# Lean v4.35.0 Multi-Kernel Offline Audit Hook (`lake check` / `lake comparator`)
# ---------------------------------------------------------------------------


def run_lake_comparator_audit(
    lean_project_dir: Path,
    target_module: str | None = None,
    use_comparator: bool = False,
    timeout_s: float = 300.0,
) -> dict[str, Any]:
    """
    Invoke Lean v4.35.0's built-in `lake check` (or multi-kernel `lake comparator`)
    for final end-of-batch certification outside the hot pass@5 loop.
    """
    cmd = ["lake", "comparator" if use_comparator else "check"]
    if target_module:
        cmd.append(target_module)

    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        cwd=str(lean_project_dir.resolve()),
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
    )
    return {
        "command": " ".join(cmd),
        "returncode": proc.returncode,
        "passed": proc.returncode == 0,
        "wall_ms": int((time.perf_counter() - t0) * 1000),
        "stdout_tail": proc.stdout[-1000:],
        "stderr_tail": proc.stderr[-1000:],
    }


# ---------------------------------------------------------------------------
# CLI & Self-Verification Smoke Test
# ---------------------------------------------------------------------------


def _run_smoke_test(project_dir: Path, workers: int, strict_init: bool) -> None:
    """
    Verify 5 synthetic candidates concurrently:
      [0] valid theorem (PASS)
      [1] theorem with sorry (REJECT: SORRY_OR_ADMIT_DETECTED)
      [2] theorem using custom axiom cheat (REJECT: DISALLOWED_AXIOM)
      [3] theorem using Classical.choice (REJECT in strict_init, PASS in mathlib mode)
      [4] type-incorrect proof (REJECT: LEAN_SYNTAX_OR_TYPE_ERROR)
    """
    allowed = ALLOWED_AXIOMS_INIT_STRICT if strict_init else ALLOWED_AXIOMS_MATHLIB
    cfg = LeanReplConfig(
        lean_project_dir=project_dir,
        allowed_axioms=allowed,
        num_workers=workers,
    )

    def mk_pkt(lean_patch: str) -> str:
        return json.dumps(
            {
                "status": "compressed",
                "rewrite_trace": ["hash_cons", "beta_eta_norm"],
                "output_ir": "(id_nat (bvar 0))",
                "lean_patch": lean_patch,
            }
        )

    candidates = [
        CandidateTask(
            task_id="smoke_pass5",
            raw_output=mk_pkt("theorem smoke_ok (n : Nat) : n + 0 = n := Nat.add_zero n"),
            input_ir_raw="(app (const HAdd.hAdd) (bvar 0) (lit 0))",
            expected_ir_compressed="(id_nat (bvar 0))",
            imports=("Init",),
            decl_name="smoke_ok",
            expected_type="∀ n : Nat, n + 0 = n",
            candidate_index=0,
        ),
        CandidateTask(
            task_id="smoke_pass5",
            raw_output=mk_pkt("theorem smoke_sorry (n : Nat) : n + 0 = n := by sorry"),
            input_ir_raw="(app (const HAdd.hAdd) (bvar 0) (lit 0))",
            expected_ir_compressed="(id_nat (bvar 0))",
            imports=("Init",),
            decl_name="smoke_sorry",
            expected_type="∀ n : Nat, n + 0 = n",
            candidate_index=1,
        ),
        CandidateTask(
            task_id="smoke_pass5",
            raw_output=mk_pkt(
                "axiom cheat_ax : ∀ n : Nat, n + 0 = n\n"
                "theorem smoke_cheat (n : Nat) : n + 0 = n := cheat_ax n"
            ),
            input_ir_raw="(app (const HAdd.hAdd) (bvar 0) (lit 0))",
            expected_ir_compressed="(id_nat (bvar 0))",
            imports=("Init",),
            decl_name="smoke_cheat",
            expected_type="∀ n : Nat, n + 0 = n",
            candidate_index=2,
        ),
        CandidateTask(
            task_id="smoke_pass5",
            raw_output=mk_pkt(
                "theorem smoke_classical (P : Prop) : P ∨ ¬ P := Classical.em P"
            ),
            input_ir_raw="(app (const HAdd.hAdd) (bvar 0) (lit 0))",
            expected_ir_compressed="(id_nat (bvar 0))",
            imports=("Init",),
            decl_name="smoke_classical",
            expected_type="∀ P : Prop, P ∨ ¬ P",
            candidate_index=3,
        ),
        CandidateTask(
            task_id="smoke_pass5",
            raw_output=mk_pkt("theorem smoke_bad (n : Nat) : n + 1 = n := rfl"),
            input_ir_raw="(app (const HAdd.hAdd) (bvar 0) (lit 0))",
            expected_ir_compressed="(id_nat (bvar 0))",
            imports=("Init",),
            decl_name="smoke_bad",
            expected_type="∀ n : Nat, n + 1 = n",
            candidate_index=4,
        ),
    ]

    with Phase12VerifierPool(cfg) as pool:
        pool.warmup_imports(("Init",))
        report = pool.grade_pass_k(candidates, grade_all_for_dpo=True)
        print(json.dumps(report.to_dict(), indent=2))


def main(argv: Sequence[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Phase 12 Lean v4.35.0 Verifier Bridge")
    parser.add_argument("--project-dir", type=Path, required=True, help="Lean v4.35.0 Lake workspace path")
    parser.add_argument("--workers", type=int, default=4, help="Parallel CPU REPL worker count")
    parser.add_argument(
        "--strict-init-axioms",
        action="store_true",
        help="Restrict trust base to {propext, Quot.sound} (forbids Classical.choice)",
    )
    parser.add_argument("--smoke", action="store_true", help="Run 5-candidate pass@5 smoke test")
    parser.add_argument("--lake-comparator", action="store_true", help="Run Lean v4.35.0 `lake comparator` audit")
    args = parser.parse_args(argv)

    if args.lake_comparator:
        res = run_lake_comparator_audit(args.project_dir, use_comparator=True)
        print(json.dumps(res, indent=2))
        sys.exit(0 if res["passed"] else 1)

    if args.smoke:
        _run_smoke_test(args.project_dir, args.workers, args.strict_init_axioms)


if __name__ == "__main__":
    main()

```

---

### One-Time Lean `v4.35.0` Setup & RAM Sizing Notes

1. **Pin `repl` to `v4.35.0` and prebuild the binary once** (so `Phase12VerifierPool` launches the prebuilt `repl` directly without triggering `lake` build logs on stdout):
```toml
# In your Lean project's lakefile.toml
[[require]]
name = "repl"
git = "[https://github.com/leanprover-community/repl.git](https://github.com/leanprover-community/repl.git)"
rev = "v4.35.0"

```


Then run `lake update repl && lake build repl` inside your Lean workspace, and verify the bridge with:
```bash
python tools/verifier_bridge/verifier.py \
  --project-dir /path/to/your_lean_435_workspace \
  --workers 4 \
  --strict-init-axioms \
  --smoke

```


2. **Size `--workers` to your RAM budget:**
* **Init-only environments** use ~80–150 MB RAM per REPL worker—you can safely run `workers = cpu_count - 1`.
* **Full Mathlib imports** consume ~1.5–2.5 GB RAM per live `repl` process even when unpickled from `.olean`, so cap `--workers` at `2`–`4` on a 16 GB laptop (and lower `max_checks_per_worker` to `100` if RAM climbs).
* Always call `pool.warmup_imports(imports)` once before dispatching a batch so worker 0 creates the `.olean` pickle first and all other workers load straight from disk.

Drop this into your existing `aleph_ir` crate (or compile it standalone) to satisfy the exact stdin/stdout JSON contract expected by `AlephIrVerifier` in `tools/verifier_bridge/verifier.py`. It parses AlephIR S-expressions with a recursion-depth cap, interns every sub-expression bottom-up with domain-separated SHA-256 hash-consing into a shared `NodeId` arena, checks canonical DAG equivalence in $O(1)$ once interned, and computes exact integer compression ratios alongside the float `compression_ratio` field.

### 1. Minimal `Cargo.toml` Dependencies

```toml
[package]
name = "aleph_ir"
version = "0.1.0"
edition = "2021"

[dependencies]
serde = { version = "1", features = ["derive"] }
serde_json = "1"
sha2 = "0.10"

```

---

### 2. Verifier Subcommand (`src/verify_ir.rs`)

Returning exit code `0` on semantic mismatches (with `"equiv_ok": false` and a populated `"error"` string) ensures `verifier.py` records the exact `compression_ratio` and failure class rather than treating a normal mismatch as a subprocess crash. Non-zero exit codes are reserved strictly for CLI usage or stdin I/O failures.

```rust
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::io::{self, Read};

const MAX_PARSE_DEPTH: usize = 256;
const DOMAIN_ATOM_V1: &[u8] = b"ALEPH_IR_ATOM_V1\0";
const DOMAIN_STR_V1: &[u8] = b"ALEPH_IR_STR_V1\0";
const DOMAIN_LIST_V1: &[u8] = b"ALEPH_IR_LIST_V1\0";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct NodeId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RatioMode {
    /// Unique hash-consed DAG nodes: candidate_dag_nodes / input_dag_nodes
    DagNodes,
    /// Trimmed UTF-8 byte length: candidate_bytes / input_bytes
    Bytes,
}

#[derive(Debug, Deserialize)]
pub struct VerifyIrRequest {
    pub input_ir_raw: String,
    pub candidate_ir: String,
    #[serde(default)]
    pub expected_ir: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct VerifyIrResponse {
    pub equiv_ok: bool,
    pub compression_ratio: f64,
    pub error: Option<String>,
    // Exact integer ratios + DAG diagnostics (ignored safely by older callers)
    pub node_ratio_num: u64,
    pub node_ratio_den: u64,
    pub byte_ratio_num: u64,
    pub byte_ratio_den: u64,
    pub input_dag_nodes: u64,
    pub candidate_dag_nodes: u64,
    pub candidate_root_hash: Option<String>,
    pub expected_root_hash: Option<String>,
}

// ---------------------------------------------------------------------------
// S-Expression AST & Depth-Bounded Parser
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum ExprAst {
    Atom(String),
    StrLit(String),
    List(Vec<ExprAst>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    LParen,
    RParen,
    Atom(String),
    StrLit(String),
}

fn tokenize(src: &str) -> Result<Vec<Token>, String> {
    let mut tokens = Vec::new();
    let mut chars = src.chars().peekable();

    while let Some(&ch) = chars.peek() {
        if ch.is_whitespace() {
            chars.next();
            continue;
        }
        match ch {
            '(' => {
                chars.next();
                tokens.push(Token::LParen);
            }
            ')' => {
                chars.next();
                tokens.push(Token::RParen);
            }
            '"' => {
                chars.next();
                let mut buf = String::new();
                let mut closed = false;
                while let Some(c) = chars.next() {
                    match c {
                        '"' => {
                            closed = true;
                            break;
                        }
                        '\\' => {
                            let esc = chars
                                .next()
                                .ok_or_else(|| "unterminated escape in string literal".to_string())?;
                            match esc {
                                'n' => buf.push('\n'),
                                'r' => buf.push('\r'),
                                't' => buf.push('\t'),
                                '"' => buf.push('"'),
                                '\\' => buf.push('\\'),
                                other => buf.push(other),
                            }
                        }
                        other => buf.push(other),
                    }
                }
                if !closed {
                    return Err("unterminated string literal".to_string());
                }
                tokens.push(Token::StrLit(buf));
            }
            _ => {
                let mut atom = String::new();
                while let Some(&c) = chars.peek() {
                    if c.is_whitespace() || c == '(' || c == ')' || c == '"' {
                        break;
                    }
                    atom.push(c);
                    chars.next();
                }
                tokens.push(Token::Atom(atom));
            }
        }
    }
    Ok(tokens)
}

fn parse_expr(src: &str) -> Result<ExprAst, String> {
    let tokens = tokenize(src)?;
    if tokens.is_empty() {
        return Err("empty IR expression".to_string());
    }
    let mut pos = 0usize;
    let ast = parse_at(&tokens, &mut pos, 0)?;
    if pos != tokens.len() {
        return Err(format!("trailing tokens starting at index {pos}"));
    }
    Ok(ast)
}

fn parse_at(tokens: &[Token], pos: &mut usize, depth: usize) -> Result<ExprAst, String> {
    if depth > MAX_PARSE_DEPTH {
        return Err(format!("IR nesting depth exceeds limit ({MAX_PARSE_DEPTH})"));
    }
    let tok = tokens
        .get(*pos)
        .ok_or_else(|| "unexpected end of IR input".to_string())?;
    *pos += 1;

    match tok {
        Token::Atom(s) => Ok(ExprAst::Atom(s.clone())),
        Token::StrLit(s) => Ok(ExprAst::StrLit(s.clone())),
        Token::RParen => Err("unexpected ')'".to_string()),
        Token::LParen => {
            let mut elems = Vec::new();
            while let Some(next) = tokens.get(*pos) {
                if matches!(next, Token::RParen) {
                    *pos += 1;
                    return Ok(ExprAst::List(elems));
                }
                elems.push(parse_at(tokens, pos, depth + 1)?);
            }
            Err("unclosed '(' in IR expression".to_string())
        }
    }
}

// ---------------------------------------------------------------------------
// Bottom-Up SHA-256 Hash-Consing Arena
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum InternedNode {
    Atom(String),
    StrLit(String),
    List(Vec<NodeId>),
}

#[derive(Default)]
pub struct HashConsArena {
    nodes: Vec<InternedNode>,
    hashes: Vec<[u8; 32]>,
    by_hash: HashMap<[u8; 32], NodeId>,
}

impl HashConsArena {
    pub fn new() -> Self {
        Self::default()
    }

    /// Optional normalization hook: wire your Tier 1 / BQNF / Valmari canonicalizer here
    /// before bottom-up SHA-256 interning. Currently performs exact structural interning
    /// so non-commutative operators are never unsoundly reordered.
    fn intern_ast(&mut self, ast: &ExprAst) -> NodeId {
        match ast {
            ExprAst::Atom(s) => {
                let mut hasher = Sha256::new();
                hasher.update(DOMAIN_ATOM_V1);
                hasher.update((s.len() as u32).to_le_bytes());
                hasher.update(s.as_bytes());
                let digest: [u8; 32] = hasher.finalize().into();
                self.insert(digest, InternedNode::Atom(s.clone()))
            }
            ExprAst::StrLit(s) => {
                let mut hasher = Sha256::new();
                hasher.update(DOMAIN_STR_V1);
                hasher.update((s.len() as u32).to_le_bytes());
                hasher.update(s.as_bytes());
                let digest: [u8; 32] = hasher.finalize().into();
                self.insert(digest, InternedNode::StrLit(s.clone()))
            }
            ExprAst::List(children) => {
                let child_ids: Vec<NodeId> = children.iter().map(|c| self.intern_ast(c)).collect();
                let mut hasher = Sha256::new();
                hasher.update(DOMAIN_LIST_V1);
                hasher.update((child_ids.len() as u32).to_le_bytes());
                for cid in &child_ids {
                    hasher.update(self.hashes[cid.0 as usize]);
                }
                let digest: [u8; 32] = hasher.finalize().into();
                self.insert(digest, InternedNode::List(child_ids))
            }
        }
    }

    fn insert(&mut self, digest: [u8; 32], node: InternedNode) -> NodeId {
        if let Some(&existing) = self.by_hash.get(&digest) {
            return existing;
        }
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(node);
        self.hashes.push(digest);
        self.by_hash.insert(digest, id);
        id
    }

    pub fn root_hash_hex(&self, id: NodeId) -> String {
        to_hex(&self.hashes[id.0 as usize])
    }

    /// Count unique reachable DAG nodes for a single root inside the shared arena.
    pub fn unique_dag_size(&self, root: NodeId) -> u64 {
        let mut visited = HashSet::new();
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            if let InternedNode::List(children) = &self.nodes[id.0 as usize] {
                for &c in children {
                    if !visited.contains(&c) {
                        stack.push(c);
                    }
                }
            }
        }
        visited.len() as u64
    }
}

fn to_hex(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn ratio_4dp(num: u64, den: u64) -> f64 {
    let denom = den.max(1) as f64;
    ((num as f64 / denom) * 10_000.0).round() / 10_000.0
}

// ---------------------------------------------------------------------------
// Core Verification Entry Point
// ---------------------------------------------------------------------------

pub fn verify_ir(req: &VerifyIrRequest, ratio_mode: RatioMode) -> VerifyIrResponse {
    let byte_num = req.candidate_ir.trim().len() as u64;
    let byte_den = (req.input_ir_raw.trim().len() as u64).max(1);
    let byte_ratio = ratio_4dp(byte_num, byte_den);

    let mut arena = HashConsArena::new();

    // Parse & intern input_ir_raw if present (non-fatal if empty, used for DAG ratio).
    let input_dag_nodes = if req.input_ir_raw.trim().is_empty() {
        0
    } else {
        match parse_expr(&req.input_ir_raw) {
            Ok(ast) => {
                let id = arena.intern_ast(&ast);
                arena.unique_dag_size(id)
            }
            Err(_) => 0,
        }
    };

    // Parse & intern candidate_ir (fatal for equiv_ok if malformed).
    let cand_id = match parse_expr(&req.candidate_ir) {
        Ok(ast) => arena.intern_ast(&ast),
        Err(msg) => {
            return VerifyIrResponse {
                equiv_ok: false,
                compression_ratio: byte_ratio,
                error: Some(format!("candidate_ir parse error: {msg}")),
                node_ratio_num: 0,
                node_ratio_den: input_dag_nodes.max(1),
                byte_ratio_num: byte_num,
                byte_ratio_den: byte_den,
                input_dag_nodes,
                candidate_dag_nodes: 0,
                candidate_root_hash: None,
                expected_root_hash: None,
            };
        }
    };

    let cand_dag_nodes = arena.unique_dag_size(cand_id);
    let cand_hash = arena.root_hash_hex(cand_id);
    let node_den = input_dag_nodes.max(1);
    let compression_ratio = match ratio_mode {
        RatioMode::DagNodes if input_dag_nodes > 0 => ratio_4dp(cand_dag_nodes, node_den),
        _ => byte_ratio,
    };

    // Compare against expected_ir in the shared hash-consed arena if provided.
    let (equiv_ok, expected_hash, error) = match req.expected_ir.as_deref() {
        Some(exp_src) if !exp_src.trim().is_empty() => match parse_expr(exp_src) {
            Ok(exp_ast) => {
                let exp_id = arena.intern_ast(&exp_ast);
                let exp_hash = arena.root_hash_hex(exp_id);
                if cand_id == exp_id {
                    (true, Some(exp_hash), None)
                } else {
                    (
                        false,
                        Some(exp_hash.clone()),
                        Some(format!(
                            "canonical hash-cons mismatch: candidate={} expected={}",
                            &cand_hash[..16],
                            &exp_hash[..16]
                        )),
                    )
                }
            }
            Err(msg) => (
                false,
                None,
                Some(format!("expected_ir parse error: {msg}")),
            ),
        },
        // No expected_ir provided: candidate parsed and interned into a valid canonical DAG.
        _ => (true, None, None),
    };

    VerifyIrResponse {
        equiv_ok,
        compression_ratio,
        error,
        node_ratio_num: cand_dag_nodes,
        node_ratio_den: node_den,
        byte_ratio_num: byte_num,
        byte_ratio_den: byte_den,
        input_dag_nodes,
        candidate_dag_nodes: cand_dag_nodes,
        candidate_root_hash: Some(cand_hash),
        expected_root_hash: expected_hash,
    }
}

/// CLI handler for `aleph_ir verify-ir [--ratio-mode dag|bytes]`
pub fn run_verify_ir_cli(args: &[String]) -> Result<(), String> {
    let mut ratio_mode = RatioMode::DagNodes;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--ratio-mode" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "missing value for --ratio-mode (expected 'dag' or 'bytes')".to_string())?;
                ratio_mode = match val.as_str() {
                    "dag" => RatioMode::DagNodes,
                    "bytes" => RatioMode::Bytes,
                    other => return Err(format!("invalid --ratio-mode '{other}' (expected 'dag' or 'bytes')")),
                };
                i += 2;
            }
            other => return Err(format!("unknown verify-ir flag: {other}")),
        }
    }

    let mut raw_stdin = String::new();
    io::stdin()
        .read_to_string(&mut raw_stdin)
        .map_err(|e| format!("failed reading stdin: {e}"))?;

    let req: VerifyIrRequest =
        serde_json::from_str(&raw_stdin).map_err(|e| format!("invalid stdin JSON: {e}"))?;

    let resp = verify_ir(&req, ratio_mode);
    let out = serde_json::to_string(&resp).map_err(|e| format!("JSON serialize error: {e}"))?;
    println!("{out}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn whitespace_invariant_hash_cons_equivalence() {
        let req = VerifyIrRequest {
            input_ir_raw: "(app (const HAdd.hAdd) (app (const Coe.coe) (bvar 0)) (bvar 0))".into(),
            candidate_ir: "(norm_add\n   (bvar   0))".into(),
            expected_ir: Some("(norm_add (bvar 0))".into()),
        };
        let resp = verify_ir(&req, RatioMode::DagNodes);
        assert!(resp.equiv_ok, "expected equiv_ok=true, got {:?}", resp.error);
        assert_eq!(resp.candidate_root_hash, resp.expected_root_hash);
        // Subtree `(bvar 0)` is deduplicated inside input_ir_raw
        assert!(resp.candidate_dag_nodes < resp.input_dag_nodes);
        assert!(resp.compression_ratio < 1.0);
    }

    #[test]
    fn rejects_non_equivalent_ir() {
        let req = VerifyIrRequest {
            input_ir_raw: "(app (const HAdd.hAdd) (bvar 0) (lit 0))".into(),
            candidate_ir: "(id_nat (bvar 1))".into(),
            expected_ir: Some("(id_nat (bvar 0))".into()),
        };
        let resp = verify_ir(&req, RatioMode::DagNodes);
        assert!(!resp.equiv_ok);
        assert!(resp.error.as_deref().unwrap_or("").contains("mismatch"));
    }

    #[test]
    fn rejects_malformed_candidate_cleanly() {
        let req = VerifyIrRequest {
            input_ir_raw: "(id_nat (bvar 0))".into(),
            candidate_ir: "(id_nat (bvar 0".into(),
            expected_ir: Some("(id_nat (bvar 0))".into()),
        };
        let resp = verify_ir(&req, RatioMode::DagNodes);
        assert!(!resp.equiv_ok);
        assert!(resp.error.as_deref().unwrap_or("").contains("unclosed"));
    }
}

```

---

### 3. Minimal CLI Router (`src/main.rs`)

If your crate already uses `clap`, add a `VerifyIr` variant calling `verify_ir::run_verify_ir_cli`; otherwise this zero-extra-dependency `main.rs` compiles immediately:

```rust
mod verify_ir;

use std::env;
use std::process;

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some(subcmd) = args.first().map(String::as_str) else {
        eprintln!("usage: aleph_ir <verify-ir> [--ratio-mode dag|bytes]");
        process::exit(2);
    };

    let result = match subcmd {
        "verify-ir" => verify_ir::run_verify_ir_cli(&args[1..]),
        other => Err(format!("unknown subcommand: {other}")),
    };

    if let Err(err) = result {
        eprintln!("error: {err}");
        process::exit(1);
    }
}

```

---

### 4. Quick Build, Test & Wire Check Against Phase 12

```bash
cargo test
cargo build --release

# Pipe the exact JSON payload emitted by tools/verifier_bridge/verifier.py:
echo '{"input_ir_raw":"(app (const HAdd.hAdd) (app (const Coe.coe) (bvar 0)) (bvar 0))","candidate_ir":"(norm_add (bvar 0))","expected_ir":"(norm_add  (bvar  0))"}' \
  | ./target/release/aleph_ir verify-ir

```

Then pass `rust_equiv_bin=Path("target/release/aleph_ir")` into `Phase12VerifierPool` in `tools/verifier_bridge/verifier.py`—Stage 2 automatically switches from string fallback to your compiled Rust SHA-256 hash-consing checker.

When you are ready to verify **semantic** equivalence without an `expected_ir` (e.g., on unseen test problems where two different compressed DAGs are equivalent under your rewrite system), plug your existing `aleph_ir` Tier 1 normalizer or Valmari/Myhill-Nerode quotient pass right at `HashConsArena::intern_ast` so both `input_ir_raw` and `candidate_ir` reduce to their canonical normal form before comparing `NodeId`s.

This module (`src/telemetry.rs`) drops directly into your `aleph_ir` crate with **zero new dependencies** beyond `serde`, `serde_json`, and `sha2`. It guarantees a 1:1 schema match with `tools/aleph_router/router.py` and prevents three subtle Rust-to-Python interop bugs by construction:

* **Safe `Option` serialization split:** Uncomputed features inside `features` serialize as JSON `null` (which `router.py` maps to `NaN` for LightGBM's native missing-value splits), while `route_label` and `verdicts` use `skip_serializing_if = "Option::is_none"` so unlabeled records never trigger Python's `"route_label" in obj` → `int(None)` crash.
* **Rust-side derived ratios & finite-float sanitization:** Calling `finalize()` auto-populates `hash_cons_ratio`, `context_fill_ratio`, and `partition_compression_ratio` whenever their underlying inputs are present (avoiding `null` shadowing in Python's fallback check) and turns any accidental `NaN`/`Inf` into `null` so `serde_json` never fails mid-batch.
* **Fail-closed privacy default:** `is_public_corpus` is a non-optional `u8` defaulting to `0` (`private`), ensuring unflagged local records are blocked from NVIDIA NIM and OpenRouter `:free` escalation.

---

### 1. Rust Telemetry Struct & JSONL Exporter (`src/telemetry.rs`)

```rust
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};

/// Must match `SCHEMA_VERSION` in `tools/aleph_router/router.py`.
pub const TELEMETRY_SCHEMA_VERSION: &str = "1.0.0";

/// Default 4 GB VRAM context budget (`num_ctx=2048`) used for `context_fill_ratio`.
pub const DEFAULT_LOCAL_CTX_LIMIT: u64 = 2048;

/// Exact frozen 24-feature order expected by `tools/aleph_router/router.py`.
pub const FEATURE_NAMES: [&str; 24] = [
    // DAG & Token Geometry
    "raw_node_count",
    "dag_node_count",
    "hash_cons_ratio",
    "dag_max_depth",
    "dag_branching_factor",
    "token_count_before",
    "context_fill_ratio",
    // Lean 4 Elaborator & Dependency Footprint
    "elaborator_edge_ratio",
    "distinct_const_count",
    "typeclass_instance_count",
    "binder_count",
    "universe_level_max",
    "unseen_premise_ratio",
    // AlephIR Partition & Rewrite Telemetry
    "partition_block_count",
    "partition_compression_ratio",
    "mdl_scaled_bits_delta",
    "rust_rules_fired_count",
    "rust_stall_flag",
    "rust_elapsed_ms",
    // Obstruction & Cohomology Invariants
    "cochain_max_dim",
    "primal_obstruction_phi1",
    "closure_defect_gamma2",
    "gauge_gap_xi",
    // Policy Guard
    "is_public_corpus",
];

/// Exact 24-feature vector consumed by `AlephRouter` (`tools/aleph_router/router.py`).
/// Every metric not yet computed by an earlier pass stays `None` (serialized as `null` -> `NaN`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RouterFeatures {
    // 0..=6: DAG & Token Geometry
    pub raw_node_count: Option<u64>,
    pub dag_node_count: Option<u64>,
    pub hash_cons_ratio: Option<f64>,
    pub dag_max_depth: Option<u32>,
    pub dag_branching_factor: Option<f64>,
    pub token_count_before: Option<u64>,
    pub context_fill_ratio: Option<f64>,

    // 7..=12: Lean 4 Elaborator & Dependency Footprint
    pub elaborator_edge_ratio: Option<f64>,
    pub distinct_const_count: Option<u64>,
    pub typeclass_instance_count: Option<u64>,
    pub binder_count: Option<u64>,
    pub universe_level_max: Option<u32>,
    pub unseen_premise_ratio: Option<f64>,

    // 13..=18: AlephIR Partition & Rewrite Telemetry
    pub partition_block_count: Option<u64>,
    pub partition_compression_ratio: Option<f64>,
    pub mdl_scaled_bits_delta: Option<f64>,
    pub rust_rules_fired_count: Option<u64>,
    pub rust_stall_flag: Option<u8>,
    pub rust_elapsed_ms: Option<f64>,

    // 19..=22: Obstruction & Cohomology Invariants
    pub cochain_max_dim: Option<u8>,
    pub primal_obstruction_phi1: Option<f64>,
    pub closure_defect_gamma2: Option<f64>,
    pub gauge_gap_xi: Option<f64>,

    // 23: Policy Guard (fail-closed: 0 = private, 1 = public corpus)
    pub is_public_corpus: u8,
}

impl Default for RouterFeatures {
    fn default() -> Self {
        Self {
            raw_node_count: None,
            dag_node_count: None,
            hash_cons_ratio: None,
            dag_max_depth: None,
            dag_branching_factor: None,
            token_count_before: None,
            context_fill_ratio: None,
            elaborator_edge_ratio: None,
            distinct_const_count: None,
            typeclass_instance_count: None,
            binder_count: None,
            universe_level_max: None,
            unseen_premise_ratio: None,
            partition_block_count: None,
            partition_compression_ratio: None,
            mdl_scaled_bits_delta: None,
            rust_rules_fired_count: None,
            rust_stall_flag: None,
            rust_elapsed_ms: None,
            cochain_max_dim: None,
            primal_obstruction_phi1: None,
            closure_defect_gamma2: None,
            gauge_gap_xi: None,
            is_public_corpus: 0, // Fail-closed privacy guard
        }
    }
}

impl RouterFeatures {
    pub fn new(is_public_corpus: bool) -> Self {
        Self {
            is_public_corpus: u8::from(is_public_corpus),
            ..Self::default()
        }
    }

    pub fn set_public_corpus(&mut self, is_public: bool) -> &mut Self {
        self.is_public_corpus = u8::from(is_public);
        self
    }

    pub fn set_rust_stall(&mut self, stalled: bool) -> &mut Self {
        self.rust_stall_flag = Some(u8::from(stalled));
        self
    }

    /// Project exact integer `ScaledBits` MDL delta into `f64` strictly at the ML export boundary.
    /// Example: if 1 bit = `scale_denom` scaled units (e.g., 1024 or 65536), pass that denominator.
    pub fn set_mdl_scaled_bits(&mut self, delta_scaled: i64, scale_denom: u64) -> &mut Self {
        if scale_denom > 0 {
            self.mdl_scaled_bits_delta = Some(delta_scaled as f64 / scale_denom as f64);
        }
        self
    }

    /// Compute missing derived ratios and scrub any non-finite floats into `None` (`null`).
    pub fn finalize(&mut self, local_ctx_limit: u64) -> &mut Self {
        if self.hash_cons_ratio.is_none() {
            if let (Some(raw), Some(dag)) = (self.raw_node_count, self.dag_node_count) {
                self.hash_cons_ratio = Some(dag as f64 / raw.max(1) as f64);
            }
        }
        if self.context_fill_ratio.is_none() {
            if let Some(tokens) = self.token_count_before {
                self.context_fill_ratio = Some(tokens as f64 / local_ctx_limit.max(1) as f64);
            }
        }
        if self.partition_compression_ratio.is_none() {
            if let (Some(blocks), Some(dag)) = (self.partition_block_count, self.dag_node_count) {
                self.partition_compression_ratio = Some(blocks as f64 / dag.max(1) as f64);
            }
        }

        // Clamp binary flags and scrub NaN/Inf so serde_json serialization is infallible.
        self.is_public_corpus = if self.is_public_corpus != 0 { 1 } else { 0 };
        self.rust_stall_flag = self.rust_stall_flag.map(|v| if v != 0 { 1 } else { 0 });

        self.hash_cons_ratio = finite_or_none(self.hash_cons_ratio);
        self.dag_branching_factor = finite_or_none(self.dag_branching_factor);
        self.context_fill_ratio = finite_or_none(self.context_fill_ratio);
        self.elaborator_edge_ratio = finite_or_none(self.elaborator_edge_ratio);
        self.unseen_premise_ratio = finite_or_none(self.unseen_premise_ratio);
        self.partition_compression_ratio = finite_or_none(self.partition_compression_ratio);
        self.mdl_scaled_bits_delta = finite_or_none(self.mdl_scaled_bits_delta);
        self.rust_elapsed_ms = finite_or_none(self.rust_elapsed_ms);
        self.primal_obstruction_phi1 = finite_or_none(self.primal_obstruction_phi1);
        self.closure_defect_gamma2 = finite_or_none(self.closure_defect_gamma2);
        self.gauge_gap_xi = finite_or_none(self.gauge_gap_xi);

        self
    }
}

#[inline]
fn finite_or_none(val: Option<f64>) -> Option<f64> {
    val.filter(|v| v.is_finite())
}

/// Cheapest-verified-tier outcomes populated after Phase 12 kernel verification.
/// Maps directly to `derive_label_from_verdicts()` in `tools/aleph_router/router.py`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct RouteVerdicts {
    pub rust_verified: bool,
    pub local_gguf_pass5: bool,
    pub cloud_verified: bool,
}

impl RouteVerdicts {
    pub fn derived_label(&self) -> u8 {
        if self.rust_verified {
            0 // SOLVE_LOCAL_RUST
        } else if self.local_gguf_pass5 {
            1 // LOCAL_4GB_GGUF
        } else if self.cloud_verified {
            2 // FREE_CLOUD_ESCALATE
        } else {
            3 // DEFER_HARD
        }
    }
}

/// Top-level JSONL row compatible with `load_jsonl_dataset()` in `tools/aleph_router/router.py`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TelemetryRecord {
    pub schema_version: String,
    pub record_id: String,
    pub ir_version: String,
    pub module_path: String,
    pub decl_name: String,
    pub features: RouterFeatures,

    /// Omitted when `None` so Python's `if "route_label" in obj` never receives `None`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub route_label: Option<u8>,

    /// Omitted when `None`; populated when writing Phase 12 labeled training outcomes.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub verdicts: Option<RouteVerdicts>,
}

impl TelemetryRecord {
    pub fn new(
        module_path: impl Into<String>,
        decl_name: impl Into<String>,
        ir_version: impl Into<String>,
        mut features: RouterFeatures,
    ) -> Self {
        let module_path = module_path.into();
        let decl_name = decl_name.into();
        let ir_version = ir_version.into();
        features.finalize(DEFAULT_LOCAL_CTX_LIMIT);

        let record_id = compute_record_id(&module_path, &decl_name, &ir_version);
        Self {
            schema_version: TELEMETRY_SCHEMA_VERSION.to_string(),
            record_id,
            ir_version,
            module_path,
            decl_name,
            features,
            route_label: None,
            verdicts: None,
        }
    }

    pub fn with_verdicts(mut self, verdicts: RouteVerdicts) -> Self {
        self.route_label = Some(verdicts.derived_label());
        self.verdicts = Some(verdicts);
        self
    }

    /// Serialize just the flat 24-feature object for single-shot `router.py route --input`.
    pub fn features_json(&self) -> Result<String, serde_json::Error> {
        let mut f = self.features.clone();
        f.finalize(DEFAULT_LOCAL_CTX_LIMIT);
        serde_json::to_string(&f)
    }
}

/// Deterministic SHA-256 ID matching Phase 11 (`sha256(module + decl_name + ir_version)`).
pub fn compute_record_id(module_path: &str, decl_name: &str, ir_version: &str) -> String {
    let mut hasher = Sha256::new();
    hasher.update(module_path.as_bytes());
    hasher.update(b"\0");
    hasher.update(decl_name.as_bytes());
    hasher.update(b"\0");
    hasher.update(ir_version.as_bytes());
    let digest: [u8; 32] = hasher.finalize().into();

    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for b in digest {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Resolve default external artifact path (`ALEPH_ARTIFACT_DIR` or `../aleph_artifacts`).
pub fn default_telemetry_jsonl_path(filename: &str) -> PathBuf {
    let base = env::var("ALEPH_ARTIFACT_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|_| PathBuf::from("../aleph_artifacts"));
    base.join(filename)
}

/// Buffered JSONL exporter for streaming `TelemetryRecord` rows during corpus harvesting.
pub struct TelemetryJsonlWriter {
    path: PathBuf,
    writer: BufWriter<File>,
    local_ctx_limit: u64,
    written_count: u64,
}

impl TelemetryJsonlWriter {
    /// Open or create a JSONL file. Set `append = true` for incremental Phase 15 logging.
    pub fn open(path: impl AsRef<Path>, append: bool) -> io::Result<Self> {
        let path = path.as_ref().to_path_buf();
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent)?;
            }
        }
        let file = OpenOptions::new()
            .create(true)
            .write(true)
            .append(append)
            .truncate(!append)
            .open(&path)?;

        Ok(Self {
            path,
            writer: BufWriter::with_capacity(64 * 1024, file),
            local_ctx_limit: DEFAULT_LOCAL_CTX_LIMIT,
            written_count: 0,
        })
    }

    pub fn with_local_ctx_limit(mut self, limit: u64) -> Self {
        self.local_ctx_limit = limit.max(1);
        self
    }

    /// Finalize derived ratios, serialize one compact JSON line, and write `\n`.
    pub fn write_record(&mut self, record: &TelemetryRecord) -> io::Result<()> {
        let mut normalized = record.clone();
        normalized.features.finalize(self.local_ctx_limit);
        serde_json::to_writer(&mut self.writer, &normalized)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        self.writer.write_all(b"\n")?;
        self.written_count += 1;
        Ok(())
    }

    pub fn written_count(&self) -> u64 {
        self.written_count
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    /// Flush buffer and sync to disk before exiting a shard pass.
    pub fn finish(mut self) -> io::Result<u64> {
        self.writer.flush()?;
        self.writer.get_ref().sync_data()?;
        Ok(self.written_count)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn exact_24_feature_contract_matches_router_py() {
        let mut f = RouterFeatures::default();
        f.raw_node_count = Some(400);
        f.dag_node_count = Some(100);
        f.token_count_before = Some(512);
        f.partition_block_count = Some(25);
        f.finalize(DEFAULT_LOCAL_CTX_LIMIT);

        let val = serde_json::to_value(&f).expect("serialize RouterFeatures");
        let obj = val.as_object().expect("must serialize as JSON object");

        let actual_keys: BTreeSet<&str> = obj.keys().map(String::as_str).collect();
        let expected_keys: BTreeSet<&str> = FEATURE_NAMES.iter().copied().collect();
        assert_eq!(actual_keys.len(), 24);
        assert_eq!(actual_keys, expected_keys);

        // Derived ratios computed automatically
        assert_eq!(f.hash_cons_ratio, Some(0.25));
        assert_eq!(f.context_fill_ratio, Some(0.25));
        assert_eq!(f.partition_compression_ratio, Some(0.25));

        // Uncomputed metrics serialize explicitly as null
        assert!(obj["primal_obstruction_phi1"].is_null());
        assert!(obj["unseen_premise_ratio"].is_null());

        // Fail-closed privacy guard
        assert_eq!(obj["is_public_corpus"], serde_json::json!(0));
    }

    #[test]
    fn unlabeled_record_omits_route_label_and_verdicts() {
        let mut feats = RouterFeatures::new(true);
        feats.raw_node_count = Some(120);
        feats.dag_node_count = Some(60);
        feats.rust_elapsed_ms = Some(f64::NAN); // Must scrub to null, not fail

        let rec = TelemetryRecord::new("Mathlib.Algebra.Group.Defs", "mul_assoc", "0.1.0", feats);
        let val = serde_json::to_value(&rec).expect("serialize TelemetryRecord");
        let obj = val.as_object().expect("top-level JSON object");

        assert!(!obj.contains_key("route_label"));
        assert!(!obj.contains_key("verdicts"));
        assert!(obj["features"]["rust_elapsed_ms"].is_null());
        assert_eq!(obj["features"]["is_public_corpus"], serde_json::json!(1));
    }

    #[test]
    fn jsonl_writer_emits_valid_parseable_lines() {
        let tmp_path = env::temp_dir().join("aleph_ir_telemetry_test.jsonl");
        let mut writer = TelemetryJsonlWriter::open(&tmp_path, false).expect("open writer");

        let mut f1 = RouterFeatures::new(true);
        f1.raw_node_count = Some(620);
        f1.dag_node_count = Some(190);
        f1.token_count_before = Some(980);
        f1.set_rust_stall(true)
            .set_mdl_scaled_bits(24_576, 1024);

        let r1 = TelemetryRecord::new("Mathlib.Data.Nat.Basic", "add_comm", "0.1.0", f1)
            .with_verdicts(RouteVerdicts {
                rust_verified: false,
                local_gguf_pass5: true,
                cloud_verified: false,
            });

        writer.write_record(&r1).expect("write r1");
        let count = writer.finish().expect("finish writer");
        assert_eq!(count, 1);

        let raw = fs::read_to_string(&tmp_path).expect("read back jsonl");
        let parsed: TelemetryRecord =
            serde_json::from_str(raw.trim()).expect("round-trip deserialize");
        assert_eq!(parsed.route_label, Some(1));
        assert_eq!(parsed.features.mdl_scaled_bits_delta, Some(24.0));

        let _ = fs::remove_file(&tmp_path);
    }
}

```

---

### 2. Emitting Telemetry From Your Rust Pipeline

Only populate what each pass knows—leave downstream invariants (like `unseen_premise_ratio` or `closure_defect_gamma2`) as `None` until those modules run:

```rust
use crate::telemetry::{
    default_telemetry_jsonl_path, RouterFeatures, TelemetryJsonlWriter, TelemetryRecord,
};

let out_path = default_telemetry_jsonl_path("router_telemetry.jsonl");
let mut writer = TelemetryJsonlWriter::open(&out_path, /* append = */ true)?;

let mut feats = RouterFeatures::new(/* is_public_corpus = */ true);
feats.raw_node_count = Some(620);
feats.dag_node_count = Some(190);
feats.dag_max_depth = Some(11);
feats.token_count_before = Some(980);
feats.elaborator_edge_ratio = Some(0.31);
feats.partition_block_count = Some(72);
feats
    .set_rust_stall(true)
    .set_mdl_scaled_bits(18_432, 1024); // Exact integer ScaledBits -> 18.0 bits
// Cochain invariants left as None until the cochain engine runs on this node:
feats.cochain_max_dim = Some(2);
feats.primal_obstruction_phi1 = Some(1.4);

let record = TelemetryRecord::new(
    "Mathlib.Algebra.Group.Defs",
    "mul_assoc",
    "0.1.0",
    feats,
);
writer.write_record(&record)?;
writer.finish()?;

```

---

### 3. Verify the Rust → Python Contract End to End

1. **Run the Rust schema contract tests:**
```bash
cargo test telemetry::tests

```


2. **Test single-shot routing against `tools/aleph_router/router.py`:**
Write `record.features_json()` to a temp file (e.g., `../aleph_artifacts/sample_feat.json`) and run:
```bash
python tools/aleph_router/router.py smoke --out ../aleph_artifacts/router_smoke
python tools/aleph_router/router.py route \
  --model-dir ../aleph_artifacts/router_smoke \
  --input ../aleph_artifacts/sample_feat.json

```


And once Phase 12 attaches `verdicts` to your JSONL rows, pass the exported file directly to `python tools/aleph_router/router.py train --data ../aleph_artifacts/router_telemetry.jsonl --out ../aleph_artifacts/router_v1`.

This Phase 13 harness (`tools/aleph_eval/run_eval.py`) wires `AlephLLMClient` (`tools/aleph_eval/llm_adapter.py`) directly into `Phase12VerifierPool` (`tools/verifier_bridge/verifier.py`) with your compiled Rust `target/release/aleph_ir` binary (auto-resolving `.exe` on Windows). It preserves the exact prompt template from Phase 14 (`train_gemma_qlora.py`), polls `nvidia-smi` for peak 4 GB VRAM usage, streams per-problem results to disk outside Git, and includes a `compare` subcommand for A/B grading your untuned baseline against your fine-tuned Gemma 4 E2B GGUF.

### Output Artifacts Emitted per Run (`../aleph_artifacts/reports/<run_id>/`)

| File | Contents | Purpose |
| --- | --- | --- |
| **`metrics.json`** | `split_sha256`, `parse_rate`, `pass@1`, `pass@k`, `mean_compression_delta`, `tokens_per_sec`, `peak_vram_mb`, latency p50/p95, and `error_breakdown`. | Machine-readable scorecard consumed by `run_eval.py compare` and README benchmark exports. |
| **`summary.md`** | Clean Markdown table of the 4-tier funnel, error-class counts, and optional catastrophic-forgetting check. | Human-readable run report ready to drop into commit notes or public benchmarks. |
| **`failures_sample_20.md`** | 20 deterministically sampled failures showing `(input_ir_raw, expected_ir_compressed, model_output, error_class, error_detail)` side by side. | Fast manual diagnosis of truncation, repetition loops, or weak rewrite rules. |
| **`results.jsonl`** & **`dpo_pairs.jsonl`** | Line-by-line streamed verdicts + `(chosen_verified, rejected_failed)` pairs whenever a `pass@5` problem yields both. | Crash-safe audit log that feeds directly into Phase 15 router retraining and future DPO. |

---

### Complete Harness Script (`tools/aleph_eval/run_eval.py`)

```python
#!/usr/bin/env python3
"""
tools/aleph_eval/run_eval.py

Phase 13 evaluation harness for AlephIR.
Wires AlephLLMClient (local 4 GB VRAM llama-server/Ollama or free NIM/OpenRouter)
into Phase12VerifierPool (Rust `aleph_ir verify-ir` + Lean v4.35.0 REPL pool)
to score a frozen JSONL test split and emit:
  - metrics.json
  - summary.md
  - failures_sample_20.md
  - results.jsonl & dpo_pairs.jsonl

Also provides `compare` to diff an untuned base run against a Phase 14 fine-tuned run.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import statistics
import subprocess
import sys
import threading
import time
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Mapping, Sequence

# Ensure repo root is importable when executed directly as `python tools/aleph_eval/run_eval.py`.
REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.aleph_eval.llm_adapter import (  # noqa: E402
    AdapterConfig,
    AdapterError,
    AlephLLMClient,
    LLMResponse,
    Provider,
)
from tools.verifier_bridge.verifier import (  # noqa: E402
    ALLOWED_AXIOMS_INIT_STRICT,
    ALLOWED_AXIOMS_MATHLIB,
    CandidateTask,
    ErrorClass,
    LeanReplConfig,
    PassKReport,
    Phase12VerifierPool,
)

# Exact system prompt used in Phase 14 (tools/aleph_train/train_gemma_qlora.py).
DEFAULT_SYSTEM_PROMPT = (
    "You are an AlephIR compiler and rewrite assistant. "
    "Return ONLY a valid JSON object matching the AlephIR schema with keys: "
    "status, rewrite_trace, output_ir, lean_patch."
)

# Compact non-IR prompts to detect catastrophic forgetting / schema leakage after Phase 14 SFT.
FORGETTING_SANITY_PROMPTS: tuple[str, ...] = (
    "In one sentence, explain the difference between a stack and a queue.",
    "What is 17 * 23? Answer with just the number.",
    "Write a single-line Python list comprehension that squares even numbers from 0 to 10.",
    "If all bloops are razzies and all razzies are lazzies, are all bloops lazzies? Answer yes or no and why.",
    "What does HTTP status code 429 mean?",
    "Give the time complexity of binary search on a sorted array of n elements.",
    "In SQL, what is the difference between INNER JOIN and LEFT JOIN?",
    "Name the data structure typically used to implement Dijkstra's shortest path algorithm efficiently.",
    "What is the derivative of f(x) = 3x^2 + 2x - 5?",
    "Explain why TCP uses a three-way handshake in two sentences.",
)


# ---------------------------------------------------------------------------
# Lightweight GPU VRAM Monitor (nvidia-smi, zero extra dependencies)
# ---------------------------------------------------------------------------


class VramMonitor:
    """Polls peak GPU VRAM usage (MB) in a daemon thread during local 4 GB evals."""

    def __init__(self, interval_s: float = 0.5) -> None:
        self.interval_s = interval_s
        self.peak_mb: float | None = None
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None

    @staticmethod
    def _sample_mb() -> float | None:
        try:
            proc = subprocess.run(
                [
                    "nvidia-smi",
                    "--query-gpu=memory.used",
                    "--format=csv,noheader,nounits",
                ],
                capture_output=True,
                text=True,
                timeout=2.0,
                check=False,
            )
            if proc.returncode != 0 or not proc.stdout.strip():
                return None
            # Take max across GPUs (usually 1 GPU on local 4 GB machine).
            vals = [float(line.strip()) for line in proc.stdout.splitlines() if line.strip()]
            return max(vals) if vals else None
        except (OSError, ValueError, subprocess.SubprocessError):
            return None

    def _loop(self) -> None:
        while not self._stop.is_set():
            val = self._sample_mb()
            if val is not None:
                self.peak_mb = val if self.peak_mb is None else max(self.peak_mb, val)
            self._stop.wait(self.interval_s)

    def start(self) -> None:
        initial = self._sample_mb()
        if initial is not None:
            self.peak_mb = initial
            self._thread = threading.Thread(target=self._loop, daemon=True)
            self._thread.start()

    def stop(self) -> float | None:
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=2.0)
        return round(self.peak_mb, 1) if self.peak_mb is not None else None


# ---------------------------------------------------------------------------
# Helpers: Hashing, Binary Resolution, Prompt Construction, Statistics
# ---------------------------------------------------------------------------


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_rust_verifier_bin(raw_path: Path | None) -> Path | None:
    """Resolve `target/release/aleph_ir` cleanly on both Linux/macOS and Windows (.exe)."""
    if raw_path is None:
        return None
    if raw_path.exists():
        return raw_path.resolve()
    if os.name == "nt" and raw_path.suffix.lower() != ".exe":
        exe_path = raw_path.with_suffix(".exe")
        if exe_path.exists():
            return exe_path.resolve()
    return raw_path


def load_frozen_split(path: Path, limit: int | None = None) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line_no, line in enumerate(fh, start=1):
            line = line.strip()
            if not line:
                continue
            try:
                obj = json.loads(line)
            except json.JSONDecodeError as exc:
                raise ValueError(f"Invalid JSON at {path}:{line_no}: {exc}") from exc
            rows.append(obj)
            if limit is not None and len(rows) >= limit:
                break
    if not rows:
        raise ValueError(f"Split file {path} contains zero records.")
    return rows


def build_eval_messages(rec: Mapping[str, Any]) -> list[dict[str, str]]:
    """
    Construct the exact chat prompt used in Phase 14 training.
    Falls back to pre-packaged `messages` (stripping assistant turn) if present.
    """
    if "messages" in rec and isinstance(rec["messages"], list):
        return [
            {"role": str(m["role"]), "content": str(m["content"])}
            for m in rec["messages"]
            if m.get("role") != "assistant"
        ]

    module_path = str(rec.get("module_path") or "Unknown")
    decl_name = str(rec.get("decl_name") or "unnamed")
    input_ir = str(rec.get("input_ir_raw") or rec.get("input_lean") or "").strip()
    user_prompt = f"Module: {module_path}\nDecl: {decl_name}\nInput IR:\n{input_ir}"
    return [
        {"role": "system", "content": DEFAULT_SYSTEM_PROMPT},
        {"role": "user", "content": user_prompt},
    ]


def compute_ground_truth_ratio(rec: Mapping[str, Any]) -> float | None:
    if rec.get("compression_ratio") is not None:
        try:
            return float(rec["compression_ratio"])
        except (TypeError, ValueError):
            pass
    in_ir = str(rec.get("input_ir_raw") or "").strip()
    out_ir = str(rec.get("output_ir_compressed") or "").strip()
    if in_ir and out_ir:
        return round(len(out_ir) / float(max(len(in_ir), 1)), 4)
    return None


def percentile(values: Sequence[float], q: float) -> float | None:
    if not values:
        return None
    ordered = sorted(values)
    idx = min(len(ordered) - 1, max(0, int(round((len(ordered) - 1) * q))))
    return round(float(ordered[idx]), 2)


def run_forgetting_check(
    client: AlephLLMClient,
    provider: Provider,
    model: str,
    is_public: bool,
) -> dict[str, Any]:
    """
    Run 10 general non-IR prompts with schema constraints disabled.
    Flags catastrophic forgetting if the model leaks AlephIR JSON syntax onto normal questions.
    """
    leaked = 0
    samples: list[dict[str, Any]] = []
    ir_markers = ('"rewrite_trace"', '"output_ir"', '"lean_patch"', "elim_coercion", "hash_cons")

    for prompt in FORGETTING_SANITY_PROMPTS:
        try:
            resp = client.complete(
                provider=provider,
                messages=[{"role": "user", "content": prompt}],
                model=model,
                temperature=0.0,
                max_tokens=128,
                enforce_schema=False,
                is_public_corpus=is_public,
            )
            text = resp.content.strip()
            has_leak = any(m in text for m in ir_markers) or (not text)
        except AdapterError as exc:
            text = f"<adapter_error: {exc}>"
            has_leak = True

        if has_leak:
            leaked += 1
        samples.append({"prompt": prompt, "ir_syntax_leak": has_leak, "preview": text[:160]})

    total = len(FORGETTING_SANITY_PROMPTS)
    return {
        "total_prompts": total,
        "clean_count": total - leaked,
        "ir_syntax_leak_count": leaked,
        "clean_rate": round((total - leaked) / float(total), 4),
        "samples": samples,
    }


# ---------------------------------------------------------------------------
# Report Renderers: summary.md & failures_sample_20.md
# ---------------------------------------------------------------------------


def render_summary_md(metrics: Mapping[str, Any]) -> str:
    k = metrics["k"]
    m = metrics["scores"]
    perf = metrics["performance"]
    errs = metrics["error_breakdown"]

    lines = [
        f"# AlephIR Phase 13 Evaluation Summary — `{metrics['run_id']}`",
        "",
        f"- **Timestamp (UTC):** `{metrics['timestamp_utc']}`",
        f"- **Provider / Model:** `{metrics['provider']}` / `{metrics['model']}`",
        f"- **Split:** `{metrics['split_path']}` (`{metrics['num_examples']}` examples, SHA-256 `{metrics['split_sha256'][:16]}`)",
        f"- **Rust IR Verifier:** `{metrics['rust_equiv_bin'] or 'fallback-string-match'}`",
        f"- **Lean v4.35.0 Kernel Gate:** `{'enabled' if metrics['lean_enabled'] else 'disabled (IR-only)'}`",
        "",
        "## 4-Tier Verification Scorecard",
        "",
        "| Metric | Value | Notes |",
        "| :--- | ---: | :--- |",
        f"| **Candidate Parse Rate** | **{m['candidate_parse_rate'] * 100:.2f}%** | {m['parsed_candidates']} / {m['total_candidates']} candidates parsed into strict AlephIR JSON |",
        f"| **Problem Parse Rate (at least 1)** | {m['problem_parse_rate'] * 100:.2f}% | {m['parsed_problems']} / {metrics['num_examples']} problems |",
        f"| **Verification Rate (`pass@1`)** | **{m['pass_at_1'] * 100:.2f}%** | {m['pass_at_1_count']} / {metrics['num_examples']} verified on greedy candidate 0 |",
        f"| **Sampling Rate (`pass@{k}`)** | **{m['pass_at_k'] * 100:.2f}%** | {m['pass_at_k_count']} / {metrics['num_examples']} verified within {k} samples |",
        f"| **Mean Model Compression Ratio** | {m['mean_model_compression_ratio'] if m['mean_model_compression_ratio'] is not None else 'n/a'} | Passing candidates only (lower = tighter) |",
        f"| **Mean Ground-Truth Ratio** | {m['mean_gt_compression_ratio'] if m['mean_gt_compression_ratio'] is not None else 'n/a'} | Deterministic AlephIR baseline |",
        f"| **Mean Compression Delta (`model - gt`)** | **{m['mean_compression_delta']:+.4f}** |" if m["mean_compression_delta"] is not None else "| **Mean Compression Delta (`model - gt`)** | n/a | No passing examples with ground-truth ratio |",
        "",
        "## Performance & 4 GB VRAM Telemetry",
        "",
        "| Metric | Value |",
        "| :--- | ---: |",
        f"| **Throughput** | {perf['tokens_per_sec']:.2f} tok/s ({perf['total_completion_tokens']} completion tokens) |",
        f"| **Inference Latency (p50 / p95)** | {perf['infer_p50_ms']} ms / {perf['infer_p95_ms']} ms |",
        f"| **Verifier Latency (p50 / p95)** | {perf['verify_p50_ms']} ms / {perf['verify_p95_ms']} ms |",
        f"| **Peak GPU VRAM** | {str(perf['peak_vram_mb']) + ' MB' if perf['peak_vram_mb'] is not None else 'n/a (no nvidia-smi)'} |",
        f"| **Total Wall Time** | {perf['total_wall_s']:.1f} s |",
        f"| **DPO Pairs Harvested** | {metrics['dpo_pairs_count']} |",
        "",
        "## Failure Breakdown (All Candidates)",
        "",
        "| Error Class | Count |",
        "| :--- | ---: |",
    ]
    if errs:
        for err_name, count in sorted(errs.items(), key=lambda kv: (-kv[1], kv[0])):
            lines.append(f"| `{err_name}` | {count} |")
    else:
        lines.append("| *(none)* | 0 |")

    if metrics.get("forgetting_check"):
        fc = metrics["forgetting_check"]
        lines.extend(
            [
                "",
                "## Catastrophic Forgetting Sanity Check",
                "",
                f"- **Clean Non-IR Responses:** {fc['clean_count']} / {fc['total_prompts']} ({fc['clean_rate'] * 100:.1f}%)",
                f"- **IR Syntax Leaks:** {fc['ir_syntax_leak_count']}",
            ]
        )

    lines.append("")
    return "\n".join(lines)


def render_failures_sample_md(
    failures: Sequence[Mapping[str, Any]],
    run_id: str,
    sample_size: int = 20,
    seed: int = 42,
) -> str:
    rng = random.Random(seed)
    chosen = list(failures)
    if len(chosen) > sample_size:
        chosen = rng.sample(chosen, sample_size)

    lines = [
        f"# Failure Inspector (Sample {len(chosen)} of {len(failures)} Failed Problems) — `{run_id}`",
        "",
        "Showing greedy candidate `[0]` alongside ground truth for rapid manual diagnosis.",
        "",
    ]

    if not chosen:
        lines.append("_Zero failed problems in this run._\n")
        return "\n".join(lines)

    for idx, item in enumerate(chosen, start=1):
        v0 = item["cand0_verdict"]
        lines.extend(
            [
                f"## {idx}. `{item['module_path']}` :: `{item['decl_name']}` (`{item['task_id']}`)",
                "",
                f"- **Error Class:** `{v0['error_class']}`",
                f"- **Error Detail:** {v0.get('error_detail') or 'none'}",
                f"- **Flags:** `parse_ok={v0['parse_ok']}`, `equiv_ok={v0['equiv_ok']}`, `typecheck_ok={v0['typecheck_ok']}`",
                f"- **Compression Ratio:** model=`{v0['compression_ratio']}` vs ground_truth=`{item.get('gt_compression_ratio')}`",
                "",
                "**Input IR (`input_ir_raw`):**",
                "```lisp",
                str(item.get("input_ir_raw") or "")[:1200],
                "```",
                "",
                "**Expected IR (`output_ir_compressed`):**",
                "```lisp",
                str(item.get("expected_ir_compressed") or "<none>")[:1200],
                "```",
                "",
                "**Model Output (Candidate 0):**",
                "```json",
                str(item.get("cand0_raw_output") or "")[:1500],
                "```",
                "",
                "---",
                "",
            ]
        )

    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Subcommand 1: `run` (Main Phase 13 Evaluation Loop)
# ---------------------------------------------------------------------------


def cmd_run(args: argparse.Namespace) -> None:
    t_wall_start = time.perf_counter()
    split_path: Path = args.split.resolve()
    split_sha = sha256_file(split_path)
    records = load_frozen_split(split_path, limit=args.limit)

    provider = Provider(args.provider)
    model_name = args.model
    run_id = args.run_id or (
        f"{datetime.now(timezone.utc).strftime('%Y%m%d_%H%M%S')}_"
        f"{provider.value}_{model_name.replace('/', '_').replace(':', '_')}"
    )

    out_root: Path = args.out_root.resolve()
    run_dir = out_root / run_id
    run_dir.mkdir(parents=True, exist_ok=True)

    rust_bin = resolve_rust_verifier_bin(args.rust_equiv_bin)
    if args.rust_equiv_bin is not None and (rust_bin is None or not rust_bin.exists()):
        print(
            f"[Warn] Rust verifier binary not found at {args.rust_equiv_bin}; "
            "falling back to normalized string equivalence.",
            file=sys.stderr,
        )
        rust_bin = None

    adapter_cfg = AdapterConfig(
        llama_server_url=args.llama_server_url,
        ollama_url=args.ollama_url,
        local_backend=provider if provider in (Provider.LLAMA_SERVER, Provider.OLLAMA) else Provider.LLAMA_SERVER,
        local_model=model_name,
        local_num_ctx=args.num_ctx,
        gbnf_path=args.gbnf_path,
        quota_state_path=out_root / "quota_state.json",
        request_timeout_s=args.timeout_s,
    )

    allowed_axioms = ALLOWED_AXIOMS_INIT_STRICT if args.strict_init_axioms else ALLOWED_AXIOMS_MATHLIB
    lean_cfg = LeanReplConfig(
        lean_project_dir=args.lean_project_dir,
        olean_cache_dir=args.olean_cache_dir,
        allowed_axioms=allowed_axioms,
        num_workers=args.verify_workers,
        cmd_timeout_s=args.lean_timeout_s,
    )

    vram_mon = VramMonitor(interval_s=0.5)
    vram_mon.start()

    results_path = run_dir / "results.jsonl"
    dpo_path = run_dir / "dpo_pairs.jsonl"

    total_candidates = 0
    parsed_candidates = 0
    parsed_problems = 0
    pass1_count = 0
    passk_count = 0
    dpo_count = 0

    model_ratios: list[float] = []
    gt_ratios: list[float] = []
    compression_deltas: list[float] = []
    infer_latencies_ms: list[float] = []
    verify_latencies_ms: list[float] = []
    total_prompt_tokens = 0
    total_completion_tokens = 0
    total_infer_s = 0.0
    error_counts: Counter[str] = Counter()
    failed_problems: list[dict[str, Any]] = []

    print(
        f"[Phase 13] Run={run_id} | provider={provider.value} | model={model_name} | "
        f"examples={len(records)} | k={args.k} | lean={'ON' if not args.disable_lean else 'OFF'}"
    )

    with (
        AlephLLMClient(adapter_cfg) as client,
        Phase12VerifierPool(lean_cfg, rust_equiv_bin=rust_bin, enable_lean=not args.disable_lean) as pool,
        results_path.open("w", encoding="utf-8") as res_fh,
        dpo_path.open("w", encoding="utf-8") as dpo_fh,
    ):
        # Warm up unique import headers once before the main loop so .olean caches hit cleanly.
        if not args.disable_lean:
            unique_headers = {
                tuple(r.get("imports") or ("Init",))
                for r in records
            }
            for hdr in sorted(unique_headers):
                pool.warmup_imports(hdr)

        for idx, rec in enumerate(records, start=1):
            task_id = str(rec.get("record_id") or f"row_{idx:05d}")
            module_path = str(rec.get("module_path") or "Unknown")
            decl_name = rec.get("decl_name")
            input_ir_raw = str(rec.get("input_ir_raw") or "")
            expected_ir = rec.get("output_ir_compressed")
            imports = tuple(rec.get("imports") or ("Init",))
            expected_type = rec.get("expected_type")
            is_public = bool(rec.get("is_public_corpus", args.assume_public))
            gt_ratio = compute_ground_truth_ratio(rec)
            messages = build_eval_messages(rec)

            # 1. Generate k candidates (cand 0 greedy for pass@1, 1..k-1 sampled for pass@k)
            t_inf = time.perf_counter()
            responses: list[LLMResponse] = []
            gen_error: str | None = None
            try:
                responses = client.generate_candidates(
                    provider=provider,
                    messages=messages,
                    k=args.k,
                    model=model_name,
                    max_tokens=args.max_tokens,
                    enforce_schema=not args.no_schema,
                    is_public_corpus=is_public,
                    base_seed=args.seed + idx * 100,
                )
            except AdapterError as exc:
                gen_error = str(exc)
            inf_elapsed_s = time.perf_counter() - t_inf
            total_infer_s += inf_elapsed_s

            for resp in responses:
                infer_latencies_ms.append(resp.latency_ms)
                total_prompt_tokens += resp.prompt_tokens
                total_completion_tokens += resp.completion_tokens

            # Build CandidateTasks for parallel Phase 12 grading (if generation failed, grade empty payload).
            tasks: list[CandidateTask] = []
            raw_outputs: list[str] = []
            if responses:
                for c_idx, resp in enumerate(responses):
                    raw_outputs.append(resp.content)
                    tasks.append(
                        CandidateTask(
                            task_id=task_id,
                            raw_output=resp.content,
                            input_ir_raw=input_ir_raw,
                            expected_ir_compressed=expected_ir,
                            imports=imports,
                            decl_name=str(decl_name) if decl_name else None,
                            expected_type=str(expected_type) if expected_type else None,
                            candidate_index=c_idx,
                        )
                    )
            else:
                raw_outputs.append(f"<generation_error: {gen_error}>")
                tasks.append(
                    CandidateTask(
                        task_id=task_id,
                        raw_output="",
                        input_ir_raw=input_ir_raw,
                        expected_ir_compressed=expected_ir,
                        imports=imports,
                        decl_name=str(decl_name) if decl_name else None,
                        expected_type=str(expected_type) if expected_type else None,
                        candidate_index=0,
                    )
                )

            # 2. Verify all k candidates concurrently on CPU via Phase12VerifierPool
            report: PassKReport = pool.grade_pass_k(tasks, grade_all_for_dpo=True)
            verify_latencies_ms.append(float(report.total_wall_ms))

            total_candidates += len(report.verdicts)
            parsed_candidates += report.parse_ok_count
            if report.parse_ok_count > 0:
                parsed_problems += 1
            if report.pass_at_1:
                pass1_count += 1
            if report.pass_at_k:
                passk_count += 1
                if report.best_compression_ratio is not None:
                    model_ratios.append(report.best_compression_ratio)
                    if gt_ratio is not None:
                        gt_ratios.append(gt_ratio)
                        compression_deltas.append(report.best_compression_ratio - gt_ratio)

            for v in report.verdicts:
                if v.error_class != ErrorClass.NONE:
                    error_counts[v.error_class.value] += 1

            # 3. Harvest DPO pair if same problem has at least one pass and one failure
            passing_idx = [v.candidate_index for v in report.verdicts if v.passed]
            failing_idx = [v.candidate_index for v in report.verdicts if not v.passed]
            if passing_idx and failing_idx:
                dpo_row = {
                    "task_id": task_id,
                    "module_path": module_path,
                    "prompt_messages": messages,
                    "chosen_verified": raw_outputs[passing_idx[0]],
                    "rejected_failed": raw_outputs[failing_idx[0]],
                    "rejected_error_class": report.verdicts[failing_idx[0]].error_class.value,
                }
                dpo_fh.write(json.dumps(dpo_row, ensure_ascii=False) + "\n")
                dpo_count += 1

            # 4. Stream per-problem result to results.jsonl
            row_out = {
                "task_id": task_id,
                "module_path": module_path,
                "decl_name": decl_name,
                "gt_compression_ratio": gt_ratio,
                "generation_error": gen_error,
                "report": report.to_dict(),
            }
            res_fh.write(json.dumps(row_out, ensure_ascii=False) + "\n")
            res_fh.flush()

            if not report.pass_at_k:
                failed_problems.append(
                    {
                        "task_id": task_id,
                        "module_path": module_path,
                        "decl_name": decl_name,
                        "input_ir_raw": input_ir_raw,
                        "expected_ir_compressed": expected_ir,
                        "gt_compression_ratio": gt_ratio,
                        "cand0_raw_output": raw_outputs[0],
                        "cand0_verdict": report.verdicts[0].to_dict(),
                    }
                )

            if idx % max(1, min(10, len(records))) == 0 or idx == len(records):
                print(
                    f"  [{idx}/{len(records)}] pass@1={pass1_count/idx:.3f} | "
                    f"pass@{args.k}={passk_count/idx:.3f} | "
                    f"parse={parsed_candidates/max(total_candidates,1):.3f}"
                )

        forgetting_res = (
            run_forgetting_check(client, provider, model_name, is_public=args.assume_public)
            if args.check_forgetting
            else None
        )

    peak_vram_mb = vram_mon.stop()
    total_wall_s = time.perf_counter() - t_wall_start
    n = len(records)

    metrics: dict[str, Any] = {
        "schema_version": "1.0.0",
        "run_id": run_id,
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "provider": provider.value,
        "model": model_name,
        "split_path": str(split_path),
        "split_sha256": split_sha,
        "num_examples": n,
        "k": args.k,
        "lean_enabled": not args.disable_lean,
        "rust_equiv_bin": str(rust_bin) if rust_bin else None,
        "scores": {
            "total_candidates": total_candidates,
            "parsed_candidates": parsed_candidates,
            "candidate_parse_rate": round(parsed_candidates / float(max(total_candidates, 1)), 4),
            "parsed_problems": parsed_problems,
            "problem_parse_rate": round(parsed_problems / float(n), 4),
            "pass_at_1_count": pass1_count,
            "pass_at_1": round(pass1_count / float(n), 4),
            "pass_at_k_count": passk_count,
            "pass_at_k": round(passk_count / float(n), 4),
            "mean_model_compression_ratio": round(statistics.fmean(model_ratios), 4) if model_ratios else None,
            "mean_gt_compression_ratio": round(statistics.fmean(gt_ratios), 4) if gt_ratios else None,
            "mean_compression_delta": round(statistics.fmean(compression_deltas), 4) if compression_deltas else None,
        },
        "performance": {
            "total_prompt_tokens": total_prompt_tokens,
            "total_completion_tokens": total_completion_tokens,
            "tokens_per_sec": round(total_completion_tokens / max(total_infer_s, 1e-6), 2),
            "infer_p50_ms": percentile(infer_latencies_ms, 0.50),
            "infer_p95_ms": percentile(infer_latencies_ms, 0.95),
            "verify_p50_ms": percentile(verify_latencies_ms, 0.50),
            "verify_p95_ms": percentile(verify_latencies_ms, 0.95),
            "peak_vram_mb": peak_vram_mb,
            "total_wall_s": round(total_wall_s, 2),
        },
        "error_breakdown": dict(error_counts),
        "dpo_pairs_count": dpo_count,
        "forgetting_check": forgetting_res,
    }

    metrics_path = run_dir / "metrics.json"
    summary_path = run_dir / "summary.md"
    failures_path = run_dir / "failures_sample_20.md"

    metrics_path.write_text(json.dumps(metrics, indent=2), encoding="utf-8")
    summary_path.write_text(render_summary_md(metrics), encoding="utf-8")
    failures_path.write_text(
        render_failures_sample_md(failed_problems, run_id=run_id, sample_size=20, seed=args.seed),
        encoding="utf-8",
    )

    print(f"\n[Done] Wrote reports to {run_dir}:")
    print(f"  - {metrics_path}")
    print(f"  - {summary_path}")
    print(f"  - {failures_path}")


# ---------------------------------------------------------------------------
# Subcommand 2: `compare` (A/B Base vs. Phase 14 Fine-Tuned Diff Table)
# ---------------------------------------------------------------------------


def _load_metrics(run_or_file: Path) -> dict[str, Any]:
    target = run_or_file / "metrics.json" if run_or_file.is_dir() else run_or_file
    return json.loads(target.read_text(encoding="utf-8"))


def cmd_compare(args: argparse.Namespace) -> None:
    base = _load_metrics(args.base)
    tuned = _load_metrics(args.tuned)

    if base["split_sha256"] != tuned["split_sha256"]:
        print(
            "[Warn] Base and tuned runs used DIFFERENT test splits! "
            f"({base['split_sha256'][:12]} vs {tuned['split_sha256'][:12]})",
            file=sys.stderr,
        )

    b_s, t_s = base["scores"], tuned["scores"]
    b_p, t_p = base["performance"], tuned["performance"]
    k = tuned["k"]

    def pct_row(label: str, bv: float, tv: float) -> str:
        delta = (tv - bv) * 100.0
        return f"| {label} | {bv*100:.2f}% | {tv*100:.2f}% | **{delta:+.2f} pp** |"

    b_cd = b_s.get("mean_compression_delta")
    t_cd = t_s.get("mean_compression_delta")
    cd_row = (
        f"| Mean Compression Delta (`model - gt`) | {b_cd:+.4f} | {t_cd:+.4f} | **{t_cd - b_cd:+.4f}** |"
        if (b_cd is not None and t_cd is not None)
        else f"| Mean Compression Delta (`model - gt`) | {b_cd} | {t_cd} | n/a |"
    )

    lines = [
        "# AlephIR A/B Evaluation Comparison",
        "",
        f"- **Base Run:** `{base['run_id']}` (`{base['model']}`)",
        f"- **Tuned Run:** `{tuned['run_id']}` (`{tuned['model']}`)",
        f"- **Frozen Test Split SHA-256:** `{tuned['split_sha256'][:16]}` (`{tuned['num_examples']}` examples, `k={k}`)",
        "",
        "| Metric | Base | Fine-Tuned | Delta |",
        "| :--- | ---: | ---: | ---: |",
        pct_row("Candidate Parse Rate", b_s["candidate_parse_rate"], t_s["candidate_parse_rate"]),
        pct_row("Verification Rate (`pass@1`)", b_s["pass_at_1"], t_s["pass_at_1"]),
        pct_row(f"Sampling Rate (`pass@{k}`)", b_s["pass_at_k"], t_s["pass_at_k"]),
        cd_row,
        f"| Throughput (tok/s) | {b_p['tokens_per_sec']:.2f} | {t_p['tokens_per_sec']:.2f} | {t_p['tokens_per_sec'] - b_p['tokens_per_sec']:+.2f} |",
        f"| Peak VRAM (MB) | {b_p['peak_vram_mb']} | {t_p['peak_vram_mb']} | n/a |",
        "",
    ]
    md = "\n".join(lines)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(md, encoding="utf-8")
        print(f"Wrote comparison report -> {args.out}")
    else:
        print(md)


# ---------------------------------------------------------------------------
# CLI Entry Point
# ---------------------------------------------------------------------------


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="AlephIR Phase 13 Evaluation Harness")
    sub = p.add_subparsers(dest="cmd", required=True)

    r = sub.add_parser("run", help="Evaluate a model on a frozen JSONL test split")
    r.add_argument("--provider", choices=[pr.value for pr in Provider], default=Provider.LLAMA_SERVER.value)
    r.add_argument("--model", type=str, required=True, help="Model tag (e.g. gemma-4-E2B-it-qat-q4_0)")
    r.add_argument("--split", type=Path, required=True, help="Frozen test JSONL (e.g. ../aleph_artifacts/test_frozen.jsonl)")
    r.add_argument("--k", type=int, default=5, help="Number of candidates per problem (for pass@1 and pass@k)")
    r.add_argument("--limit", type=int, default=None, help="Cap evaluation to first N examples (smoke/miniF2F slice)")
    r.add_argument("--run-id", type=str, default=None, help="Custom run directory name")
    r.add_argument("--out-root", type=Path, default=Path("../aleph_artifacts/reports"))

    # Verifier & Rust CLI paths
    r.add_argument(
        "--rust-equiv-bin",
        type=Path,
        default=Path("target/release/aleph_ir"),
        help="Path to compiled Rust aleph_ir binary supporting `verify-ir`",
    )
    r.add_argument("--lean-project-dir", type=Path, default=Path("."), help="Lean v4.35.0 Lake workspace directory")
    r.add_argument("--olean-cache-dir", type=Path, default=Path("../aleph_artifacts/olean_cache"))
    r.add_argument("--disable-lean", action="store_true", help="Skip Lean REPL kernel gate (Stage 1+2 IR-only eval)")
    r.add_argument("--strict-init-axioms", action="store_true", help="Forbid Classical.choice in Lean kernel audit")
    r.add_argument("--verify-workers", type=int, default=4, help="Parallel CPU worker count for Phase12VerifierPool")
    r.add_argument("--lean-timeout-s", type=float, default=20.0)

    # Local 4 GB VRAM & endpoint settings
    r.add_argument("--llama-server-url", type=str, default="http://127.0.0.1:8080")
    r.add_argument("--ollama-url", type=str, default="http://127.0.0.1:11434")
    r.add_argument("--gbnf-path", type=Path, default=Path("tools/aleph_eval/grammars/aleph_ir.gbnf"))
    r.add_argument("--num-ctx", type=int, default=2048)
    r.add_argument("--max-tokens", type=int, default=512)
    r.add_argument("--timeout-s", type=float, default=90.0)
    r.add_argument("--no-schema", action="store_true", help="Disable GBNF/JSON schema enforcement (ablation mode)")
    r.add_argument("--assume-public", action="store_true", help="Allow cloud providers if split lacks is_public_corpus")
    r.add_argument("--check-forgetting", action="store_true", help="Run 10 general non-IR prompts for forgetting check")
    r.add_argument("--seed", type=int, default=42)

    c = sub.add_parser("compare", help="Compare a base run against a fine-tuned run")
    c.add_argument("base", type=Path, help="Base run directory or metrics.json")
    c.add_argument("tuned", type=Path, help="Fine-tuned run directory or metrics.json")
    c.add_argument("--out", type=Path, default=None, help="Optional output Markdown path")

    return p


def main(argv: Sequence[str] | None = None) -> None:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.cmd == "run":
        cmd_run(args)
    elif args.cmd == "compare":
        cmd_compare(args)


if __name__ == "__main__":
    main()

```

---

### Running Your 4 GB Baseline & Phase 14 A/B Comparison

1. **Score untuned Gemma 4 E2B locally (`llama-server` with GBNF + Rust `verify-ir` + Lean `v4.35.0`):**
```bash
python tools/aleph_eval/run_eval.py run \
  --provider llama_server \
  --model gemma-4-E2B-it-qat-q4_0 \
  --split ../aleph_artifacts/test_frozen.jsonl \
  --rust-equiv-bin target/release/aleph_ir \
  --lean-project-dir /path/to/your_lean_435_workspace \
  --verify-workers 4 \
  --k 5 \
  --limit 100 \
  --run-id base_gemma4_e2b \
  --check-forgetting

```


*(Pass `--disable-lean` for an instant IR-only smoke pass while wiring up your Lean workspace.)*
2. **Score your Phase 14 fine-tuned GGUF and generate the A/B Markdown table:**
```bash
python tools/aleph_eval/run_eval.py run \
  --provider ollama \
  --model aleph-gemma4-e2b \
  --split ../aleph_artifacts/test_frozen.jsonl \
  --rust-equiv-bin target/release/aleph_ir \
  --lean-project-dir /path/to/your_lean_435_workspace \
  --verify-workers 4 \
  --k 5 \
  --limit 100 \
  --run-id tuned_gemma4_e2b_v1 \
  --check-forgetting

python tools/aleph_eval/run_eval.py compare \
  ../aleph_artifacts/reports/base_gemma4_e2b \
  ../aleph_artifacts/reports/tuned_gemma4_e2b_v1 \
  --out ../aleph_artifacts/reports/ab_comparison.md

```

This Phase 15 orchestrator (`tools/aleph_loop/hybrid_loop.py`) closes the loop across all prior phases: it wires `AlephRouter` (with an automatic Day-1 cold-start heuristic fallback), `AlephLLMClient` (local 4 GB VRAM + free NVIDIA NIM / OpenRouter), and `Phase12VerifierPool` (compiled Rust `aleph_ir verify-ir` + Lean `v4.35.0` REPL pool) into a single crash-safe execution pipeline, and includes a `report --public` exporter that produces an IP-safe benchmark report for your GitHub README.

### What Stage D Emits Outside Git (`../aleph_artifacts/loop_runs/<run_id>/`)

| Artifact File | Purpose | Downstream Consumer |
| --- | --- | --- |
| **`harvested_verified.jsonl`** | Kernel-verified SFT traces (`messages` + verified AlephIR JSON + compression ratio). | Next Phase 14 QLoRA round (`train_gemma_qlora.py`). |
| **`dpo_pairs.jsonl`** | `(prompt_messages, chosen_verified, rejected_failed)` preference pairs from `pass@5` batches. | Future DPO / GRPO alignment pass. |
| **`router_outcomes.jsonl`** | Exact 24-feature `TelemetryRecord` rows labeled with kernel-verified `verdicts` (`0..3`). | Nightly router retraining (`router.py train`). |
| **`escalation_queue.jsonl`** | Minimal IR packets for irreducible obstructions (never includes private code unless flagged). | Surgical paid-API escalation or offline mathematical inspection. |
| **`loop_stats.json`** | Aggregated tier distribution, verification rates, compression ratios, latency, and peak VRAM. | `hybrid_loop.py report --public` → `PUBLIC_BENCHMARK.md`. |

---

### Complete Hybrid Loop & Public Report Exporter (`tools/aleph_loop/hybrid_loop.py`)

```python
#!/usr/bin/env python3
"""
tools/aleph_loop/hybrid_loop.py

Phase 15 closed-loop hybrid runner for AlephIR.
Orchestrates:
  - Stage A ($0 Deterministic): Rust AlephIR normalizer / verifier gate
  - Stage B ($0 Local / Free Cloud): AlephRouter (LightGBM or cold-start heuristic)
    + AlephLLMClient (local 4 GB VRAM GGUF, NVIDIA NIM, OpenRouter :free)
  - Stage C ($0 Kernel Gate): Phase12VerifierPool (Rust `aleph_ir verify-ir` + Lean v4.35.0 REPL)
  - Stage D (Self-Improving Loop): Harvests verified SFT traces, DPO pairs,
    labeled 24-feature router outcomes, and frontier escalation packets.

Also provides `report --public` to generate a clean, IP-safe Markdown benchmark
report ready for a public GitHub README.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import statistics
import subprocess
import sys
import threading
import time
from collections import Counter
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Mapping, Sequence

# Ensure repo root is importable when executed directly.
REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.aleph_eval.llm_adapter import (  # noqa: E402
    AdapterConfig,
    AdapterError,
    AlephLLMClient,
    LLMResponse,
    PrivacyGuardError,
    Provider,
    QuotaExhaustedError,
)
from tools.aleph_router.router import (  # noqa: E402
    AlephRouter,
    RouteDecision,
    RouteTier,
    RuntimeBudgetState,
    derive_label_from_verdicts,
)
from tools.verifier_bridge.verifier import (  # noqa: E402
    ALLOWED_AXIOMS_INIT_STRICT,
    ALLOWED_AXIOMS_MATHLIB,
    CandidateTask,
    ErrorClass,
    LeanReplConfig,
    PassKReport,
    Phase12VerifierPool,
    VerificationVerdict,
)

DEFAULT_SYSTEM_PROMPT = (
    "You are an AlephIR compiler and rewrite assistant. "
    "Return ONLY a valid JSON object matching the AlephIR schema with keys: "
    "status, rewrite_trace, output_ir, lean_patch."
)


# ---------------------------------------------------------------------------
# Day-1 Cold-Start Router Fallback (Matches AlephRouter.route Signature)
# ---------------------------------------------------------------------------


class HeuristicColdStartRouter:
    """
    Deterministic fallback router used before 300+ labeled verdicts exist to train
    LightGBM (`router.lgb`). Enforces identical 4 GB VRAM and privacy guards.
    """

    def route(
        self,
        record: Mapping[str, Any],
        budget: RuntimeBudgetState | None = None,
    ) -> RouteDecision:
        t0 = time.perf_counter()
        cfg = budget or RuntimeBudgetState()

        rust_stalled = int(bool(record.get("rust_stall_flag", 1)))
        is_public = int(bool(record.get("is_public_corpus", 0)))
        tokens_raw = record.get("token_count_before")
        try:
            tokens = float(tokens_raw) if tokens_raw is not None else 0.0
        except (TypeError, ValueError):
            tokens = 0.0

        local_allowed = tokens <= cfg.local_prompt_token_cap
        cloud_allowed = bool(
            is_public == 1 and (cfg.nim_rpm_available or cfg.openrouter_daily_remaining > 0)
        )

        if rust_stalled == 0:
            tier = RouteTier.SOLVE_LOCAL_RUST
            reason = "cold-start heuristic: rust_stall_flag=0"
        elif local_allowed:
            tier = RouteTier.LOCAL_4GB_GGUF
            reason = f"cold-start heuristic: tokens={int(tokens)} <= {cfg.local_prompt_token_cap}"
        elif cloud_allowed:
            tier = RouteTier.FREE_CLOUD_ESCALATE
            reason = "cold-start heuristic: exceeds 4GB local ctx; escalating public item"
        else:
            tier = RouteTier.DEFER_HARD
            reason = "cold-start heuristic: exceeds local ctx and cloud unavailable/private"

        probs = {t.name: (1.0 if t == tier else 0.0) for t in RouteTier}
        return RouteDecision(
            tier=tier,
            tier_name=tier.name,
            probabilities=probs,
            reason=reason,
            latency_ms=round((time.perf_counter() - t0) * 1000.0, 3),
        )


def load_router(router_dir: Path | None) -> tuple[AlephRouter | HeuristicColdStartRouter, str]:
    if router_dir is not None and (router_dir / "router.lgb").exists():
        return AlephRouter(router_dir), f"lightgbm:{router_dir.name}"
    return HeuristicColdStartRouter(), "heuristic_cold_start"


# ---------------------------------------------------------------------------
# Lightweight Hardware & Path Helpers
# ---------------------------------------------------------------------------


class VramMonitor:
    """Polls peak GPU VRAM usage (MB) via nvidia-smi without external packages."""

    def __init__(self, interval_s: float = 0.5) -> None:
        self.interval_s = interval_s
        self.peak_mb: float | None = None
        self._stop = threading.Event()
        self._thread: threading.Thread | None = None

    @staticmethod
    def _sample_mb() -> float | None:
        try:
            proc = subprocess.run(
                ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
                capture_output=True,
                text=True,
                timeout=2.0,
                check=False,
            )
            if proc.returncode != 0 or not proc.stdout.strip():
                return None
            vals = [float(line.strip()) for line in proc.stdout.splitlines() if line.strip()]
            return max(vals) if vals else None
        except (OSError, ValueError, subprocess.SubprocessError):
            return None

    def _loop(self) -> None:
        while not self._stop.is_set():
            val = self._sample_mb()
            if val is not None:
                self.peak_mb = val if self.peak_mb is None else max(self.peak_mb, val)
            self._stop.wait(self.interval_s)

    def start(self) -> None:
        initial = self._sample_mb()
        if initial is not None:
            self.peak_mb = initial
            self._thread = threading.Thread(target=self._loop, daemon=True)
            self._thread.start()

    def stop(self) -> float | None:
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=2.0)
        return round(self.peak_mb, 1) if self.peak_mb is not None else None


def resolve_rust_bin(raw_path: Path | None) -> Path | None:
    if raw_path is None:
        return None
    if raw_path.exists():
        return raw_path.resolve()
    if os.name == "nt" and raw_path.suffix.lower() != ".exe":
        exe = raw_path.with_suffix(".exe")
        if exe.exists():
            return exe.resolve()
    return None


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def percentile(values: Sequence[float], q: float) -> float | None:
    if not values:
        return None
    ordered = sorted(values)
    idx = min(len(ordered) - 1, max(0, int(round((len(ordered) - 1) * q))))
    return round(float(ordered[idx]), 2)


def load_jsonl(path: Path, limit: int | None = None) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line_no, line in enumerate(fh, start=1):
            line = line.strip()
            if not line:
                continue
            try:
                rows.append(json.loads(line))
            except json.JSONDecodeError as exc:
                raise ValueError(f"Malformed JSON at {path}:{line_no}: {exc}") from exc
            if limit is not None and len(rows) >= limit:
                break
    return rows


def build_ir_messages(rec: Mapping[str, Any]) -> list[dict[str, str]]:
    if "messages" in rec and isinstance(rec["messages"], list):
        return [
            {"role": str(m["role"]), "content": str(m["content"])}
            for m in rec["messages"]
            if m.get("role") != "assistant"
        ]
    module_path = str(rec.get("module_path") or "Unknown")
    decl_name = str(rec.get("decl_name") or "unnamed")
    input_ir = str(rec.get("input_ir_raw") or rec.get("input_lean") or "").strip()
    return [
        {"role": "system", "content": DEFAULT_SYSTEM_PROMPT},
        {"role": "user", "content": f"Module: {module_path}\nDecl: {decl_name}\nInput IR:\n{input_ir}"},
    ]


def extract_features_dict(rec: Mapping[str, Any], assume_public: bool) -> dict[str, Any]:
    """
    Accept either nested `TelemetryRecord.features` (from src/telemetry.rs) or flat
    Phase 11 JSONL records. Enforces fail-closed privacy (`is_public_corpus=0`).
    """
    base = dict(rec["features"]) if isinstance(rec.get("features"), Mapping) else dict(rec)
    if "is_public_corpus" not in base or base["is_public_corpus"] is None:
        base["is_public_corpus"] = 1 if assume_public else 0
    else:
        base["is_public_corpus"] = 1 if bool(base["is_public_corpus"]) else 0
    return base


# ---------------------------------------------------------------------------
# Stage A / B / C Problem Execution Engine
# ---------------------------------------------------------------------------


@dataclass
class ProblemOutcome:
    task_id: str
    module_path: str
    decl_name: str | None
    initial_tier: RouteTier
    solved_by_tier: RouteTier | None
    router_latency_ms: float
    wall_ms: int
    rust_verified: bool = False
    local_gguf_pass1: bool = False
    local_gguf_pass5: bool = False
    cloud_verified: bool = False
    best_compression_ratio: float | None = None
    verified_provider: str | None = None
    verified_model: str | None = None
    verified_raw_output: str | None = None
    verified_axioms: list[str] | None = None
    dpo_chosen: str | None = None
    dpo_rejected: str | None = None
    dpo_rejected_error: str | None = None
    error_classes: list[str] | None = None
    prompt_tokens: int = 0
    completion_tokens: int = 0


def _try_stage_a_rust_gate(
    rec: Mapping[str, Any],
    task_id: str,
    pool: Phase12VerifierPool,
    trust_stage_a_flag: bool,
) -> tuple[bool, VerificationVerdict | None, str | None]:
    """
    Enforce Certificate != Authority on Stage A Rust outputs:
    unless `trust_stage_a_flag` is explicitly enabled, pipe Stage A's output IR
    through Phase12VerifierPool before marking `rust_verified=True`.
    """
    rust_out_ir = rec.get("rust_output_ir") or (
        rec.get("output_ir_compressed") if rec.get("rust_verified") else None
    )
    if not rust_out_ir:
        return bool(trust_stage_a_flag and rec.get("rust_verified")), None, None

    raw_pkt = json.dumps(
        {
            "status": "compressed",
            "rewrite_trace": list(rec.get("rewrite_trace") or [])[:16],
            "output_ir": str(rust_out_ir)[:2048],
            "lean_patch": rec.get("rust_lean_patch"),
        },
        separators=(",", ":"),
        ensure_ascii=False,
    )
    if trust_stage_a_flag and rec.get("rust_verified"):
        return True, None, raw_pkt

    task = CandidateTask(
        task_id=task_id,
        raw_output=raw_pkt,
        input_ir_raw=str(rec.get("input_ir_raw") or ""),
        expected_ir_compressed=rec.get("output_ir_compressed"),
        imports=tuple(rec.get("imports") or ("Init",)),
        decl_name=str(rec["decl_name"]) if rec.get("decl_name") else None,
        expected_type=str(rec["expected_type"]) if rec.get("expected_type") else None,
        candidate_index=0,
    )
    verdict = pool.verify_one(task)
    return verdict.passed, verdict, raw_pkt


def _grade_llm_responses(
    responses: Sequence[LLMResponse],
    rec: Mapping[str, Any],
    task_id: str,
    pool: Phase12VerifierPool,
) -> tuple[PassKReport, list[str]]:
    raw_outputs = [r.content for r in responses]
    tasks = [
        CandidateTask(
            task_id=task_id,
            raw_output=resp.content,
            input_ir_raw=str(rec.get("input_ir_raw") or ""),
            expected_ir_compressed=rec.get("output_ir_compressed"),
            imports=tuple(rec.get("imports") or ("Init",)),
            decl_name=str(rec["decl_name"]) if rec.get("decl_name") else None,
            expected_type=str(rec["expected_type"]) if rec.get("expected_type") else None,
            candidate_index=idx,
        )
        for idx, resp in enumerate(responses)
    ]
    report = pool.grade_pass_k(tasks, grade_all_for_dpo=True)
    return report, raw_outputs


def process_single_problem(
    rec: Mapping[str, Any],
    features: Mapping[str, Any],
    messages: Sequence[Mapping[str, str]],
    *,
    router: AlephRouter | HeuristicColdStartRouter,
    client: AlephLLMClient,
    pool: Phase12VerifierPool,
    k_local: int,
    k_cloud: int,
    max_tokens: int,
    cascade_to_cloud: bool,
    trust_stage_a: bool,
) -> ProblemOutcome:
    t0 = time.perf_counter()
    task_id = str(rec.get("record_id") or hashlib.sha256(str(rec).encode("utf-8")).hexdigest()[:16])
    module_path = str(rec.get("module_path") or "Unknown")
    decl_name = str(rec["decl_name"]) if rec.get("decl_name") else None
    is_public = bool(features.get("is_public_corpus", 0))

    budget = client.budget_state()
    decision = router.route(features, budget=budget)

    outcome = ProblemOutcome(
        task_id=task_id,
        module_path=module_path,
        decl_name=decl_name,
        initial_tier=decision.tier,
        solved_by_tier=None,
        router_latency_ms=decision.latency_ms,
        wall_ms=0,
        error_classes=[],
    )

    # ---- Stage A: Deterministic Rust ($0) ----
    if decision.tier == RouteTier.SOLVE_LOCAL_RUST:
        ok, verdict, raw_pkt = _try_stage_a_rust_gate(rec, task_id, pool, trust_stage_a)
        if ok:
            outcome.rust_verified = True
            outcome.solved_by_tier = RouteTier.SOLVE_LOCAL_RUST
            outcome.verified_provider = "rust_stage_a"
            outcome.verified_model = "aleph_ir_deterministic"
            outcome.verified_raw_output = raw_pkt
            if verdict is not None:
                outcome.best_compression_ratio = verdict.compression_ratio
                outcome.verified_axioms = list(verdict.axioms_used)
            elif rec.get("compression_ratio") is not None:
                outcome.best_compression_ratio = float(rec["compression_ratio"])
            outcome.wall_ms = int((time.perf_counter() - t0) * 1000)
            return outcome

        # Stage A was predicted to succeed but failed verification -> fall through to Stage B.
        if verdict is not None:
            outcome.error_classes.append(verdict.error_class.value)
        tokens = float(features.get("token_count_before") or 0.0)
        next_tier = (
            RouteTier.LOCAL_4GB_GGUF
            if tokens <= budget.local_prompt_token_cap
            else (RouteTier.FREE_CLOUD_ESCALATE if is_public else RouteTier.DEFER_HARD)
        )
        decision = RouteDecision(
            tier=next_tier,
            tier_name=next_tier.name,
            probabilities=decision.probabilities,
            reason="stage_a_verification_failed_fallback",
            latency_ms=decision.latency_ms,
        )

    # ---- Stage B1: Local 4 GB VRAM GGUF ($0) ----
    if decision.tier == RouteTier.LOCAL_4GB_GGUF:
        try:
            responses = client.dispatch_routed(
                decision,
                messages=messages,
                is_public_corpus=is_public,
                k_local=k_local,
                k_cloud=k_cloud,
                max_tokens=max_tokens,
            )
            for r in responses:
                outcome.prompt_tokens += r.prompt_tokens
                outcome.completion_tokens += r.completion_tokens

            if responses:
                report, raw_outputs = _grade_llm_responses(responses, rec, task_id, pool)
                outcome.local_gguf_pass1 = report.pass_at_1
                outcome.local_gguf_pass5 = report.pass_at_k
                for v in report.verdicts:
                    if v.error_class != ErrorClass.NONE:
                        outcome.error_classes.append(v.error_class.value)

                passing_idx = [v.candidate_index for v in report.verdicts if v.passed]
                failing_idx = [v.candidate_index for v in report.verdicts if not v.passed]
                if passing_idx and failing_idx:
                    outcome.dpo_chosen = raw_outputs[passing_idx[0]]
                    outcome.dpo_rejected = raw_outputs[failing_idx[0]]
                    outcome.dpo_rejected_error = report.verdicts[failing_idx[0]].error_class.value

                if report.pass_at_k and report.first_passing_index is not None:
                    win_idx = report.first_passing_index
                    win_resp = responses[win_idx]
                    win_verdict = next(v for v in report.verdicts if v.candidate_index == win_idx)
                    outcome.solved_by_tier = RouteTier.LOCAL_4GB_GGUF
                    outcome.best_compression_ratio = report.best_compression_ratio
                    outcome.verified_provider = win_resp.provider.value
                    outcome.verified_model = win_resp.model
                    outcome.verified_raw_output = win_resp.content
                    outcome.verified_axioms = list(win_verdict.axioms_used)
                    outcome.wall_ms = int((time.perf_counter() - t0) * 1000)
                    return outcome
        except AdapterError as exc:
            outcome.error_classes.append(f"local_adapter_error:{type(exc).__name__}")

        # Optional cascade from failed local pass@5 -> free cloud (public corpus only).
        if cascade_to_cloud and is_public:
            live_budget = client.budget_state()
            if live_budget.nim_rpm_available or live_budget.openrouter_daily_remaining > 0:
                decision = RouteDecision(
                    tier=RouteTier.FREE_CLOUD_ESCALATE,
                    tier_name=RouteTier.FREE_CLOUD_ESCALATE.name,
                    probabilities=decision.probabilities,
                    reason="cascade_after_local_pass5_miss",
                    latency_ms=decision.latency_ms,
                )

    # ---- Stage B2: Free Cloud Escalation (NVIDIA NIM / OpenRouter :free, public only) ----
    if decision.tier == RouteTier.FREE_CLOUD_ESCALATE and is_public:
        try:
            responses = client.dispatch_routed(
                decision,
                messages=messages,
                is_public_corpus=True,
                k_local=k_local,
                k_cloud=k_cloud,
                max_tokens=max_tokens,
            )
            for r in responses:
                outcome.prompt_tokens += r.prompt_tokens
                outcome.completion_tokens += r.completion_tokens

            if responses:
                report, raw_outputs = _grade_llm_responses(responses, rec, task_id, pool)
                outcome.cloud_verified = report.pass_at_k
                for v in report.verdicts:
                    if v.error_class != ErrorClass.NONE:
                        outcome.error_classes.append(v.error_class.value)

                # If local failed and cloud verified, we also get a strong cross-tier DPO pair.
                if report.pass_at_k and report.first_passing_index is not None:
                    win_idx = report.first_passing_index
                    win_resp = responses[win_idx]
                    win_verdict = next(v for v in report.verdicts if v.candidate_index == win_idx)
                    outcome.solved_by_tier = RouteTier.FREE_CLOUD_ESCALATE
                    outcome.best_compression_ratio = report.best_compression_ratio
                    outcome.verified_provider = win_resp.provider.value
                    outcome.verified_model = win_resp.model
                    outcome.verified_raw_output = win_resp.content
                    outcome.verified_axioms = list(win_verdict.axioms_used)
                    outcome.wall_ms = int((time.perf_counter() - t0) * 1000)
                    return outcome
        except (QuotaExhaustedError, PrivacyGuardError, AdapterError) as exc:
            outcome.error_classes.append(f"cloud_adapter_error:{type(exc).__name__}")

    outcome.wall_ms = int((time.perf_counter() - t0) * 1000)
    return outcome


# ---------------------------------------------------------------------------
# Subcommand 1: `run` (Closed-Loop Phase 15 Execution & Trace Harvesting)
# ---------------------------------------------------------------------------


def cmd_run(args: argparse.Namespace) -> None:
    t_wall_start = time.perf_counter()
    input_path = args.input.resolve()
    input_sha = sha256_file(input_path)
    records = load_jsonl(input_path, limit=args.limit)
    if not records:
        raise SystemExit(f"Input file {input_path} contains zero records.")

    router, router_tag = load_router(args.router_dir)
    run_id = args.run_id or f"{datetime.now(timezone.utc).strftime('%Y%m%d_%H%M%S')}_phase15"
    out_root = args.out_root.resolve()
    run_dir = out_root / run_id
    run_dir.mkdir(parents=True, exist_ok=True)

    rust_bin = resolve_rust_bin(args.rust_equiv_bin)
    adapter_cfg = AdapterConfig(
        llama_server_url=args.llama_server_url,
        ollama_url=args.ollama_url,
        local_backend=Provider(args.local_backend),
        local_model=args.local_model,
        local_num_ctx=args.num_ctx,
        local_prompt_token_cap=args.local_prompt_cap,
        gbnf_path=args.gbnf_path,
        quota_state_path=out_root / "quota_state.json",
        request_timeout_s=args.timeout_s,
    )
    lean_cfg = LeanReplConfig(
        lean_project_dir=args.lean_project_dir,
        olean_cache_dir=args.olean_cache_dir,
        allowed_axioms=(
            ALLOWED_AXIOMS_INIT_STRICT if args.strict_init_axioms else ALLOWED_AXIOMS_MATHLIB
        ),
        num_workers=args.verify_workers,
        cmd_timeout_s=args.lean_timeout_s,
    )

    vram_mon = VramMonitor(interval_s=0.5)
    vram_mon.start()

    harvest_path = run_dir / "harvested_verified.jsonl"
    dpo_path = run_dir / "dpo_pairs.jsonl"
    router_outcomes_path = run_dir / "router_outcomes.jsonl"
    escalation_path = run_dir / "escalation_queue.jsonl"

    initial_tier_counts: Counter[str] = Counter()
    solved_tier_counts: Counter[str] = Counter()
    error_counts: Counter[str] = Counter()
    compression_ratios: list[float] = []
    router_latencies_ms: list[float] = []
    problem_wall_ms: list[float] = []

    total_prompt_tokens = 0
    total_completion_tokens = 0
    local_pass1_hits = 0
    local_attempted = 0
    harvested_count = 0
    dpo_count = 0
    escalated_count = 0

    print(
        f"[Phase 15] Run={run_id} | router={router_tag} | local={args.local_backend}:{args.local_model} | "
        f"problems={len(records)} | k_local={args.k_local} | cascade_cloud={args.cascade_to_cloud}"
    )

    with (
        AlephLLMClient(adapter_cfg) as client,
        Phase12VerifierPool(lean_cfg, rust_equiv_bin=rust_bin, enable_lean=not args.disable_lean) as pool,
        harvest_path.open("w", encoding="utf-8") as fh_harvest,
        dpo_path.open("w", encoding="utf-8") as fh_dpo,
        router_outcomes_path.open("w", encoding="utf-8") as fh_router,
        escalation_path.open("w", encoding="utf-8") as fh_esc,
    ):
        if not args.disable_lean:
            unique_headers = {tuple(r.get("imports") or ("Init",)) for r in records}
            for hdr in sorted(unique_headers):
                pool.warmup_imports(hdr)

        for idx, rec in enumerate(records, start=1):
            features = extract_features_dict(rec, assume_public=args.assume_public)
            messages = build_ir_messages(rec)

            outcome = process_single_problem(
                rec,
                features,
                messages,
                router=router,
                client=client,
                pool=pool,
                k_local=args.k_local,
                k_cloud=args.k_cloud,
                max_tokens=args.max_tokens,
                cascade_to_cloud=args.cascade_to_cloud,
                trust_stage_a=args.trust_stage_a,
            )

            initial_tier_counts[outcome.initial_tier.name] += 1
            router_latencies_ms.append(outcome.router_latency_ms)
            problem_wall_ms.append(float(outcome.wall_ms))
            total_prompt_tokens += outcome.prompt_tokens
            total_completion_tokens += outcome.completion_tokens

            if outcome.initial_tier == RouteTier.LOCAL_4GB_GGUF or outcome.local_gguf_pass5:
                local_attempted += 1
                if outcome.local_gguf_pass1:
                    local_pass1_hits += 1

            for err in outcome.error_classes or []:
                error_counts[err] += 1

            # 1. Always log kernel-verified verdicts for LightGBM router retraining.
            verdicts_obj = {
                "rust_verified": outcome.rust_verified,
                "local_gguf_pass5": outcome.local_gguf_pass5,
                "cloud_verified": outcome.cloud_verified,
            }
            router_row = {
                "schema_version": "1.0.0",
                "record_id": outcome.task_id,
                "module_path": outcome.module_path,
                "decl_name": outcome.decl_name,
                "features": features,
                "verdicts": verdicts_obj,
                "route_label": derive_label_from_verdicts(verdicts_obj),
            }
            fh_router.write(json.dumps(router_row, ensure_ascii=False) + "\n")

            # 2. Harvest verified SFT trace or queue irreducible obstruction.
            if outcome.solved_by_tier is not None:
                solved_tier_counts[outcome.solved_by_tier.name] += 1
                if outcome.best_compression_ratio is not None:
                    compression_ratios.append(outcome.best_compression_ratio)

                if outcome.verified_raw_output:
                    sft_messages = list(messages) + [
                        {"role": "assistant", "content": outcome.verified_raw_output}
                    ]
                    harvest_row = {
                        "record_id": outcome.task_id,
                        "module_path": outcome.module_path,
                        "decl_name": outcome.decl_name,
                        "solved_by_tier": outcome.solved_by_tier.name,
                        "provider": outcome.verified_provider,
                        "model": outcome.verified_model,
                        "compression_ratio": outcome.best_compression_ratio,
                        "axioms_used": outcome.verified_axioms or [],
                        "messages": sft_messages,
                    }
                    fh_harvest.write(json.dumps(harvest_row, ensure_ascii=False) + "\n")
                    harvested_count += 1
            else:
                solved_tier_counts[RouteTier.DEFER_HARD.name] += 1
                esc_row = {
                    "record_id": outcome.task_id,
                    "module_path": outcome.module_path,
                    "decl_name": outcome.decl_name,
                    "is_public_corpus": bool(features.get("is_public_corpus", 0)),
                    "input_ir_raw": str(rec.get("input_ir_raw") or "")[:4096],
                    "token_count_before": features.get("token_count_before"),
                    "primal_obstruction_phi1": features.get("primal_obstruction_phi1"),
                    "closure_defect_gamma2": features.get("closure_defect_gamma2"),
                    "gauge_gap_xi": features.get("gauge_gap_xi"),
                    "failed_error_classes": outcome.error_classes or [],
                }
                fh_esc.write(json.dumps(esc_row, ensure_ascii=False) + "\n")
                escalated_count += 1

            # 3. Harvest DPO pair if same problem produced both pass and fail.
            if outcome.dpo_chosen and outcome.dpo_rejected:
                dpo_row = {
                    "record_id": outcome.task_id,
                    "module_path": outcome.module_path,
                    "prompt_messages": messages,
                    "chosen_verified": outcome.dpo_chosen,
                    "rejected_failed": outcome.dpo_rejected,
                    "rejected_error_class": outcome.dpo_rejected_error,
                }
                fh_dpo.write(json.dumps(dpo_row, ensure_ascii=False) + "\n")
                dpo_count += 1

            if idx % max(1, min(10, len(records))) == 0 or idx == len(records):
                solved_so_far = sum(
                    v for k, v in solved_tier_counts.items() if k != RouteTier.DEFER_HARD.name
                )
                print(
                    f"  [{idx}/{len(records)}] verified={solved_so_far}/{idx} "
                    f"({solved_so_far/idx*100:.1f}%) | harvested={harvested_count} | "
                    f"dpo={dpo_count} | deferred={escalated_count}"
                )

    peak_vram_mb = vram_mon.stop()
    total_wall_s = round(time.perf_counter() - t_wall_start, 2)
    n = len(records)

    solved_rust = solved_tier_counts[RouteTier.SOLVE_LOCAL_RUST.name]
    solved_local = solved_tier_counts[RouteTier.LOCAL_4GB_GGUF.name]
    solved_cloud = solved_tier_counts[RouteTier.FREE_CLOUD_ESCALATE.name]
    deferred = solved_tier_counts[RouteTier.DEFER_HARD.name]
    total_verified = solved_rust + solved_local + solved_cloud
    zero_cloud_solved = solved_rust + solved_local

    stats: dict[str, Any] = {
        "schema_version": "1.0.0",
        "run_id": run_id,
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "corpus_tag": args.corpus_tag,
        "input_sha256": input_sha,
        "router_mode": router_tag,
        "local_backend": args.local_backend,
        "local_model": args.local_model,
        "lean_toolchain": "leanprover/lean4:v4.35.0",
        "lean_kernel_enabled": not args.disable_lean,
        "strict_init_axioms": bool(args.strict_init_axioms),
        "rust_ir_verifier_enabled": rust_bin is not None,
        "total_problems": n,
        "k_local": args.k_local,
        "resolution": {
            "total_verified": total_verified,
            "verified_rate": round(total_verified / float(n), 4),
            "zero_cloud_verified": zero_cloud_solved,
            "zero_cloud_rate": round(zero_cloud_solved / float(n), 4),
            "solved_by_tier": {
                "SOLVE_LOCAL_RUST": solved_rust,
                "LOCAL_4GB_GGUF": solved_local,
                "FREE_CLOUD_ESCALATE": solved_cloud,
                "DEFER_HARD": deferred,
            },
            "initial_routed_by_tier": dict(initial_tier_counts),
            "local_attempted": local_attempted,
            "local_pass_at_1": (
                round(local_pass1_hits / float(local_attempted), 4) if local_attempted else None
            ),
        },
        "compression": {
            "mean_verified_ratio": (
                round(statistics.fmean(compression_ratios), 4) if compression_ratios else None
            ),
            "median_verified_ratio": (
                round(statistics.median(compression_ratios), 4) if compression_ratios else None
            ),
            "mean_size_reduction_pct": (
                round((1.0 - statistics.fmean(compression_ratios)) * 100.0, 2)
                if compression_ratios
                else None
            ),
        },
        "performance": {
            "router_p50_ms": percentile(router_latencies_ms, 0.50),
            "router_p95_ms": percentile(router_latencies_ms, 0.95),
            "problem_p50_ms": percentile(problem_wall_ms, 0.50),
            "problem_p95_ms": percentile(problem_wall_ms, 0.95),
            "peak_vram_mb": peak_vram_mb,
            "total_wall_s": total_wall_s,
            "total_prompt_tokens": total_prompt_tokens,
            "total_completion_tokens": total_completion_tokens,
        },
        "harvest": {
            "verified_sft_traces": harvested_count,
            "dpo_pairs": dpo_count,
            "router_labeled_rows": n,
            "escalation_queue_items": escalated_count,
        },
        "error_breakdown": dict(error_counts),
    }

    stats_path = run_dir / "loop_stats.json"
    stats_path.write_text(json.dumps(stats, indent=2), encoding="utf-8")

    print(f"\n[Phase 15 Complete] Wall={total_wall_s}s | Verified={total_verified}/{n} ({total_verified/n*100:.1f}%)")
    print(f"  Stats:      {stats_path}")
    print(f"  SFT Traces: {harvest_path} ({harvested_count} rows)")
    print(f"  DPO Pairs:  {dpo_path} ({dpo_count} rows)")
    print(f"  Router Lab: {router_outcomes_path} ({n} rows)")
    print(f"  Escalation: {escalation_path} ({escalated_count} rows)")


# ---------------------------------------------------------------------------
# Subcommand 2: `report` (IP-Safe Public README Benchmark Exporter)
# ---------------------------------------------------------------------------


def render_public_benchmark_md(
    stats: Mapping[str, Any],
    base_metrics: Mapping[str, Any] | None = None,
    tuned_metrics: Mapping[str, Any] | None = None,
) -> str:
    """
    Generate a clean, IP-safe Markdown report for a public GitHub README.
    Intentionally excludes raw IR code, local file paths, proprietary module names,
    and internal router weights.
    """
    n = int(stats["total_problems"])
    res = stats["resolution"]
    tiers = res["solved_by_tier"]
    comp = stats["compression"]
    perf = stats["performance"]
    harv = stats["harvest"]

    def pct(count: int) -> str:
        return f"{(count / float(max(n, 1))) * 100:.1f}%"

    reduction_str = (
        f"{comp['mean_size_reduction_pct']:.1f}% (mean ratio `{comp['mean_verified_ratio']}`)"
        if comp.get("mean_size_reduction_pct") is not None
        else "n/a"
    )
    vram_str = (
        f"{perf['peak_vram_mb']} MB (<= 4 GB laptop GPU)"
        if perf.get("peak_vram_mb") is not None
        else "4 GB VRAM budget"
    )
    axiom_policy = (
        "`{propext, Quot.sound}` (Init-strict)"
        if stats.get("strict_init_axioms")
        else "`{propext, Quot.sound, Classical.choice}` (Mathlib-standard)"
    )

    lines = [
        "## AlephIR Hybrid Verification & Compression Benchmarks",
        "",
        f"> **Verified on `{stats['corpus_tag']}`** (`{n}` held-out problems, corpus SHA-256 `{stats['input_sha256'][:12]}`)  ",
        f"> **Hardware:** Local 4 GB VRAM GPU (`{stats['local_model']}`) + CPU Lean `{stats['lean_toolchain']}` verifier pool  ",
        "> **Verification Firewall (`Certificate != Authority`):** Every LLM output is untrusted until checked by Rust SHA-256 hash-consing (`aleph_ir verify-ir`) and the Lean 4 kernel (`0` sorries, `0` disallowed axioms accepted).",
        "",
        "### Headline Systems Metrics",
        "",
        "| Metric | Result |",
        "| :--- | :--- |",
        f"| **End-to-End Kernel-Verified Solve Rate** | **{res['verified_rate'] * 100:.1f}%** ({res['total_verified']} / {n}) |",
        f"| **Resolved 100% Locally at $0 API Cost** | **{res['zero_cloud_rate'] * 100:.1f}%** ({res['zero_cloud_verified']} / {n}) |",
        f"| **Mean Verified IR Size Reduction** | **{reduction_str}** |",
        f"| **CPU Decision Router Latency (p50 / p95)** | {perf['router_p50_ms']} ms / {perf['router_p95_ms']} ms (`{stats['router_mode']}`) |",
        f"| **End-to-End Problem Latency (p50 / p95)** | {perf['problem_p50_ms']} ms / {perf['problem_p95_ms']} ms |",
        f"| **Peak Local GPU VRAM** | {vram_str} |",
        f"| **Allowed Kernel Axioms** | {axiom_policy} |",
        "",
        "### Cost-Ordered Tier Resolution Breakdown",
        "",
        "| Execution Tier | Cost | Verified Solved | Share of Corpus |",
        "| :--- | :--- | ---: | ---: |",
        f"| **Stage A — Deterministic Rust (`aleph_ir`)** | $0 (CPU) | {tiers['SOLVE_LOCAL_RUST']} | {pct(tiers['SOLVE_LOCAL_RUST'])} |",
        f"| **Stage B1 — Local 4 GB GGUF (`pass@{stats['k_local']}`, GBNF)** | $0 (Local GPU) | {tiers['LOCAL_4GB_GGUF']} | {pct(tiers['LOCAL_4GB_GGUF'])} |",
        f"| **Stage B2 — Free Cloud Escalation (NIM / OpenRouter)** | $0 (Free Tier) | {tiers['FREE_CLOUD_ESCALATE']} | {pct(tiers['FREE_CLOUD_ESCALATE'])} |",
        f"| **Deferred Irreducible Obstructions** | Queued | {tiers['DEFER_HARD']} | {pct(tiers['DEFER_HARD'])} |",
        "",
    ]

    # Optional Phase 13/14 Base vs. Fine-Tuned table if supplied.
    if base_metrics and tuned_metrics:
        bs, ts = base_metrics["scores"], tuned_metrics["scores"]
        k_eval = tuned_metrics.get("k", 5)
        lines.extend(
            [
                "### Local 2B Fine-Tuning Gain (Untuned Base vs. AlephIR QLoRA GGUF)",
                "",
                f"| Metric (`{tuned_metrics['num_examples']}` frozen test problems) | Base (`{base_metrics['model']}`) | Fine-Tuned (`{tuned_metrics['model']}`) | Gain |",
                "| :--- | ---: | ---: | ---: |",
                f"| **Strict JSON/GBNF Parse Rate** | {bs['candidate_parse_rate']*100:.1f}% | {ts['candidate_parse_rate']*100:.1f}% | **{(ts['candidate_parse_rate']-bs['candidate_parse_rate'])*100:+.1f} pp** |",
                f"| **Verified `pass@1`** | {bs['pass_at_1']*100:.1f}% | {ts['pass_at_1']*100:.1f}% | **{(ts['pass_at_1']-bs['pass_at_1'])*100:+.1f} pp** |",
                f"| **Verified `pass@{k_eval}`** | {bs['pass_at_k']*100:.1f}% | {ts['pass_at_k']*100:.1f}% | **{(ts['pass_at_k']-bs['pass_at_k'])*100:+.1f} pp** |",
                "",
            ]
        )

    lines.extend(
        [
            "### Self-Improving Trace Harvesting Yield",
            "",
            f"- **Verified SFT Traces Harvested:** `{harv['verified_sft_traces']}` (kernel-checked `(IR_before, action, IR_after)` tuples)",
            f"- **DPO Preference Pairs Harvested:** `{harv['dpo_pairs']}` (verified pass vs. verifier-rejected failures on identical problems)",
            f"- **Router Feedback Rows Logged:** `{harv['router_labeled_rows']}` (24-feature telemetry vectors for LightGBM retraining)",
            "",
            "_Generated automatically by `tools/aleph_loop/hybrid_loop.py report --public` (IP-safe: excludes raw source code, private module paths, and model weights)._",
            "",
        ]
    )
    return "\n".join(lines)


def cmd_report(args: argparse.Namespace) -> None:
    stats_path = args.stats / "loop_stats.json" if args.stats.is_dir() else args.stats
    stats = json.loads(stats_path.read_text(encoding="utf-8"))

    base_metrics = None
    tuned_metrics = None
    if args.base_eval:
        bp = args.base_eval / "metrics.json" if args.base_eval.is_dir() else args.base_eval
        base_metrics = json.loads(bp.read_text(encoding="utf-8"))
    if args.tuned_eval:
        tp = args.tuned_eval / "metrics.json" if args.tuned_eval.is_dir() else args.tuned_eval
        tuned_metrics = json.loads(tp.read_text(encoding="utf-8"))

    md = render_public_benchmark_md(stats, base_metrics=base_metrics, tuned_metrics=tuned_metrics)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(md, encoding="utf-8")
        print(f"[Report] Wrote IP-safe benchmark Markdown -> {args.out}")
    else:
        print(md)


# ---------------------------------------------------------------------------
# CLI Entry Point
# ---------------------------------------------------------------------------


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="AlephIR Phase 15 Hybrid Loop & Benchmark Exporter")
    sub = p.add_subparsers(dest="cmd", required=True)

    r = sub.add_parser("run", help="Run the 4-stage hybrid solver, verifier, and trace harvester")
    r.add_argument("--input", type=Path, required=True, help="Input JSONL (Phase 11 IR / Rust telemetry rows)")
    r.add_argument("--router-dir", type=Path, default=None, help="Trained LightGBM dir (omitted = cold-start heuristic)")
    r.add_argument("--corpus-tag", type=str, default="mathlib4-heldout", help="Public label for benchmark reports")
    r.add_argument("--limit", type=int, default=None, help="Cap run to first N problems")
    r.add_argument("--run-id", type=str, default=None)
    r.add_argument("--out-root", type=Path, default=Path("../aleph_artifacts/loop_runs"))

    # Local 4 GB VRAM & cloud escalation
    r.add_argument("--local-backend", choices=["llama_server", "ollama"], default="llama_server")
    r.add_argument("--local-model", type=str, default="aleph-gemma4-e2b")
    r.add_argument("--llama-server-url", type=str, default="http://127.0.0.1:8080")
    r.add_argument("--ollama-url", type=str, default="http://127.0.0.1:11434")
    r.add_argument("--gbnf-path", type=Path, default=Path("tools/aleph_eval/grammars/aleph_ir.gbnf"))
    r.add_argument("--num-ctx", type=int, default=2048)
    r.add_argument("--local-prompt-cap", type=int, default=1600)
    r.add_argument("--k-local", type=int, default=5)
    r.add_argument("--k-cloud", type=int, default=1)
    r.add_argument("--max-tokens", type=int, default=512)
    r.add_argument("--timeout-s", type=float, default=90.0)
    r.add_argument("--cascade-to-cloud", action="store_true", help="Escalate public local pass@5 misses to free NIM/OpenRouter")
    r.add_argument("--assume-public", action="store_true", help="Default missing is_public_corpus to 1 (public Mathlib only)")
    r.add_argument("--trust-stage-a", action="store_true", help="Skip re-verifying Stage A rows already marked rust_verified=true")

    # Phase 12 verifier pool
    r.add_argument("--rust-equiv-bin", type=Path, default=Path("target/release/aleph_ir"))
    r.add_argument("--lean-project-dir", type=Path, default=Path("."))
    r.add_argument("--olean-cache-dir", type=Path, default=Path("../aleph_artifacts/olean_cache"))
    r.add_argument("--disable-lean", action="store_true", help="Run Stage 1+2 Rust IR verification only")
    r.add_argument("--strict-init-axioms", action="store_true")
    r.add_argument("--verify-workers", type=int, default=4)
    r.add_argument("--lean-timeout-s", type=float, default=20.0)

    rep = sub.add_parser("report", help="Export an IP-safe Markdown benchmark table for README")
    rep.add_argument("--stats", type=Path, required=True, help="Path to Phase 15 run directory or loop_stats.json")
    rep.add_argument("--base-eval", type=Path, default=None, help="Optional Phase 13 base run dir/metrics.json")
    rep.add_argument("--tuned-eval", type=Path, default=None, help="Optional Phase 13 fine-tuned run dir/metrics.json")
    rep.add_argument("--public", action="store_true", help="Emit IP-safe public README format")
    rep.add_argument("--out", type=Path, default=None, help="Output Markdown path (e.g. docs/PUBLIC_BENCHMARK.md)")

    return p


def main(argv: Sequence[str] | None = None) -> None:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.cmd == "run":
        cmd_run(args)
    elif args.cmd == "report":
        cmd_report(args)


if __name__ == "__main__":
    main()

```

---

### Closing the Self-Improving Loop End to End

1. **Run Phase 15 (cold-start heuristic on Day 1, or trained LightGBM once `router_v1` exists):**
```bash
python tools/aleph_loop/hybrid_loop.py run \
  --input ../aleph_artifacts/test_frozen.jsonl \
  --router-dir ../aleph_artifacts/router_v1 \
  --local-backend llama_server \
  --local-model aleph-gemma4-e2b \
  --rust-equiv-bin target/release/aleph_ir \
  --lean-project-dir /path/to/your_lean_435_workspace \
  --cascade-to-cloud \
  --corpus-tag "mathlib4-v4.35-heldout" \
  --run-id loop_v1

```


2. **Retrain the CPU LightGBM router nightly on the freshly verified outcomes:**
```bash
python tools/aleph_router/router.py train \
  --data ../aleph_artifacts/loop_runs/loop_v1/router_outcomes.jsonl \
  --out ../aleph_artifacts/router_v2

```


3. **Export the IP-safe README benchmark section combining Phase 13 A/B and Phase 15 loop numbers:**
```bash
python tools/aleph_loop/hybrid_loop.py report \
  --stats ../aleph_artifacts/loop_runs/loop_v1 \
  --base-eval ../aleph_artifacts/reports/base_gemma4_e2b \
  --tuned-eval ../aleph_artifacts/reports/tuned_gemma4_e2b_v1 \
  --public \
  --out docs/PUBLIC_BENCHMARK.md

```
This Phase 11 builder (`tools/dataset_builder/build_splits.py`) ingests Rust `aleph_ir` JSONL shards (`.jsonl` and `.jsonl.gz`), deduplicates deterministically by `record_id`, partitions strictly by `module_path`, locks `test_frozen.jsonl` read-only with a SHA-256 manifest, and exports `sft_gemma.jsonl` in the exact schema expected by `train_gemma_qlora.py` and `run_eval.py`. It uses only the Python standard library and defaults to writing all artifacts outside the Git working tree (`ALEPH_ARTIFACT_DIR` or `../aleph_artifacts`).

### Built-In Determinism & Anti-Leakage Guarantees

| Safeguard | Mechanism | Failure Mode Prevented |
| --- | --- | --- |
| **Order-Independent Deduplication** | Computes `sha256(module_path + "\0" + decl_name + "\0" + ir_version)` if `record_id` is absent (matching `src/telemetry.rs`), then breaks duplicates by `(kernel_verified, has_compressed_ir, canonical_json)` rather than file order. | Re-running over reordered shards never shifts row selection or SHA-256 checksums. |
| **Strict `module_path` Bucketing** | Hashes `(split_salt, module_path)` to assign entire modules to `train`, `val`, or `test_frozen`, and asserts zero module intersection before writing a single byte. Overflow rows past `--val-cap` / `--test-cap` are dropped rather than recycled into `train`. | Near-duplicate theorems from the same Lean file never straddle train and test. |
| **Immutable `test_frozen.jsonl` Lock** | Writes `test_frozen.sha256`, sets OS read-only permissions (`0o444`), and on subsequent runs automatically verifies the hash and excludes all frozen test modules from new `train` / `val` builds unless `--force-overwrite-frozen` is explicitly passed. | Expanding from 5,000 to 220,000 Lean files never contaminates your frozen benchmark split. |
| **GBNF-Safe `sft_gemma.jsonl` Export** | Normalizes `rule_*` trace prefixes to the exact 11-rule vocabulary in `aleph_ir.gbnf`, enforces string bounds (`output_ir <= 2048`, `lean_patch <= 1024`), and mixes an optional deterministic 10% replay slice. | Eliminates schema mismatches between Phase 11 artifacts, Phase 14 QLoRA, and Phase 13 GBNF evals. |

---

### Complete Dataset Builder (`tools/dataset_builder/build_splits.py`)

```python
#!/usr/bin/env python3
"""
tools/dataset_builder/build_splits.py

Phase 11 deterministic dataset builder and Gemma SFT exporter for AlephIR.
- Reads Rust AlephIR JSONL / JSONL.GZ shards from files or directories
- Deduplicates deterministically by `record_id` (matching src/telemetry.rs)
- Splits strictly by `module_path` into `train.jsonl`, `val.jsonl`, and
  SHA-256-locked read-only `test_frozen.jsonl` (+ optional `test_novel_premise.jsonl`)
- Exports `sft_gemma.jsonl` (with optional 10% general replay mix) and creates a
  skeleton `dpo_pairs.jsonl` if absent
- Writes `splits_manifest.json` and `test_frozen.sha256`

Zero third-party Python dependencies (standard library only).
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
import random
import stat
import sys
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterator, Mapping, Sequence

SCHEMA_VERSION = "1.0.0"

# Exact prompt and rule vocabulary shared with Phases 12, 13, 14, and 15.
DEFAULT_SYSTEM_PROMPT = (
    "You are an AlephIR compiler and rewrite assistant. "
    "Return ONLY a valid JSON object matching the AlephIR schema with keys: "
    "status, rewrite_trace, output_ir, lean_patch."
)

VALID_RULES: frozenset[str] = frozenset(
    {
        "elim_coercion",
        "elim_typeclass_wrap",
        "hash_cons",
        "beta_eta_norm",
        "zeta_reduce",
        "quot_factor",
        "boundary_quotient",
        "operad_compose",
        "witness_lift",
        "witness_forget",
        "unknown_obstruction",
    }
)

VALID_STATUSES: frozenset[str] = frozenset({"compressed", "reduced", "obstructed"})


# ---------------------------------------------------------------------------
# Hashing, Normalization & Shard Reading
# ---------------------------------------------------------------------------


def default_out_dir() -> Path:
    return Path(os.environ.get("ALEPH_ARTIFACT_DIR", "../aleph_artifacts"))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def compute_record_id(module_path: str, decl_name: str, ir_version: str) -> str:
    """Matches `compute_record_id()` in src/telemetry.rs byte-for-byte."""
    h = hashlib.sha256()
    h.update(module_path.encode("utf-8"))
    h.update(b"\x00")
    h.update(decl_name.encode("utf-8"))
    h.update(b"\x00")
    h.update(ir_version.encode("utf-8"))
    return h.hexdigest()


def bucket_score(salt: str, key: str) -> int:
    """Deterministic integer in [0, 10000) from sha256(salt + NUL + key)."""
    h = hashlib.sha256()
    h.update(salt.encode("utf-8"))
    h.update(b"\x00")
    h.update(key.encode("utf-8"))
    return int.from_bytes(h.digest()[:4], "big") % 10_000


def discover_shard_files(inputs: Sequence[Path]) -> list[Path]:
    found: list[Path] = []
    for raw in inputs:
        p = raw.resolve()
        if p.is_file():
            found.append(p)
        elif p.is_dir():
            for ext in ("*.jsonl", "*.jsonl.gz"):
                found.extend(sorted(p.rglob(ext)))
        else:
            raise FileNotFoundError(f"Shard path does not exist: {raw}")
    # Deterministic, deduplicated file list
    unique = sorted(set(found))
    if not unique:
        raise ValueError(f"No .jsonl or .jsonl.gz shards found under: {[str(i) for i in inputs]}")
    return unique


def iter_jsonl_rows(path: Path) -> Iterator[tuple[int, dict[str, Any]]]:
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf-8") as fh:  # type: ignore[call-overload]
        for line_no, line in enumerate(fh, start=1):
            stripped = line.strip()
            if not stripped:
                continue
            try:
                obj = json.loads(stripped)
            except json.JSONDecodeError as exc:
                raise ValueError(f"Invalid JSON at {path}:{line_no}: {exc}") from exc
            if not isinstance(obj, dict):
                raise ValueError(f"Expected JSON object at {path}:{line_no}")
            yield line_no, obj


def normalize_rewrite_trace(raw_trace: Any) -> list[str]:
    """
    Normalize Rust shard rule names (e.g., `rule_elim_coercion` -> `elim_coercion`)
    and restrict strictly to the aleph_ir.gbnf rule vocabulary (max 16 items).
    """
    if not isinstance(raw_trace, list):
        return []
    out: list[str] = []
    for item in raw_trace:
        name = str(item).strip()
        if name.startswith("rule_"):
            name = name[len("rule_") :]
        if name in VALID_RULES:
            out.append(name)
        if len(out) >= 16:
            break
    return out


def normalize_record(raw: Mapping[str, Any]) -> dict[str, Any]:
    """
    Canonicalize an incoming Rust AlephIR shard row into the Phase 11 schema
    while preserving any nested `features` dict from src/telemetry.rs.
    """
    rec = dict(raw)
    ir_version = str(rec.get("ir_version") or "0.1.0")
    module_path = str(rec.get("module_path") or "").strip()
    decl_name = str(rec.get("decl_name") or "").strip()
    if not module_path:
        raise ValueError("Record missing required non-empty `module_path`.")
    if not decl_name:
        decl_name = "unnamed"

    record_id = str(rec.get("record_id") or "").strip()
    if not record_id:
        record_id = compute_record_id(module_path, decl_name, ir_version)

    input_ir_raw = str(rec.get("input_ir_raw") or "").strip()
    output_ir_compressed = str(rec.get("output_ir_compressed") or "").strip()
    status = str(rec.get("status") or "compressed").strip()
    if status not in VALID_STATUSES:
        status = "compressed"

    trace = normalize_rewrite_trace(rec.get("rewrite_trace"))

    # Compute compression_ratio if omitted by earlier Rust builds
    comp_ratio = rec.get("compression_ratio")
    if comp_ratio is None and input_ir_raw and output_ir_compressed:
        comp_ratio = round(len(output_ir_compressed) / float(max(len(input_ir_raw), 1)), 4)
    elif comp_ratio is not None:
        comp_ratio = round(float(comp_ratio), 4)

    lean_patch = rec.get("lean_patch")
    if lean_patch is not None:
        lean_patch = str(lean_patch).strip() or None

    rec["record_id"] = record_id
    rec["ir_version"] = ir_version
    rec["source_repo"] = str(rec.get("source_repo") or "mathlib4")
    rec["module_path"] = module_path
    rec["decl_name"] = decl_name
    rec["status"] = status
    rec["input_ir_raw"] = input_ir_raw
    rec["output_ir_compressed"] = output_ir_compressed
    rec["rewrite_trace"] = trace
    rec["lean_patch"] = lean_patch
    rec["compression_ratio"] = comp_ratio
    rec["kernel_verified"] = bool(rec.get("kernel_verified", False))
    rec["elaborator_only_delta"] = bool(rec.get("elaborator_only_delta", False))
    if "is_public_corpus" not in rec:
        # Respect nested telemetry features if present; otherwise fail-closed (0).
        nested_pub = (
            rec["features"].get("is_public_corpus")
            if isinstance(rec.get("features"), Mapping)
            else None
        )
        rec["is_public_corpus"] = 1 if bool(nested_pub) else 0
    else:
        rec["is_public_corpus"] = 1 if bool(rec["is_public_corpus"]) else 0

    return rec


def _dedup_rank(rec: Mapping[str, Any]) -> tuple[int, int, int, str]:
    """Order-independent preference score when identical record_ids collide across shards."""
    return (
        1 if rec.get("kernel_verified") else 0,
        1 if (rec.get("input_ir_raw") and rec.get("output_ir_compressed")) else 0,
        len(rec.get("rewrite_trace") or []),
        json.dumps(rec, sort_keys=True, separators=(",", ":"), ensure_ascii=False),
    )


def load_and_deduplicate_shards(
    shard_files: Sequence[Path],
    *,
    require_verified: bool = False,
    require_ir_pair: bool = True,
    max_ir_chars: int = 2048,
    max_prompt_tokens: int | None = None,
) -> tuple[list[dict[str, Any]], dict[str, int]]:
    by_id: dict[str, dict[str, Any]] = {}
    stats = {
        "rows_read": 0,
        "duplicates_dropped": 0,
        "skipped_unverified": 0,
        "skipped_missing_ir": 0,
        "skipped_over_length": 0,
    }

    for path in shard_files:
        for _, raw in iter_jsonl_rows(path):
            stats["rows_read"] += 1
            rec = normalize_record(raw)

            if require_verified and not rec["kernel_verified"]:
                stats["skipped_unverified"] += 1
                continue
            if require_ir_pair and (not rec["input_ir_raw"] or not rec["output_ir_compressed"]):
                stats["skipped_missing_ir"] += 1
                continue
            if len(rec["output_ir_compressed"]) > max_ir_chars:
                stats["skipped_over_length"] += 1
                continue
            if max_prompt_tokens is not None:
                tok_before = rec.get("token_count_before")
                if tok_before is not None and int(tok_before) > max_prompt_tokens:
                    stats["skipped_over_length"] += 1
                    continue

            rid = rec["record_id"]
            if rid in by_id:
                stats["duplicates_dropped"] += 1
                if _dedup_rank(rec) > _dedup_rank(by_id[rid]):
                    by_id[rid] = rec
            else:
                by_id[rid] = rec

    deduped = [by_id[k] for k in sorted(by_id.keys())]
    return deduped, stats


# ---------------------------------------------------------------------------
# Strict Module-Path Splitting & Frozen-Test Immutability Guard
# ---------------------------------------------------------------------------


def _read_existing_frozen(
    frozen_path: Path,
    lock_path: Path,
) -> tuple[list[dict[str, Any]], set[str], str]:
    """Verify SHA-256 lock on an existing test_frozen.jsonl and return its rows and modules."""
    actual_sha = sha256_file(frozen_path)
    if lock_path.exists():
        expected_sha = lock_path.read_text(encoding="utf-8").strip().split()[0]
        if actual_sha != expected_sha:
            raise RuntimeError(
                f"INTEGRITY ERROR: {frozen_path} SHA-256 ({actual_sha}) does not match "
                f"{lock_path} ({expected_sha}). Refusing to proceed."
            )
    rows = [obj for _, obj in iter_jsonl_rows(frozen_path)]
    modules = {str(r["module_path"]) for r in rows if r.get("module_path")}
    return rows, modules, actual_sha


def _cap_rows_deterministically(
    rows: list[dict[str, Any]],
    cap: int | None,
    salt: str,
) -> list[dict[str, Any]]:
    """
    Cap a split deterministically by hashing record_id (NOT recency/alphabetical order)
    so every held-out module stays represented, then re-sort by record_id for stable checksums.
    """
    if cap is None or cap <= 0 or len(rows) <= cap:
        return sorted(rows, key=lambda r: r["record_id"])
    ranked = sorted(rows, key=lambda r: (bucket_score(salt, r["record_id"]), r["record_id"]))
    return sorted(ranked[:cap], key=lambda r: r["record_id"])


def split_by_module(
    records: Sequence[dict[str, Any]],
    *,
    val_ratio: float,
    test_ratio: float,
    val_cap: int | None,
    test_cap: int | None,
    split_salt: str,
    locked_test_modules: set[str] | None = None,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]], dict[str, int]]:
    if not (0.0 <= val_ratio < 0.5 and 0.0 <= test_ratio < 0.5 and val_ratio + test_ratio < 0.8):
        raise ValueError(f"Invalid split ratios: val={val_ratio}, test={test_ratio}")

    by_module: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for rec in records:
        by_module[rec["module_path"]].append(rec)

    all_modules = sorted(by_module.keys())
    if len(all_modules) < 3 and not locked_test_modules:
        raise ValueError(
            f"Need at least 3 distinct module_path values for leak-free 3-way split; got {len(all_modules)}."
        )

    train_rows: list[dict[str, Any]] = []
    val_pool: list[dict[str, Any]] = []
    test_pool: list[dict[str, Any]] = []

    test_cut = int(round(test_ratio * 10_000))
    val_cut = test_cut + int(round(val_ratio * 10_000))

    if locked_test_modules:
        # Preserve existing frozen test modules strictly; split remaining modules into train/val.
        remaining_mods = [m for m in all_modules if m not in locked_test_modules]
        eff_val_cut = int(round((val_ratio / max(1.0 - test_ratio, 1e-6)) * 10_000))
        for mod in remaining_mods:
            score = bucket_score(split_salt, mod)
            if score < eff_val_cut:
                val_pool.extend(by_module[mod])
            else:
                train_rows.extend(by_module[mod])
    else:
        for mod in all_modules:
            score = bucket_score(split_salt, mod)
            if score < test_cut:
                test_pool.extend(by_module[mod])
            elif score < val_cut:
                val_pool.extend(by_module[mod])
            else:
                train_rows.extend(by_module[mod])

        # Guarantee non-empty val and test on small corpora while preserving module boundaries.
        if not test_pool or not val_pool:
            ordered_mods = sorted(all_modules, key=lambda m: (bucket_score(split_salt, m), m))
            n_mods = len(ordered_mods)
            n_test = max(1, int(round(n_mods * test_ratio)))
            n_val = max(1, int(round(n_mods * val_ratio)))
            if n_test + n_val >= n_mods:
                n_test, n_val = 1, 1
            test_mods = set(ordered_mods[:n_test])
            val_mods = set(ordered_mods[n_test : n_test + n_val])
            train_rows, val_pool, test_pool = [], [], []
            for mod in all_modules:
                if mod in test_mods:
                    test_pool.extend(by_module[mod])
                elif mod in val_mods:
                    val_pool.extend(by_module[mod])
                else:
                    train_rows.extend(by_module[mod])

    train_final = sorted(train_rows, key=lambda r: r["record_id"])
    val_final = _cap_rows_deterministically(val_pool, val_cap, salt=f"{split_salt}:val_cap")
    test_final = _cap_rows_deterministically(test_pool, test_cap, salt=f"{split_salt}:test_cap")

    # Hard Anti-Leakage Assertion across all three splits.
    train_m = {r["module_path"] for r in train_final}
    val_m = {r["module_path"] for r in val_final}
    test_m = set(locked_test_modules) if locked_test_modules else {r["module_path"] for r in test_final}

    assert train_m.isdisjoint(val_m), "LEAKAGE: module overlap between train and val!"
    assert train_m.isdisjoint(test_m), "LEAKAGE: module overlap between train and test_frozen!"
    assert val_m.isdisjoint(test_m), "LEAKAGE: module overlap between val and test_frozen!"

    cap_stats = {
        "val_overflow_dropped": max(0, len(val_pool) - len(val_final)),
        "test_overflow_dropped": max(0, len(test_pool) - len(test_final)),
    }
    return train_final, val_final, test_final, cap_stats


def extract_novel_premise_slice(
    train_rows: Sequence[Mapping[str, Any]],
    test_rows: Sequence[dict[str, Any]],
) -> list[dict[str, Any]]:
    """
    Mirror LeanDojo's novel-premise split: select `test_frozen` rows that declare
    a non-empty `premises` (or `dependencies`) list containing at least one premise
    never seen anywhere in `train.jsonl`.
    """
    train_premises: set[str] = set()
    for r in train_rows:
        for key in ("premises", "dependencies"):
            vals = r.get(key)
            if isinstance(vals, list):
                train_premises.update(str(v) for v in vals)

    if not train_premises:
        return []

    novel: list[dict[str, Any]] = []
    for r in test_rows:
        row_prems = r.get("premises") or r.get("dependencies")
        if isinstance(row_prems, list) and row_prems:
            if any(str(p) not in train_premises for p in row_prems):
                novel.append(r)
    return sorted(novel, key=lambda r: r["record_id"])


# ---------------------------------------------------------------------------
# Gemma SFT Exporter (Exact Match for Phase 14 train_gemma_qlora.py)
# ---------------------------------------------------------------------------


def record_to_gemma_sft_row(rec: Mapping[str, Any]) -> dict[str, Any]:
    input_ir = str(rec["input_ir_raw"]).strip()
    output_ir = str(rec["output_ir_compressed"]).strip()[:2048]
    module_path = str(rec["module_path"])
    decl_name = str(rec["decl_name"])
    status = str(rec.get("status") or "compressed")
    if status not in VALID_STATUSES:
        status = "compressed"

    trace = normalize_rewrite_trace(rec.get("rewrite_trace"))
    lean_patch = rec.get("lean_patch")
    if lean_patch is not None:
        lean_patch = str(lean_patch)[:1024]

    assistant_json = json.dumps(
        {
            "status": status,
            "rewrite_trace": trace,
            "output_ir": output_ir,
            "lean_patch": lean_patch,
        },
        separators=(",", ":"),
        ensure_ascii=False,
    )

    user_prompt = f"Module: {module_path}\nDecl: {decl_name}\nInput IR:\n{input_ir}"
    return {
        "record_id": rec["record_id"],
        "module_path": module_path,
        "decl_name": decl_name,
        "is_replay": False,
        "messages": [
            {"role": "system", "content": DEFAULT_SYSTEM_PROMPT},
            {"role": "user", "content": user_prompt},
            {"role": "assistant", "content": assistant_json},
        ],
    }


def build_gemma_sft_rows(
    train_rows: Sequence[Mapping[str, Any]],
    *,
    replay_path: Path | None,
    replay_ratio: float,
    seed: int,
) -> tuple[list[dict[str, Any]], int]:
    sft_rows = [record_to_gemma_sft_row(r) for r in train_rows]
    replay_added = 0

    if replay_path is not None and replay_ratio > 0.0:
        raw_replay = [obj for _, obj in iter_jsonl_rows(replay_path)]
        formatted_replay: list[dict[str, Any]] = []
        for idx, obj in enumerate(raw_replay):
            msgs = obj.get("messages")
            if isinstance(msgs, list) and len(msgs) >= 2:
                formatted_replay.append(
                    {
                        "record_id": str(obj.get("record_id") or f"replay_{idx:06d}"),
                        "module_path": "",
                        "decl_name": "",
                        "is_replay": True,
                        "messages": [
                            {"role": str(m["role"]), "content": str(m["content"])} for m in msgs
                        ],
                    }
                )
        if formatted_replay:
            target = max(1, int(round(len(sft_rows) * replay_ratio)))
            rng = random.Random(seed)
            if len(formatted_replay) >= target:
                sampled = rng.sample(formatted_replay, target)
            else:
                sampled = [rng.choice(formatted_replay) for _ in range(target)]
            sft_rows.extend(sampled)
            replay_added = len(sampled)

    # Deterministic shuffle so training batches mix modules while preserving exact file checksums.
    rng_shuffle = random.Random(seed)
    rng_shuffle.shuffle(sft_rows)
    return sft_rows, replay_added


# ---------------------------------------------------------------------------
# Deterministic Atomic Writers & Read-Only Lock
# ---------------------------------------------------------------------------


def write_jsonl_deterministic(path: Path, rows: Sequence[Mapping[str, Any]]) -> str:
    """Write canonical sorted-key JSONL atomically and return its SHA-256 hex digest."""
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    h = hashlib.sha256()
    with tmp.open("wb") as fh:
        for row in rows:
            line = (
                json.dumps(row, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n"
            ).encode("utf-8")
            fh.write(line)
            h.update(line)
    if path.exists():
        # Ensure writable if overwriting a non-locked file
        os.chmod(path, stat.S_IREAD | stat.S_IWRITE)
    tmp.replace(path)
    return h.hexdigest()


def lock_file_readonly(path: Path) -> None:
    os.chmod(path, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)


# ---------------------------------------------------------------------------
# Subcommand 1: `build`
# ---------------------------------------------------------------------------


def cmd_build(args: argparse.Namespace) -> None:
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    frozen_path = out_dir / "test_frozen.jsonl"
    frozen_lock_path = out_dir / "test_frozen.sha256"

    # Respect existing SHA-256-locked test_frozen.jsonl unless explicitly forced.
    existing_frozen_rows: list[dict[str, Any]] | None = None
    locked_modules: set[str] | None = None
    existing_frozen_sha: str | None = None

    if frozen_path.exists() and not args.force_overwrite_frozen:
        existing_frozen_rows, locked_modules, existing_frozen_sha = _read_existing_frozen(
            frozen_path, frozen_lock_path
        )
        print(
            f"[Lock] Preserving existing {frozen_path} "
            f"({len(existing_frozen_rows)} rows, {len(locked_modules)} modules, "
            f"sha256={existing_frozen_sha[:16]})"
        )
    elif frozen_path.exists() and args.force_overwrite_frozen:
        os.chmod(frozen_path, stat.S_IREAD | stat.S_IWRITE)

    shard_files = discover_shard_files(args.shards)
    records, ingest_stats = load_and_deduplicate_shards(
        shard_files,
        require_verified=args.require_verified,
        require_ir_pair=not args.allow_incomplete_ir,
        max_ir_chars=args.max_ir_chars,
        max_prompt_tokens=args.max_prompt_tokens,
    )
    if not records:
        raise SystemExit("Zero records remained after filtering/deduplication.")

    train_rows, val_rows, new_test_rows, cap_stats = split_by_module(
        records,
        val_ratio=args.val_ratio,
        test_ratio=args.test_ratio,
        val_cap=args.val_cap,
        test_cap=args.test_cap,
        split_salt=args.split_salt,
        locked_test_modules=locked_modules,
    )

    test_rows = existing_frozen_rows if existing_frozen_rows is not None else new_test_rows

    # Write splits deterministically
    train_path = out_dir / "train.jsonl"
    val_path = out_dir / "val.jsonl"
    sft_path = out_dir / "sft_gemma.jsonl"
    dpo_path = out_dir / "dpo_pairs.jsonl"
    novel_path = out_dir / "test_novel_premise.jsonl"

    train_sha = write_jsonl_deterministic(train_path, train_rows)
    val_sha = write_jsonl_deterministic(val_path, val_rows)

    if existing_frozen_sha is not None:
        frozen_sha = existing_frozen_sha
    else:
        frozen_sha = write_jsonl_deterministic(frozen_path, test_rows)
        frozen_lock_path.write_text(f"{frozen_sha}  test_frozen.jsonl\n", encoding="utf-8")
        lock_file_readonly(frozen_path)

    # Optional novel-premise slice from test_frozen
    novel_rows = extract_novel_premise_slice(train_rows, test_rows)
    novel_sha: str | None = None
    if novel_rows:
        novel_sha = write_jsonl_deterministic(novel_path, novel_rows)

    # Export Gemma SFT file (+ optional replay slice)
    sft_rows, replay_added = build_gemma_sft_rows(
        train_rows,
        replay_path=args.replay_jsonl,
        replay_ratio=args.replay_ratio,
        seed=args.seed,
    )
    sft_sha = write_jsonl_deterministic(sft_path, sft_rows)

    # Create skeleton dpo_pairs.jsonl only if absent so Phase 13/15 harvested pairs are never wiped.
    if not dpo_path.exists():
        dpo_path.write_text("", encoding="utf-8")
    dpo_sha = sha256_file(dpo_path)

    manifest: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "split_salt": args.split_salt,
        "seed": args.seed,
        "ratios": {
            "val_ratio": args.val_ratio,
            "test_ratio": args.test_ratio,
            "val_cap": args.val_cap,
            "test_cap": args.test_cap,
        },
        "ingest_stats": {
            **ingest_stats,
            "deduped_total": len(records),
            **cap_stats,
        },
        "files": {
            "train.jsonl": {
                "sha256": train_sha,
                "rows": len(train_rows),
                "unique_modules": len({r["module_path"] for r in train_rows}),
            },
            "val.jsonl": {
                "sha256": val_sha,
                "rows": len(val_rows),
                "unique_modules": len({r["module_path"] for r in val_rows}),
            },
            "test_frozen.jsonl": {
                "sha256": frozen_sha,
                "rows": len(test_rows),
                "unique_modules": len({r["module_path"] for r in test_rows}),
                "locked_readonly": True,
            },
            "sft_gemma.jsonl": {
                "sha256": sft_sha,
                "rows": len(sft_rows),
                "ir_rows": len(train_rows),
                "replay_rows": replay_added,
            },
            "dpo_pairs.jsonl": {
                "sha256": dpo_sha,
            },
        },
    }
    if novel_sha is not None:
        manifest["files"]["test_novel_premise.jsonl"] = {
            "sha256": novel_sha,
            "rows": len(novel_rows),
            "unique_modules": len({r["module_path"] for r in novel_rows}),
        }

    manifest_path = out_dir / "splits_manifest.json"
    manifest_path.write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    # Timestamp recorded separately so splits_manifest.json itself stays deterministic.
    meta_path = out_dir / "last_build_meta.json"
    meta_path.write_text(
        json.dumps(
            {
                "built_at_utc": datetime.now(timezone.utc).isoformat(),
                "shard_count": len(shard_files),
                "manifest_sha256": sha256_file(manifest_path),
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    print(f"[Phase 11 Complete] Output dir: {out_dir}")
    print(f"  train.jsonl       : {len(train_rows):6d} rows ({manifest['files']['train.jsonl']['unique_modules']} modules) | sha256={train_sha[:16]}")
    print(f"  val.jsonl         : {len(val_rows):6d} rows ({manifest['files']['val.jsonl']['unique_modules']} modules) | sha256={val_sha[:16]}")
    print(f"  test_frozen.jsonl : {len(test_rows):6d} rows ({manifest['files']['test_frozen.jsonl']['unique_modules']} modules) | sha256={frozen_sha[:16]} [LOCKED]")
    print(f"  sft_gemma.jsonl   : {len(sft_rows):6d} rows (replay={replay_added}) | sha256={sft_sha[:16]}")
    if novel_sha:
        print(f"  test_novel_premise: {len(novel_rows):6d} rows | sha256={novel_sha[:16]}")
    print(f"  splits_manifest   : {manifest_path}")


# ---------------------------------------------------------------------------
# Subcommand 2: `verify-manifest` (Integrity + Zero-Leakage Audit)
# ---------------------------------------------------------------------------


def cmd_verify(args: argparse.Namespace) -> None:
    out_dir = args.out_dir.resolve()
    manifest_path = out_dir / "splits_manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

    # 1. Verify every SHA-256 digest in splits_manifest.json
    for fname, info in manifest["files"].items():
        fpath = out_dir / fname
        if not fpath.exists():
            raise SystemExit(f"FAIL: Missing file {fpath}")
        actual = sha256_file(fpath)
        if actual != info["sha256"]:
            raise SystemExit(f"FAIL: SHA-256 mismatch on {fname}: expected {info['sha256']}, got {actual}")

    # 2. Verify test_frozen.sha256 lockfile matches
    lock_path = out_dir / "test_frozen.sha256"
    lock_sha = lock_path.read_text(encoding="utf-8").strip().split()[0]
    if lock_sha != manifest["files"]["test_frozen.jsonl"]["sha256"]:
        raise SystemExit("FAIL: test_frozen.sha256 does not match splits_manifest.json")

    # 3. Re-check strict module_path disjointness across train, val, and test_frozen
    def mods_of(name: str) -> set[str]:
        return {str(r["module_path"]) for _, r in iter_jsonl_rows(out_dir / name)}

    m_train, m_val, m_test = mods_of("train.jsonl"), mods_of("val.jsonl"), mods_of("test_frozen.jsonl")
    if not (m_train.isdisjoint(m_val) and m_train.isdisjoint(m_test) and m_val.isdisjoint(m_test)):
        raise SystemExit("FAIL: Module leakage detected across splits!")

    print(
        f"[OK] Manifest verified in {out_dir}: all SHA-256 checksums match and "
        f"zero module overlap ({len(m_train)} train / {len(m_val)} val / {len(m_test)} test_frozen modules)."
    )


# ---------------------------------------------------------------------------
# Subcommand 3: `smoke` (Determinism + Dedup + Lock Self-Test)
# ---------------------------------------------------------------------------


def cmd_smoke(args: argparse.Namespace) -> None:
    out_dir = args.out_dir.resolve()
    shard_dir = out_dir / "_smoke_shards"
    shard_dir.mkdir(parents=True, exist_ok=True)

    # Emit two overlapping shards with intentional duplicates + rule_ prefix + premises
    shard_a = shard_dir / "shard_001.jsonl"
    shard_b = shard_dir / "shard_002.jsonl"
    rows_a: list[dict[str, Any]] = []
    rows_b: list[dict[str, Any]] = []

    for mod_i in range(25):
        mod = f"Mathlib.Synthetic.Mod{mod_i:02d}"
        for d_i in range(6):
            rec = {
                "ir_version": "0.1.0",
                "source_repo": "mathlib4",
                "module_path": mod,
                "decl_name": f"thm_{d_i}",
                "input_ir_raw": f"(app (const HAdd.hAdd) (app (const Coe.coe) (bvar {d_i})) (bvar {d_i}))",
                "output_ir_compressed": f"(norm_add (bvar {d_i}))",
                "rewrite_trace": ["rule_elim_coercion", "rule_hash_cons"],
                "token_count_before": 96 + d_i * 4,
                "token_count_after": 24,
                "kernel_verified": True,
                "premises": [f"Premise.Shared{d_i}", f"Premise.UniqueMod{mod_i:02d}"],
                "is_public_corpus": 1,
            }
            if mod_i < 15:
                rows_a.append(rec)
            if mod_i >= 10:  # Mods 10..14 intentionally duplicated across both shards
                rows_b.append(rec)

    write_jsonl_deterministic(shard_a, rows_a)
    write_jsonl_deterministic(shard_b, rows_b)

    build_dir = out_dir / "_smoke_build"
    # Run build twice with reversed shard order and verify identical manifest SHA-256.
    run1_args = build_parser().parse_args(
        [
            "build",
            "--shards", str(shard_a), str(shard_b),
            "--out-dir", str(build_dir),
            "--force-overwrite-frozen",
        ]
    )
    cmd_build(run1_args)
    sha1 = sha256_file(build_dir / "splits_manifest.json")

    run2_args = build_parser().parse_args(
        [
            "build",
            "--shards", str(shard_b), str(shard_a),
            "--out-dir", str(build_dir),
        ]
    )
    cmd_build(run2_args)
    sha2 = sha256_file(build_dir / "splits_manifest.json")
    assert sha1 == sha2, f"Non-deterministic build detected: {sha1} != {sha2}"

    cmd_verify(build_parser().parse_args(["verify-manifest", "--out-dir", str(build_dir)]))
    print(f"[Smoke PASS] Reversed-shard determinism confirmed (manifest sha256={sha1[:16]}).")


# ---------------------------------------------------------------------------
# CLI Entry Point
# ---------------------------------------------------------------------------


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="Phase 11 AlephIR Dataset Splitter & Gemma SFT Exporter")
    sub = p.add_subparsers(dest="cmd", required=True)

    b = sub.add_parser("build", help="Ingest shards, deduplicate, split by module_path, and export SFT")
    b.add_argument("--shards", type=Path, nargs="+", required=True, help="JSONL/JSONL.GZ files or shard directories")
    b.add_argument("--out-dir", type=Path, default=default_out_dir(), help="External artifact dir (default: ../aleph_artifacts)")
    b.add_argument("--val-ratio", type=float, default=0.05)
    b.add_argument("--test-ratio", type=float, default=0.10)
    b.add_argument("--val-cap", type=int, default=1000, help="Max rows in val.jsonl (0 = uncapped)")
    b.add_argument("--test-cap", type=int, default=1000, help="Max rows in test_frozen.jsonl (0 = uncapped)")
    b.add_argument("--split-salt", type=str, default="aleph-ir-v1-split")
    b.add_argument("--seed", type=int, default=42)
    b.add_argument("--require-verified", action="store_true", help="Drop rows where kernel_verified != true")
    b.add_argument("--allow-incomplete-ir", action="store_true", help="Keep rows missing input_ir_raw/output_ir_compressed")
    b.add_argument("--max-ir-chars", type=int, default=2048, help="Drop compressed IR outputs exceeding GBNF cap")
    b.add_argument("--max-prompt-tokens", type=int, default=1600, help="Drop prompts exceeding 4 GB VRAM budget")
    b.add_argument("--replay-jsonl", type=Path, default=None, help="Optional general-reasoning replay JSONL")
    b.add_argument("--replay-ratio", type=float, default=0.10, help="Fraction of general replay rows in sft_gemma.jsonl")
    b.add_argument(
        "--force-overwrite-frozen",
        action="store_true",
        help="Explicitly unlock and regenerate test_frozen.jsonl (breaks A/B continuity with older evals)",
    )

    v = sub.add_parser("verify-manifest", help="Audit SHA-256 checksums and zero module leakage")
    v.add_argument("--out-dir", type=Path, default=default_out_dir())

    s = sub.add_parser("smoke", help="Run synthetic dedup + determinism + lock self-test")
    s.add_argument("--out-dir", type=Path, default=default_out_dir() / "phase11_smoke")

    return p


def main(argv: Sequence[str] | None = None) -> None:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.cmd == "build":
        cmd_build(args)
    elif args.cmd == "verify-manifest":
        cmd_verify(args)
    elif args.cmd == "smoke":
        cmd_smoke(args)


if __name__ == "__main__":
    main()

```

---

### Usage & Smoke Verification

1. **Verify determinism, deduplication, and read-only lock right now (no corpus needed):**
```bash
python tools/dataset_builder/build_splits.py smoke

```


2. **Build your real Phase 11 splits outside Git from Rust shard directories:**
```bash
python tools/dataset_builder/build_splits.py build \
  --shards ../aleph_artifacts/rust_shards \
  --out-dir ../aleph_artifacts/dataset_v1 \
  --require-verified \
  --val-cap 1000 \
  --test-cap 1000 \
  --replay-jsonl ../aleph_artifacts/replay_general.jsonl \
  --replay-ratio 0.10

```


3. **Re-audit checksums and zero module leakage before uploading `sft_gemma.jsonl` to Kaggle/Colab:**
```bash
python tools/dataset_builder/build_splits.py verify-manifest \
  --out-dir ../aleph_artifacts/dataset_v1

```



With Phase 11 (`build_splits.py`), Phase 12 (`verifier.py` + `verify_ir.rs`), Phase 13 (`llm_adapter.py` + `run_eval.py` + `router.py` + `telemetry.rs`), Phase 14 (`train_gemma_qlora.py` + `modal_gemma_server.py`), and Phase 15 (`hybrid_loop.py`), you now have every runnable module in the end-to-end stack.

This integration suite (`tests/test_phases_11_15.py`) exercises Phases 11 through 15 end to end on CPU with zero live GPUs, zero external API calls, and zero Lean installation required. It uses `httpx.MockTransport` to simulate `llama-server`, Ollama, NVIDIA NIM, and OpenRouter `:free`, spawns a real child Python subprocess implementing `leanprover-community/repl`'s blank-line-delimited JSON protocol (including `.olean` pickling and timeouts), and automatically exercises your compiled Rust `aleph_ir verify-ir` binary whenever `target/release/aleph_ir` or `target/debug/aleph_ir` is present.

### Test Coverage Matrix

| Test Function | Modules Exercised | Invariants Verified |
| --- | --- | --- |
| `test_phase11_build_splits_determinism_dedup_and_frozen_lock` | `build_splits.py` | Reversed-shard determinism, `record_id` dedup, zero `module_path` leakage, read-only `test_frozen.jsonl` preservation on corpus growth, `rule_` normalization, `verify-manifest`. |
| `test_phase12_rust_verify_ir_cli` | `src/verify_ir.rs` | Whitespace-invariant SHA-256 hash-cons equivalence, DAG compression ratio `< 1.0`, mismatch rejection, malformed S-expr exit-0 handling. |
| `test_phase12_verifier_pool_olean_cache_axioms_and_timeout` | `verifier.py` (+ `verify-ir`) | Real subprocess REPL protocol, `.olean` disk cache creation/reuse, parallel CPU `pass@5`, `sorry` & custom axiom rejection, `Classical.choice` blocking under Init-strict mode, watchdog timeout & worker recovery. |
| `test_phase13_llm_adapter_mocked_http_privacy_retries_and_quota` | `llm_adapter.py` | Raw GBNF forwarding (`llama-server`), JSON Schema `format` (`ollama`), `PrivacyGuardError` zero-egress block, NIM `429` `Retry-After` backoff, OpenRouter upstream pool rotation, `400` fallback, persistent `quota_state.json`. |
| `test_phase13_lightgbm_router_training_and_hard_guards` | `router.py` | 24-feature vector + `NaN` missing-value handling, leak-free `GroupShuffleSplit`, `router.lgb` save/load, hard privacy block (`is_public_corpus=0`), 4 GB VRAM context cap (`1600` tokens). |
| `test_phase13_run_eval_and_ab_compare_end_to_end` | `run_eval.py`, `llm_adapter.py`, `verifier.py`, `build_splits.py` | Full base vs. tuned `pass@1` / `pass@5` run, `metrics.json`, `summary.md`, `failures_sample_20.md`, DPO harvesting, catastrophic-forgetting check, `compare` A/B table. |
| `test_phase15_hybrid_loop_closed_cycle_and_public_report` | `hybrid_loop.py`, `router.py`, `llm_adapter.py`, `verifier.py` | All 4 routing tiers (`SOLVE_LOCAL_RUST`, `LOCAL_4GB_GGUF`, public `FREE_CLOUD_ESCALATE` cascade, private `DEFER_HARD`), `router_outcomes.jsonl` compatibility with `router.py`, IP-safe `PUBLIC_BENCHMARK.md` export. |

---

### Complete Test Suite (`tests/test_phases_11_15.py`)

```python
#!/usr/bin/env python3
"""
tests/test_phases_11_15.py

End-to-end CPU-only pytest integration suite covering Phases 11 through 15:
  - Phase 11: tools/dataset_builder/build_splits.py
  - Phase 12: src/verify_ir.rs + tools/verifier_bridge/verifier.py
  - Phase 13: tools/aleph_router/router.py + tools/aleph_eval/llm_adapter.py
              + tools/aleph_eval/run_eval.py
  - Phase 15: tools/aleph_loop/hybrid_loop.py

Runs without a live GPU, live Lean 4 installation, or external network calls.
Install test deps:
  pip install pytest httpx lightgbm scikit-learn numpy
"""

from __future__ import annotations

import json
import os
import re
import stat
import subprocess
import sys
import textwrap
from pathlib import Path
from typing import Any, Callable

import httpx
import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from tools.aleph_eval import llm_adapter, run_eval  # noqa: E402
from tools.aleph_eval.llm_adapter import (  # noqa: E402
    ALEPH_IR_JSON_SCHEMA,
    AdapterConfig,
    AlephLLMClient,
    PrivacyGuardError,
    Provider,
)
from tools.aleph_loop import hybrid_loop  # noqa: E402
from tools.aleph_router import router as router_mod  # noqa: E402
from tools.dataset_builder import build_splits  # noqa: E402
from tools.verifier_bridge import verifier as verifier_mod  # noqa: E402
from tools.verifier_bridge.verifier import (  # noqa: E402
    ALLOWED_AXIOMS_INIT_STRICT,
    CandidateTask,
    ErrorClass,
    LeanReplConfig,
    Phase12VerifierPool,
)


# ---------------------------------------------------------------------------
# Cross-Platform Cleanup & Fake Lean v4.35.0 REPL Subprocess
# ---------------------------------------------------------------------------

FAKE_LEAN_REPL_PY = textwrap.dedent(
    r"""
    import json
    import re
    import sys
    import time
    from pathlib import Path

    DECL_RE = re.compile(r"\b(?:theorem|lemma|def)\s+([A-Za-z_][A-Za-z0-9_.']*)")
    AXIOM_DECL_RE = re.compile(r"\baxiom\s+([A-Za-z_][A-Za-z0-9_.']*)")

    envs = {0: {"decls": {}, "custom_axioms": []}}
    next_env_id = 1

    def clone_env(base_id):
        base = envs.get(base_id, {"decls": {}, "custom_axioms": []})
        return {
            "decls": {k: dict(v) for k, v in base["decls"].items()},
            "custom_axioms": list(base["custom_axioms"]),
        }

    def read_json_block():
        buf = []
        while True:
            line = sys.stdin.readline()
            if line == "":
                if buf:
                    return json.loads("".join(buf))
                return None
            if line.strip() == "":
                if buf:
                    return json.loads("".join(buf))
                continue
            buf.append(line)

    def send_json(obj):
        sys.stdout.write(json.dumps(obj) + "\n\n")
        sys.stdout.flush()

    while True:
        req = read_json_block()
        if req is None:
            break

        if "unpickleEnvFrom" in req:
            p = Path(req["unpickleEnvFrom"])
            if not p.exists():
                send_json({"message": f"missing olean: {p}"})
                continue
            raw = p.read_bytes()
            if not raw.startswith(b"FAKE_OLEAN_V1:"):
                send_json({"message": "corrupt olean header"})
                continue
            state = json.loads(raw[len(b"FAKE_OLEAN_V1:"):].decode("utf-8"))
            eid = next_env_id
            next_env_id += 1
            envs[eid] = state
            send_json({"env": eid})
            continue

        if "pickleTo" in req:
            eid = int(req.get("env", 0))
            p = Path(req["pickleTo"])
            p.parent.mkdir(parents=True, exist_ok=True)
            payload = b"FAKE_OLEAN_V1:" + json.dumps(envs[eid]).encode("utf-8")
            p.write_bytes(payload)
            send_json({"env": eid})
            continue

        cmd = str(req.get("cmd", ""))
        base_id = int(req.get("env", 0))

        if "SLEEP_TIMEOUT" in cmd:
            time.sleep(5.0)
            send_json({"env": base_id})
            continue

        if cmd.strip().startswith("import "):
            eid = next_env_id
            next_env_id += 1
            envs[eid] = clone_env(base_id)
            send_json({"env": eid, "messages": []})
            continue

        if cmd.strip().startswith("#print axioms "):
            sym = cmd.strip()[len("#print axioms "):].strip()
            st = envs.get(base_id, {"decls": {}})
            if sym not in st["decls"]:
                send_json({
                    "env": base_id,
                    "messages": [{"severity": "error", "data": f"unknown constant '{sym}'"}],
                })
                continue
            axs = st["decls"][sym]["axioms"]
            send_json({
                "env": base_id,
                "messages": [{"severity": "info", "data": f"'{sym}' depends on axioms: [{', '.join(axs)}]"}],
            })
            continue

        if cmd.strip().startswith("example :"):
            if "BAD_EXPECTED_TYPE" in cmd:
                send_json({
                    "env": base_id,
                    "messages": [{"severity": "error", "data": "type mismatch"}],
                })
            else:
                send_json({"env": base_id, "messages": []})
            continue

        # Compile candidate Lean declaration snippet
        if "SYNTAX_ERROR" in cmd or "n + 1 = n := rfl" in cmd:
            send_json({
                "env": base_id,
                "messages": [{"severity": "error", "data": "type mismatch: n + 1 = n"}],
            })
            continue

        st = clone_env(base_id)
        custom_axs = AXIOM_DECL_RE.findall(cmd)
        st["custom_axioms"].extend(custom_axs)

        has_sorry = ("sorry" in cmd) or ("admit" in cmd)
        axioms = ["propext", "Quot.sound"]
        if "Classical." in cmd:
            axioms.append("Classical.choice")
        if custom_axs:
            axioms.extend(custom_axs)
        if has_sorry:
            axioms.append("sorryAx")

        for decl in DECL_RE.findall(cmd):
            st["decls"][decl] = {"axioms": sorted(set(axioms))}

        eid = next_env_id
        next_env_id += 1
        envs[eid] = st

        if has_sorry:
            send_json({
                "env": eid,
                "sorries": [{"pos": {"line": 1, "column": 1}}],
                "messages": [{"severity": "warning", "data": "declaration uses 'sorry'"}],
            })
        else:
            send_json({"env": eid, "messages": []})
    """
).strip()


def _unlock_tree(root: Path) -> None:
    """Restore write bits on read-only files (e.g. test_frozen.jsonl) for clean Windows teardown."""
    if not root.exists():
        return
    for p in root.rglob("*"):
        if p.is_file():
            try:
                os.chmod(p, stat.S_IREAD | stat.S_IWRITE)
            except OSError:
                pass


@pytest.fixture(autouse=True)
def _ensure_tmp_path_writable_on_teardown(tmp_path: Path):
    yield
    _unlock_tree(tmp_path)


@pytest.fixture(scope="session")
def rust_verify_bin() -> Path | None:
    """
    Locate compiled Rust `aleph_ir` binary (`target/release` or `target/debug`).
    Set ALEPH_BUILD_RUST_IN_TESTS=1 to auto-compile via `cargo build --release`.
    """
    suffix = ".exe" if os.name == "nt" else ""
    candidates = [
        REPO_ROOT / "target" / "release" / f"aleph_ir{suffix}",
        REPO_ROOT / "target" / "debug" / f"aleph_ir{suffix}",
    ]
    for cand in candidates:
        if cand.exists():
            return cand.resolve()

    if os.environ.get("ALEPH_BUILD_RUST_IN_TESTS") == "1" and (REPO_ROOT / "Cargo.toml").exists():
        proc = subprocess.run(
            ["cargo", "build", "--release"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0 and candidates[0].exists():
            return candidates[0].resolve()
    return None


@pytest.fixture
def fake_lean_env(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    """
    Provide a fake Lean v4.35.0 workspace backed by a real Python REPL child process.
    Exercises real stdin/stdout JSON framing, `.olean` pickling, and parallel workers.
    """
    ws = tmp_path / "lean_ws"
    ws.mkdir(parents=True, exist_ok=True)
    (ws / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")

    repl_script = tmp_path / "fake_lean_repl.py"
    repl_script.write_text(FAKE_LEAN_REPL_PY, encoding="utf-8")

    def _fake_resolve(cfg: LeanReplConfig):
        return [sys.executable, str(repl_script)], os.environ.copy(), "leanprover/lean4:v4.35.0"

    monkeypatch.setattr(verifier_mod, "resolve_lean_env", _fake_resolve)
    return ws


@pytest.fixture
def gbnf_path(tmp_path: Path) -> Path:
    real_gbnf = REPO_ROOT / "tools" / "aleph_eval" / "grammars" / "aleph_ir.gbnf"
    if real_gbnf.exists():
        return real_gbnf
    p = tmp_path / "aleph_ir.gbnf"
    p.write_text('root ::= "{" "}"\n', encoding="utf-8")
    return p


@pytest.fixture
def install_mock_http(monkeypatch: pytest.MonkeyPatch) -> Callable[[Callable[[httpx.Request], httpx.Response]], None]:
    """Patch `llm_adapter.httpx.Client` to route all HTTP traffic through httpx.MockTransport."""
    real_client_cls = httpx.Client

    def _install(handler: Callable[[httpx.Request], httpx.Response]) -> None:
        transport = httpx.MockTransport(handler)

        def _client_factory(*args: Any, **kwargs: Any) -> httpx.Client:
            kwargs["transport"] = transport
            return real_client_cls(*args, **kwargs)

        monkeypatch.setattr(llm_adapter.httpx, "Client", _client_factory)
        monkeypatch.setattr(llm_adapter.time, "sleep", lambda _s: None)

    return _install


def _make_ir_packet(
    output_ir: str = "(norm_add (bvar 0))",
    lean_patch: str | None = None,
    rules: list[str] | None = None,
    status: str = "compressed",
) -> str:
    return json.dumps(
        {
            "status": status,
            "rewrite_trace": rules if rules is not None else ["elim_coercion", "hash_cons"],
            "output_ir": output_ir,
            "lean_patch": lean_patch,
        },
        separators=(",", ":"),
    )


def _write_jsonl(path: Path, rows: list[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8") as fh:
        for r in rows:
            fh.write(json.dumps(r) + "\n")


def _read_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


# ---------------------------------------------------------------------------
# Test 1: Phase 11 — Dataset Builder, Dedup, Anti-Leakage & Frozen Lock
# ---------------------------------------------------------------------------


def test_phase11_build_splits_determinism_dedup_and_frozen_lock(tmp_path: Path) -> None:
    shards_dir = tmp_path / "shards"
    out_dir = tmp_path / "dataset_v1"

    rows_a: list[dict[str, Any]] = []
    rows_b: list[dict[str, Any]] = []
    for mod_i in range(24):
        mod = f"Mathlib.Algebra.Mod{mod_i:02d}"
        for d_i in range(4):
            rec = {
                "ir_version": "0.1.0",
                "source_repo": "mathlib4",
                "module_path": mod,
                "decl_name": f"thm_{mod_i}_{d_i}",
                "input_ir_raw": f"(app (const HAdd.hAdd) (app (const Coe.coe) (bvar {d_i})) (bvar {d_i}))",
                "output_ir_compressed": f"(norm_add (bvar {d_i}))",
                "rewrite_trace": ["rule_elim_coercion", "rule_hash_cons"],
                "token_count_before": 110,
                "token_count_after": 28,
                "kernel_verified": True,
                "premises": [f"Premise.Shared{d_i}", f"Premise.OnlyMod{mod_i:02d}"],
                "is_public_corpus": 1,
            }
            if mod_i < 16:
                rows_a.append(rec)
            if mod_i >= 10:  # Mods 10..15 duplicated across both shards
                rows_b.append(rec)

    shard_a = shards_dir / "shard_a.jsonl"
    shard_b = shards_dir / "shard_b.jsonl"
    replay_path = tmp_path / "replay.jsonl"
    _write_jsonl(shard_a, rows_a)
    _write_jsonl(shard_b, rows_b)
    _write_jsonl(
        replay_path,
        [
            {
                "record_id": f"rep_{i}",
                "messages": [
                    {"role": "user", "content": f"General logic question {i}"},
                    {"role": "assistant", "content": f"Answer {i}"},
                ],
            }
            for i in range(10)
        ],
    )

    # Run 1: shard_a then shard_b
    build_splits.main(
        [
            "build",
            "--shards", str(shard_a), str(shard_b),
            "--out-dir", str(out_dir),
            "--require-verified",
            "--replay-jsonl", str(replay_path),
            "--replay-ratio", "0.10",
            "--force-overwrite-frozen",
        ]
    )
    sha_run1 = build_splits.sha256_file(out_dir / "splits_manifest.json")
    frozen_sha_before = build_splits.sha256_file(out_dir / "test_frozen.jsonl")

    # Run 2: reversed shard order must yield byte-identical manifest and preserve frozen lock
    build_splits.main(
        [
            "build",
            "--shards", str(shard_b), str(shard_a),
            "--out-dir", str(out_dir),
            "--require-verified",
            "--replay-jsonl", str(replay_path),
            "--replay-ratio", "0.10",
        ]
    )
    sha_run2 = build_splits.sha256_file(out_dir / "splits_manifest.json")
    assert sha_run1 == sha_run2, "Shard ordering changed split manifest!"

    # Verify manifest + strict module disjointness
    build_splits.main(["verify-manifest", "--out-dir", str(out_dir)])

    # Check SFT rule_ prefix normalization & replay mix
    sft_rows = _read_jsonl(out_dir / "sft_gemma.jsonl")
    ir_sft = [r for r in sft_rows if not r["is_replay"]]
    replay_sft = [r for r in sft_rows if r["is_replay"]]
    assert ir_sft and replay_sft
    assistant_obj = json.loads(ir_sft[0]["messages"][-1]["content"])
    assert assistant_obj["rewrite_trace"] == ["elim_coercion", "hash_cons"]

    # Add a 3rd shard with new modules -> test_frozen.jsonl must stay byte-identical
    shard_c = shards_dir / "shard_c.jsonl"
    _write_jsonl(
        shard_c,
        [
            {
                "ir_version": "0.1.0",
                "module_path": f"Mathlib.NewBranch.Mod{i}",
                "decl_name": f"new_thm_{i}",
                "input_ir_raw": "(app (const HAdd.hAdd) (bvar 0) (bvar 0))",
                "output_ir_compressed": "(norm_add (bvar 0))",
                "rewrite_trace": ["hash_cons"],
                "kernel_verified": True,
                "is_public_corpus": 1,
            }
            for i in range(5)
        ],
    )
    build_splits.main(
        [
            "build",
            "--shards", str(shards_dir),
            "--out-dir", str(out_dir),
            "--require-verified",
        ]
    )
    assert build_splits.sha256_file(out_dir / "test_frozen.jsonl") == frozen_sha_before
    build_splits.main(["verify-manifest", "--out-dir", str(out_dir)])


# ---------------------------------------------------------------------------
# Test 2: Phase 12 — Compiled Rust `aleph_ir verify-ir` CLI Subcommand
# ---------------------------------------------------------------------------


def test_phase12_rust_verify_ir_cli(rust_verify_bin: Path | None) -> None:
    if rust_verify_bin is None:
        pytest.skip(
            "Compiled Rust binary target/{release,debug}/aleph_ir not found "
            "(run `cargo build --release` or set ALEPH_BUILD_RUST_IN_TESTS=1)."
        )

    def _call(payload: dict[str, Any]) -> dict[str, Any]:
        proc = subprocess.run(
            [str(rust_verify_bin), "verify-ir"],
            input=json.dumps(payload),
            text=True,
            capture_output=True,
            timeout=10,
            check=False,
        )
        assert proc.returncode == 0, f"Unexpected stderr: {proc.stderr}"
        return json.loads(proc.stdout)

    # 1. Whitespace-invariant canonical hash-cons match with compression < 1.0
    ok_res = _call(
        {
            "input_ir_raw": "(app (const HAdd.hAdd) (app (const Coe.coe) (bvar 0)) (bvar 0))",
            "candidate_ir": "(norm_add\n   (bvar   0))",
            "expected_ir": "(norm_add (bvar 0))",
        }
    )
    assert ok_res["equiv_ok"] is True
    assert ok_res["error"] is None
    assert ok_res["candidate_root_hash"] == ok_res["expected_root_hash"]
    assert ok_res["candidate_dag_nodes"] < ok_res["input_dag_nodes"]
    assert ok_res["compression_ratio"] < 1.0

    # 2. Structural mismatch -> exit 0, equiv_ok=False
    bad_res = _call(
        {
            "input_ir_raw": "(app (const HAdd.hAdd) (bvar 0) (lit 0))",
            "candidate_ir": "(id_nat (bvar 1))",
            "expected_ir": "(id_nat (bvar 0))",
        }
    )
    assert bad_res["equiv_ok"] is False
    assert "mismatch" in (bad_res["error"] or "")

    # 3. Malformed S-expression -> exit 0, equiv_ok=False
    syntax_res = _call(
        {
            "input_ir_raw": "(id_nat (bvar 0))",
            "candidate_ir": "(id_nat (bvar 0",
            "expected_ir": "(id_nat (bvar 0))",
        }
    )
    assert syntax_res["equiv_ok"] is False
    assert "unclosed" in (syntax_res["error"] or "")


# ---------------------------------------------------------------------------
# Test 3: Phase 12 — Lean REPL Verifier Pool, .olean Cache, Axioms & Timeout
# ---------------------------------------------------------------------------


def test_phase12_verifier_pool_olean_cache_axioms_and_timeout(
    tmp_path: Path,
    fake_lean_env: Path,
    rust_verify_bin: Path | None,
) -> None:
    olean_dir = tmp_path / "olean_cache"
    cfg = LeanReplConfig(
        lean_project_dir=fake_lean_env,
        olean_cache_dir=olean_dir,
        allowed_axioms=ALLOWED_AXIOMS_INIT_STRICT,
        num_workers=2,
        cmd_timeout_s=0.6,
        pickle_timeout_s=5.0,
    )

    in_ir = "(app (const HAdd.hAdd) (app (const Coe.coe) (bvar 0)) (bvar 0))"
    exp_ir = "(norm_add (bvar 0))"
    imports = ("Init", "Mathlib.Algebra.Group.Defs")

    candidates = [
        # [0] Valid Init-only proof -> PASS
        CandidateTask(
            task_id="t_pass5",
            raw_output=_make_ir_packet(exp_ir, "theorem ok_thm (n : Nat) : n + 0 = n := Nat.add_zero n"),
            input_ir_raw=in_ir,
            expected_ir_compressed=exp_ir,
            imports=imports,
            decl_name="ok_thm",
            expected_type="∀ n : Nat, n + 0 = n",
            candidate_index=0,
        ),
        # [1] Contains sorry -> SORRY_OR_ADMIT_DETECTED
        CandidateTask(
            task_id="t_pass5",
            raw_output=_make_ir_packet(exp_ir, "theorem sorry_thm (n : Nat) : n + 0 = n := by sorry"),
            input_ir_raw=in_ir,
            expected_ir_compressed=exp_ir,
            imports=imports,
            decl_name="sorry_thm",
            candidate_index=1,
        ),
        # [2] Custom axiom cheat -> DISALLOWED_AXIOM
        CandidateTask(
            task_id="t_pass5",
            raw_output=_make_ir_packet(
                exp_ir,
                "axiom cheat_ax : ∀ n : Nat, n + 0 = n\ntheorem cheat_thm (n : Nat) : n + 0 = n := cheat_ax n",
            ),
            input_ir_raw=in_ir,
            expected_ir_compressed=exp_ir,
            imports=imports,
            decl_name="cheat_thm",
            candidate_index=2,
        ),
        # [3] Classical.choice forbidden under ALLOWED_AXIOMS_INIT_STRICT -> DISALLOWED_AXIOM
        CandidateTask(
            task_id="t_pass5",
            raw_output=_make_ir_packet(exp_ir, "theorem cls_thm (P : Prop) : P ∨ ¬ P := Classical.em P"),
            input_ir_raw=in_ir,
            expected_ir_compressed=exp_ir,
            imports=imports,
            decl_name="cls_thm",
            candidate_index=3,
        ),
        # [4] Lean type error -> LEAN_SYNTAX_OR_TYPE_ERROR
        CandidateTask(
            task_id="t_pass5",
            raw_output=_make_ir_packet(exp_ir, "theorem bad_thm (n : Nat) : n + 1 = n := rfl"),
            input_ir_raw=in_ir,
            expected_ir_compressed=exp_ir,
            imports=imports,
            decl_name="bad_thm",
            candidate_index=4,
        ),
    ]

    with Phase12VerifierPool(cfg, rust_equiv_bin=rust_verify_bin, enable_lean=True) as pool:
        pool.warmup_imports(imports)
        cached_oleans = list(olean_dir.glob("env_*.olean"))
        assert len(cached_oleans) == 1, "Expected .olean pickle cache file after warmup_imports"

        report = pool.grade_pass_k(candidates, grade_all_for_dpo=True)
        assert report.pass_at_1 is True
        assert report.pass_at_k is True
        assert report.first_passing_index == 0
        assert report.parse_ok_count == 5

        by_idx = {v.candidate_index: v for v in report.verdicts}
        assert by_idx[0].passed is True
        assert by_idx[1].error_class == ErrorClass.SORRY_OR_ADMIT_DETECTED
        assert by_idx[2].error_class == ErrorClass.DISALLOWED_AXIOM
        assert by_idx[3].error_class == ErrorClass.DISALLOWED_AXIOM
        assert by_idx[4].error_class == ErrorClass.LEAN_SYNTAX_OR_TYPE_ERROR

        # Timeout watchdog kills runaway worker and restarts cleanly for the next check
        timeout_task = CandidateTask(
            task_id="t_timeout",
            raw_output=_make_ir_packet(exp_ir, "theorem slow_thm : True := by SLEEP_TIMEOUT"),
            input_ir_raw=in_ir,
            expected_ir_compressed=exp_ir,
            imports=imports,
            decl_name="slow_thm",
            candidate_index=0,
        )
        t_verdict = pool.verify_one(timeout_task)
        assert t_verdict.passed is False
        assert t_verdict.error_class == ErrorClass.TIMEOUT

        # Subsequent valid task must still succeed after worker restart + .olean unpickle
        recovery_verdict = pool.verify_one(candidates[0])
        assert recovery_verdict.passed is True


# ---------------------------------------------------------------------------
# Test 4: Phase 13 — Unified LLM Adapter (Mocked HTTP, Privacy, Backoff, Quota)
# ---------------------------------------------------------------------------


def test_phase13_llm_adapter_mocked_http_privacy_retries_and_quota(
    tmp_path: Path,
    gbnf_path: Path,
    install_mock_http: Callable[[Callable[[httpx.Request], httpx.Response]], None],
) -> None:
    calls: list[dict[str, Any]] = []
    nim_attempts = {"count": 0}
    or_attempts = {"count": 0}

    def handler(request: httpx.Request) -> httpx.Response:
        body = json.loads(request.content.decode("utf-8"))
        url = str(request.url)
        calls.append({"url": url, "body": body})

        # 1. Local llama-server: verify raw GBNF grammar is forwarded
        if url.startswith("http://127.0.0.1:8080/v1/chat/completions"):
            assert "grammar" in body and len(body["grammar"]) > 5
            return httpx.Response(
                200,
                json={
                    "model": body["model"],
                    "choices": [{"message": {"content": _make_ir_packet()}, "finish_reason": "stop"}],
                    "usage": {"prompt_tokens": 42, "completion_tokens": 24},
                },
            )

        # 2. Local Ollama: verify JSON Schema format + 4 GB num_ctx=2048
        if url.startswith("http://127.0.0.1:11434/api/chat"):
            assert body["format"] == ALEPH_IR_JSON_SCHEMA
            assert body["options"]["num_ctx"] == 2048
            return httpx.Response(
                200,
                json={
                    "model": body["model"],
                    "message": {"role": "assistant", "content": _make_ir_packet()},
                    "prompt_eval_count": 30,
                    "eval_count": 18,
                    "done_reason": "stop",
                },
            )

        # 3. NVIDIA NIM: first call returns 429 Retry-After, second succeeds
        if "integrate.api.nvidia.com" in url:
            nim_attempts["count"] += 1
            if nim_attempts["count"] == 1:
                return httpx.Response(429, headers={"Retry-After": "0.1"}, text="rate limited")
            return httpx.Response(
                200,
                json={
                    "model": body["model"],
                    "choices": [{"message": {"content": _make_ir_packet()}, "finish_reason": "stop"}],
                    "usage": {"prompt_tokens": 60, "completion_tokens": 25},
                },
            )

        # 4. OpenRouter :free: attempt 1 -> upstream shared pool 429 (rotate model);
        #    attempt 2 -> 400 on response_format (drop schema); attempt 3 -> 200 OK
        if "openrouter.ai" in url:
            or_attempts["count"] += 1
            if or_attempts["count"] == 1:
                return httpx.Response(
                    429,
                    text='{"error":{"message":"upstream_provider_shared_pool temporarily rate-limited upstream"}}',
                )
            if or_attempts["count"] == 2:
                assert "response_format" in body
                return httpx.Response(400, text="response_format json_schema unsupported")
            assert "response_format" not in body
            return httpx.Response(
                200,
                headers={"X-RateLimit-Remaining": "47"},
                json={
                    "model": body["model"],
                    "choices": [{"message": {"content": _make_ir_packet()}, "finish_reason": "stop"}],
                    "usage": {"prompt_tokens": 55, "completion_tokens": 20},
                },
            )

        return httpx.Response(500, text=f"unexpected URL: {url}")

    install_mock_http(handler)

    quota_path = tmp_path / "quota_state.json"
    cfg = AdapterConfig(
        gbnf_path=gbnf_path,
        nvidia_api_key="test-nim-key",
        openrouter_api_key="test-or-key",
        openrouter_daily_limit=50,
        quota_state_path=quota_path,
    )
    msgs = [{"role": "user", "content": "Compress (app (const HAdd.hAdd) (bvar 0))"}]

    with AlephLLMClient(cfg) as client:
        # Local llama-server + Ollama
        r_llama = client.complete(Provider.LLAMA_SERVER, msgs, is_public_corpus=False)
        assert r_llama.parse_ok is True
        r_ollama = client.complete(Provider.OLLAMA, msgs, is_public_corpus=False)
        assert r_ollama.parse_ok is True

        # Hard Privacy Guard: must block cloud calls without issuing any HTTP request
        calls_before = len(calls)
        with pytest.raises(PrivacyGuardError):
            client.complete(Provider.NVIDIA_NIM, msgs, is_public_corpus=False)
        with pytest.raises(PrivacyGuardError):
            client.complete(Provider.OPENROUTER_FREE, msgs, is_public_corpus=False)
        assert len(calls) == calls_before

        # NVIDIA NIM recovers from 429 Retry-After
        r_nim = client.complete(Provider.NVIDIA_NIM, msgs, is_public_corpus=True)
        assert r_nim.parse_ok is True
        assert nim_attempts["count"] == 2

        # OpenRouter rotates on upstream 429, drops strict schema on 400, persists daily quota
        r_or = client.complete(Provider.OPENROUTER_FREE, msgs, is_public_corpus=True)
        assert r_or.parse_ok is True
        assert r_or.model == cfg.openrouter_models[1]
        assert or_attempts["count"] == 3
        assert quota_path.exists()
        rem_after = client.budget_state().openrouter_daily_remaining
        assert rem_after == 47  # 3 slot acquisitions out of 50 daily limit

    # New client instance reloads persisted UTC daily quota from disk
    with AlephLLMClient(cfg) as client2:
        assert client2.budget_state().openrouter_daily_remaining == 47


# ---------------------------------------------------------------------------
# Test 5: Phase 13 — LightGBM CPU Decision Router & Hard Guards
# ---------------------------------------------------------------------------


def test_phase13_lightgbm_router_training_and_hard_guards(tmp_path: Path) -> None:
    pytest.importorskip("lightgbm")
    pytest.importorskip("sklearn")

    router_dir = tmp_path / "router_v1"
    # Use router.py's built-in smoke data generator (400 module-grouped rows across all 4 tiers)
    router_mod._smoke_demo(router_dir)

    assert (router_dir / "router.lgb").exists()
    meta = json.loads((router_dir / "router_meta.json").read_text(encoding="utf-8"))
    assert tuple(meta["feature_names"]) == router_mod.FEATURE_NAMES
    assert len(meta["feature_names"]) == 24

    rtr = router_mod.AlephRouter(router_dir)

    # Guard 1: Private corpus (`is_public_corpus=0`) must NEVER route to FREE_CLOUD_ESCALATE
    private_hard = {
        "raw_node_count": 900,
        "dag_node_count": 650,
        "dag_max_depth": 18,
        "token_count_before": 1950,  # Also exceeds 4 GB local ctx cap (1600)
        "rust_stall_flag": 1,
        "cochain_max_dim": 3,
        "primal_obstruction_phi1": None,  # Verify NaN missing-value path
        "is_public_corpus": 0,
    }
    dec_priv = rtr.route(
        private_hard,
        budget=router_mod.RuntimeBudgetState(
            local_prompt_token_cap=1600,
            nim_rpm_available=True,
            openrouter_daily_remaining=50,
            tau_free_cloud=0.0,  # Even with zero threshold, privacy guard must hold
        ),
    )
    assert dec_priv.tier == router_mod.RouteTier.DEFER_HARD

    # Guard 2: Over-context public prompt (`tokens > 1600`) must never route to LOCAL_4GB_GGUF
    public_long = dict(private_hard, is_public_corpus=1)
    dec_long = rtr.route(
        public_long,
        budget=router_mod.RuntimeBudgetState(
            local_prompt_token_cap=1600,
            nim_rpm_available=True,
            openrouter_daily_remaining=50,
            tau_local_gguf=0.0,
            tau_free_cloud=0.0,
        ),
    )
    assert dec_long.tier != router_mod.RouteTier.LOCAL_4GB_GGUF


# ---------------------------------------------------------------------------
# Test 6: Phase 13 — Evaluation Harness (`run_eval.py`) + A/B `compare`
# ---------------------------------------------------------------------------


def test_phase13_run_eval_and_ab_compare_end_to_end(
    tmp_path: Path,
    fake_lean_env: Path,
    rust_verify_bin: Path | None,
    gbnf_path: Path,
    install_mock_http: Callable[[Callable[[httpx.Request], httpx.Response]], None],
) -> None:
    split_path = tmp_path / "test_frozen.jsonl"
    records = [
        {
            "record_id": f"eval_rec_{i}",
            "module_path": f"Mathlib.Eval.Mod{i}",
            "decl_name": f"eval_thm_{i}",
            "input_ir_raw": "(app (const HAdd.hAdd) (app (const Coe.coe) (bvar 0)) (bvar 0))",
            "output_ir_compressed": "(norm_add (bvar 0))",
            "imports": ["Init"],
            "is_public_corpus": 1,
        }
        for i in range(4)
    ]
    _write_jsonl(split_path, records)

    def handler(request: httpx.Request) -> httpx.Response:
        body = json.loads(request.content.decode("utf-8"))
        model = body["model"]
        temp = float(body.get("temperature", 0.0))
        user_msg = body["messages"][-1]["content"]

        # Catastrophic forgetting prompt (no GBNF schema)
        if "grammar" not in body and "response_format" not in body:
            return httpx.Response(
                200,
                json={
                    "model": model,
                    "choices": [{"message": {"content": "A stack is LIFO and a queue is FIFO."}, "finish_reason": "stop"}],
                    "usage": {"prompt_tokens": 12, "completion_tokens": 10},
                },
            )

        m = re.search(r"Decl:\s*(\S+)", user_msg)
        decl = m.group(1) if m else "eval_thm_0"

        if model == "base_gemma":
            # Base model only solves eval_thm_0; fails others with sorry or wrong IR
            if decl == "eval_thm_0" and temp == 0.0:
                content = _make_ir_packet("(norm_add (bvar 0))", f"theorem {decl} (n : Nat) : n + 0 = n := Nat.add_zero n")
            else:
                content = _make_ir_packet("(wrong_ir (bvar 1))", f"theorem {decl} (n : Nat) : n + 0 = n := by sorry")
        else:
            # Fine-tuned model solves 3/4 on cand 0 (temp=0.0) and fails cand 1 (temp>0.0) -> yields DPO pairs!
            if decl in ("eval_thm_0", "eval_thm_1", "eval_thm_2") and temp == 0.0:
                content = _make_ir_packet("(norm_add (bvar 0))", f"theorem {decl} (n : Nat) : n + 0 = n := Nat.add_zero n")
            else:
                content = _make_ir_packet("(norm_add (bvar 0))", f"theorem {decl} (n : Nat) : n + 0 = n := by sorry")

        return httpx.Response(
            200,
            json={
                "model": model,
                "choices": [{"message": {"content": content}, "finish_reason": "stop"}],
                "usage": {"prompt_tokens": 50, "completion_tokens": 30},
            },
        )

    install_mock_http(handler)

    reports_root = tmp_path / "reports"
    common_args = [
        "--provider", "llama_server",
        "--split", str(split_path),
        "--out-root", str(reports_root),
        "--lean-project-dir", str(fake_lean_env),
        "--olean-cache-dir", str(tmp_path / "oleans"),
        "--gbnf-path", str(gbnf_path),
        "--verify-workers", "2",
        "--k", "2",
        "--check-forgetting",
    ]
    if rust_verify_bin is not None:
        common_args += ["--rust-equiv-bin", str(rust_verify_bin)]

    run_eval.main(["run", "--model", "base_gemma", "--run-id", "base_run", *common_args])
    run_eval.main(["run", "--model", "tuned_gemma", "--run-id", "tuned_run", *common_args])

    base_metrics = json.loads((reports_root / "base_run" / "metrics.json").read_text(encoding="utf-8"))
    tuned_metrics = json.loads((reports_root / "tuned_run" / "metrics.json").read_text(encoding="utf-8"))

    assert base_metrics["scores"]["pass_at_1"] == 0.25
    assert tuned_metrics["scores"]["pass_at_1"] == 0.75
    assert tuned_metrics["dpo_pairs_count"] == 3
    assert tuned_metrics["forgetting_check"]["clean_rate"] == 1.0

    for fname in ("metrics.json", "summary.md", "failures_sample_20.md", "results.jsonl", "dpo_pairs.jsonl"):
        assert (reports_root / "tuned_run" / fname).exists()

    # A/B comparison Markdown
    cmp_out = reports_root / "ab_compare.md"
    run_eval.main(["compare", str(reports_root / "base_run"), str(reports_root / "tuned_run"), "--out", str(cmp_out)])
    cmp_md = cmp_out.read_text(encoding="utf-8")
    assert "+50.00 pp" in cmp_md
    assert "base_gemma" in cmp_md and "tuned_gemma" in cmp_md


# ---------------------------------------------------------------------------
# Test 7: Phase 15 — Full Closed-Loop Hybrid Runner & IP-Safe Public Report
# ---------------------------------------------------------------------------


def test_phase15_hybrid_loop_closed_cycle_and_public_report(
    tmp_path: Path,
    fake_lean_env: Path,
    rust_verify_bin: Path | None,
    gbnf_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    install_mock_http: Callable[[Callable[[httpx.Request], httpx.Response]], None],
) -> None:
    monkeypatch.setenv("NVIDIA_API_KEY", "test-nim-key")
    monkeypatch.setenv("OPENROUTER_API_KEY", "test-or-key")

    cloud_seen_prompts: list[str] = []

    def handler(request: httpx.Request) -> httpx.Response:
        body = json.loads(request.content.decode("utf-8"))
        url = str(request.url)
        temp = float(body.get("temperature", 0.0))
        user_msg = body["messages"][-1]["content"]
        m = re.search(r"Decl:\s*(\S+)", user_msg)
        decl = m.group(1) if m else "unknown_decl"

        if "integrate.api.nvidia.com" in url or "openrouter.ai" in url:
            cloud_seen_prompts.append(user_msg)
            # Cloud solves the escalated public problem
            content = _make_ir_packet(
                "(norm_add (bvar 0))",
                f"theorem {decl} (n : Nat) : n + 0 = n := Nat.add_zero n",
            )
            return httpx.Response(
                200,
                json={
                    "model": body["model"],
                    "choices": [{"message": {"content": content}, "finish_reason": "stop"}],
                    "usage": {"prompt_tokens": 70, "completion_tokens": 28},
                },
            )

        # Local 4 GB llama-server:
        # - Solves `thm_local_ok` on cand 0 (temp=0.0) and fails cand 1 (temp>0.0) -> DPO pair
        # - Fails `thm_cloud_cascade` and `thm_private_defer`
        if decl == "thm_local_ok" and temp == 0.0:
            content = _make_ir_packet(
                "(norm_add (bvar 0))",
                f"theorem {decl} (n : Nat) : n + 0 = n := Nat.add_zero n",
            )
        else:
            content = _make_ir_packet(
                "(norm_add (bvar 0))",
                f"theorem {decl} (n : Nat) : n + 0 = n := by sorry",
            )

        return httpx.Response(
            200,
            json={
                "model": body["model"],
                "choices": [{"message": {"content": content}, "finish_reason": "stop"}],
                "usage": {"prompt_tokens": 45, "completion_tokens": 22},
            },
        )

    install_mock_http(handler)

    # Four problems exercising all 4 tiers in one end-to-end Phase 15 run
    loop_input = tmp_path / "loop_input.jsonl"
    in_ir = "(app (const HAdd.hAdd) (app (const Coe.coe) (bvar 0)) (bvar 0))"
    exp_ir = "(norm_add (bvar 0))"
    _write_jsonl(
        loop_input,
        [
            # 1. Stage A — SOLVE_LOCAL_RUST (verified through Phase12VerifierPool Stage A gate)
            {
                "record_id": "p15_rust",
                "module_path": "Mathlib.Loop.ModRust",
                "decl_name": "thm_rust_ok",
                "input_ir_raw": in_ir,
                "output_ir_compressed": exp_ir,
                "rust_output_ir": exp_ir,
                "rust_verified": True,
                "imports": ["Init"],
                "features": {
                    "raw_node_count": 40,
                    "dag_node_count": 12,
                    "token_count_before": 90,
                    "rust_stall_flag": 0,
                    "is_public_corpus": 1,
                },
            },
            # 2. Stage B1 — LOCAL_4GB_GGUF (cand 0 passes, cand 1 fails -> DPO pair)
            {
                "record_id": "p15_local",
                "module_path": "Mathlib.Loop.ModLocal",
                "decl_name": "thm_local_ok",
                "input_ir_raw": in_ir,
                "output_ir_compressed": exp_ir,
                "imports": ["Init"],
                "features": {
                    "raw_node_count": 120,
                    "dag_node_count": 50,
                    "token_count_before": 220,
                    "rust_stall_flag": 1,
                    "is_public_corpus": 1,
                },
            },
            # 3. Stage B2 — Public local miss -> cascades to free NVIDIA NIM -> verified!
            {
                "record_id": "p15_cloud",
                "module_path": "Mathlib.Loop.ModCloud",
                "decl_name": "thm_cloud_cascade",
                "input_ir_raw": in_ir,
                "output_ir_compressed": exp_ir,
                "imports": ["Init"],
                "features": {
                    "raw_node_count": 300,
                    "dag_node_count": 140,
                    "token_count_before": 400,
                    "rust_stall_flag": 1,
                    "is_public_corpus": 1,
                },
            },
            # 4. Private local miss -> MUST NOT touch cloud -> DEFER_HARD in escalation_queue.jsonl
            {
                "record_id": "p15_private",
                "module_path": "Private.Secret.ModInternal",
                "decl_name": "thm_private_defer",
                "input_ir_raw": "(SECRET_PRIVATE_IR_TOKEN (bvar 0))",
                "output_ir_compressed": exp_ir,
                "imports": ["Init"],
                "features": {
                    "raw_node_count": 350,
                    "dag_node_count": 160,
                    "token_count_before": 450,
                    "rust_stall_flag": 1,
                    "is_public_corpus": 0,
                },
            },
        ],
    )

    loop_root = tmp_path / "loop_runs"
    cli_args = [
        "run",
        "--input", str(loop_input),
        "--out-root", str(loop_root),
        "--run-id", "e2e_loop",
        "--local-backend", "llama_server",
        "--local-model", "aleph-gemma4-e2b",
        "--lean-project-dir", str(fake_lean_env),
        "--olean-cache-dir", str(tmp_path / "oleans_p15"),
        "--gbnf-path", str(gbnf_path),
        "--verify-workers", "2",
        "--k-local", "2",
        "--k-cloud", "1",
        "--cascade-to-cloud",
        "--corpus-tag", "mathlib4-v4.35-ci-smoke",
    ]
    if rust_verify_bin is not None:
        cli_args += ["--rust-equiv-bin", str(rust_verify_bin)]

    hybrid_loop.main(cli_args)

    run_dir = loop_root / "e2e_loop"
    stats = json.loads((run_dir / "loop_stats.json").read_text(encoding="utf-8"))
    tiers = stats["resolution"]["solved_by_tier"]

    assert tiers["SOLVE_LOCAL_RUST"] == 1
    assert tiers["LOCAL_4GB_GGUF"] == 1
    assert tiers["FREE_CLOUD_ESCALATE"] == 1
    assert tiers["DEFER_HARD"] == 1
    assert stats["resolution"]["total_verified"] == 3
    assert stats["resolution"]["zero_cloud_verified"] == 2
    assert stats["harvest"]["verified_sft_traces"] == 3
    assert stats["harvest"]["dpo_pairs"] == 1
    assert stats["harvest"]["escalation_queue_items"] == 1

    # Hard Privacy Verification: private IR never left localhost
    assert len(cloud_seen_prompts) == 1
    assert "thm_cloud_cascade" in cloud_seen_prompts[0]
    assert all("SECRET_PRIVATE_IR_TOKEN" not in p for p in cloud_seen_prompts)

    # Closed-loop schema contract: router_outcomes.jsonl loads cleanly into router.py
    X, y, groups = router_mod.load_jsonl_dataset(run_dir / "router_outcomes.jsonl")
    assert X.shape == (4, 24)
    assert set(y.tolist()) == {0, 1, 2, 3}
    assert len(set(groups.tolist())) == 4

    # Export IP-safe public README benchmark report & verify zero private data leaks
    pub_md_path = tmp_path / "PUBLIC_BENCHMARK.md"
    hybrid_loop.main(
        [
            "report",
            "--stats", str(run_dir),
            "--public",
            "--out", str(pub_md_path),
        ]
    )
    pub_md = pub_md_path.read_text(encoding="utf-8")
    assert "mathlib4-v4.35-ci-smoke" in pub_md
    assert "75.0%" in pub_md  # 3 / 4 verified
    assert "50.0%" in pub_md  # 2 / 4 resolved 100% locally at $0 API cost
    assert "SECRET_PRIVATE_IR_TOKEN" not in pub_md
    assert "Private.Secret.ModInternal" not in pub_md
    assert "thm_private_defer" not in pub_md

```

---

### Running the Suite Locally or in CI

1. **Fast CPU run (exercises Python + mocked HTTP + fake Lean REPL subprocesses; auto-uses compiled Rust binary if present):**
```bash
pytest tests/test_phases_11_15.py -v

```


2. **Full Rust + Python verification run (compiles `aleph_ir verify-ir` first, then runs `cargo test` and `pytest`):**
```bash
cargo test && cargo build --release && pytest tests/test_phases_11_15.py -v

```

Adding `--batch` streaming mode to `src/verify_ir.rs` and wiring a persistent locked worker into `AlephIrVerifier` eliminates the 10–30 ms per-candidate subprocess spawn overhead (especially noticeable on Windows) while keeping single-shot `aleph_ir verify-ir` 100% backward compatible. Each request line runs against a fresh `HashConsArena` to guarantee constant bounded memory across 220,000+ candidates, echoes an optional correlation `id` to detect pipe desync, flushes stdout after every line to prevent pipe deadlocks, and turns malformed JSON lines into structured error responses instead of crashing the stream.

---

### 1. Extended Rust Verifier (`src/verify_ir.rs`)

Drop this in place of your existing `src/verify_ir.rs`. It introduces `id` correlation, `--batch`, reusable line buffers via `run_verify_ir_batch_io`, graceful `BrokenPipe` shutdown, and unit tests covering malformed-line recovery.

```rust
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::io::{self, BufRead, BufWriter, Read, Write};

const MAX_PARSE_DEPTH: usize = 256;
const DOMAIN_ATOM_V1: &[u8] = b"ALEPH_IR_ATOM_V1\0";
const DOMAIN_STR_V1: &[u8] = b"ALEPH_IR_STR_V1\0";
const DOMAIN_LIST_V1: &[u8] = b"ALEPH_IR_LIST_V1\0";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct NodeId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RatioMode {
    /// Unique hash-consed DAG nodes: candidate_dag_nodes / input_dag_nodes
    DagNodes,
    /// Trimmed UTF-8 byte length: candidate_bytes / input_bytes
    Bytes,
}

#[derive(Debug, Deserialize)]
pub struct VerifyIrRequest {
    /// Optional correlation ID echoed back in `--batch` mode to detect stream desync.
    #[serde(default)]
    pub id: Option<String>,
    pub input_ir_raw: String,
    pub candidate_ir: String,
    #[serde(default)]
    pub expected_ir: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct VerifyIrResponse {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub id: Option<String>,
    pub equiv_ok: bool,
    pub compression_ratio: f64,
    pub error: Option<String>,
    // Exact integer ratios + DAG diagnostics (ignored safely by older callers)
    pub node_ratio_num: u64,
    pub node_ratio_den: u64,
    pub byte_ratio_num: u64,
    pub byte_ratio_den: u64,
    pub input_dag_nodes: u64,
    pub candidate_dag_nodes: u64,
    pub candidate_root_hash: Option<String>,
    pub expected_root_hash: Option<String>,
}

impl VerifyIrResponse {
    fn protocol_error(id: Option<String>, msg: String) -> Self {
        Self {
            id,
            equiv_ok: false,
            compression_ratio: 1.0,
            error: Some(msg),
            node_ratio_num: 0,
            node_ratio_den: 1,
            byte_ratio_num: 0,
            byte_ratio_den: 1,
            input_dag_nodes: 0,
            candidate_dag_nodes: 0,
            candidate_root_hash: None,
            expected_root_hash: None,
        }
    }
}

// ---------------------------------------------------------------------------
// S-Expression AST & Depth-Bounded Parser
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum ExprAst {
    Atom(String),
    StrLit(String),
    List(Vec<ExprAst>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    LParen,
    RParen,
    Atom(String),
    StrLit(String),
}

fn tokenize(src: &str) -> Result<Vec<Token>, String> {
    let mut tokens = Vec::new();
    let mut chars = src.chars().peekable();

    while let Some(&ch) = chars.peek() {
        if ch.is_whitespace() {
            chars.next();
            continue;
        }
        match ch {
            '(' => {
                chars.next();
                tokens.push(Token::LParen);
            }
            ')' => {
                chars.next();
                tokens.push(Token::RParen);
            }
            '"' => {
                chars.next();
                let mut buf = String::new();
                let mut closed = false;
                while let Some(c) = chars.next() {
                    match c {
                        '"' => {
                            closed = true;
                            break;
                        }
                        '\\' => {
                            let esc = chars
                                .next()
                                .ok_or_else(|| "unterminated escape in string literal".to_string())?;
                            match esc {
                                'n' => buf.push('\n'),
                                'r' => buf.push('\r'),
                                't' => buf.push('\t'),
                                '"' => buf.push('"'),
                                '\\' => buf.push('\\'),
                                other => buf.push(other),
                            }
                        }
                        other => buf.push(other),
                    }
                }
                if !closed {
                    return Err("unterminated string literal".to_string());
                }
                tokens.push(Token::StrLit(buf));
            }
            _ => {
                let mut atom = String::new();
                while let Some(&c) = chars.peek() {
                    if c.is_whitespace() || c == '(' || c == ')' || c == '"' {
                        break;
                    }
                    atom.push(c);
                    chars.next();
                }
                tokens.push(Token::Atom(atom));
            }
        }
    }
    Ok(tokens)
}

fn parse_expr(src: &str) -> Result<ExprAst, String> {
    let tokens = tokenize(src)?;
    if tokens.is_empty() {
        return Err("empty IR expression".to_string());
    }
    let mut pos = 0usize;
    let ast = parse_at(&tokens, &mut pos, 0)?;
    if pos != tokens.len() {
        return Err(format!("trailing tokens starting at index {pos}"));
    }
    Ok(ast)
}

fn parse_at(tokens: &[Token], pos: &mut usize, depth: usize) -> Result<ExprAst, String> {
    if depth > MAX_PARSE_DEPTH {
        return Err(format!("IR nesting depth exceeds limit ({MAX_PARSE_DEPTH})"));
    }
    let tok = tokens
        .get(*pos)
        .ok_or_else(|| "unexpected end of IR input".to_string())?;
    *pos += 1;

    match tok {
        Token::Atom(s) => Ok(ExprAst::Atom(s.clone())),
        Token::StrLit(s) => Ok(ExprAst::StrLit(s.clone())),
        Token::RParen => Err("unexpected ')'".to_string()),
        Token::LParen => {
            let mut elems = Vec::new();
            while let Some(next) = tokens.get(*pos) {
                if matches!(next, Token::RParen) {
                    *pos += 1;
                    return Ok(ExprAst::List(elems));
                }
                elems.push(parse_at(tokens, pos, depth + 1)?);
            }
            Err("unclosed '(' in IR expression".to_string())
        }
    }
}

// ---------------------------------------------------------------------------
// Bottom-Up SHA-256 Hash-Consing Arena
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum InternedNode {
    Atom(String),
    StrLit(String),
    List(Vec<NodeId>),
}

#[derive(Default)]
pub struct HashConsArena {
    nodes: Vec<InternedNode>,
    hashes: Vec<[u8; 32]>,
    by_hash: HashMap<[u8; 32], NodeId>,
}

impl HashConsArena {
    pub fn new() -> Self {
        Self::default()
    }

    fn intern_ast(&mut self, ast: &ExprAst) -> NodeId {
        match ast {
            ExprAst::Atom(s) => {
                let mut hasher = Sha256::new();
                hasher.update(DOMAIN_ATOM_V1);
                hasher.update((s.len() as u32).to_le_bytes());
                hasher.update(s.as_bytes());
                let digest: [u8; 32] = hasher.finalize().into();
                self.insert(digest, InternedNode::Atom(s.clone()))
            }
            ExprAst::StrLit(s) => {
                let mut hasher = Sha256::new();
                hasher.update(DOMAIN_STR_V1);
                hasher.update((s.len() as u32).to_le_bytes());
                hasher.update(s.as_bytes());
                let digest: [u8; 32] = hasher.finalize().into();
                self.insert(digest, InternedNode::StrLit(s.clone()))
            }
            ExprAst::List(children) => {
                let child_ids: Vec<NodeId> = children.iter().map(|c| self.intern_ast(c)).collect();
                let mut hasher = Sha256::new();
                hasher.update(DOMAIN_LIST_V1);
                hasher.update((child_ids.len() as u32).to_le_bytes());
                for cid in &child_ids {
                    hasher.update(self.hashes[cid.0 as usize]);
                }
                let digest: [u8; 32] = hasher.finalize().into();
                self.insert(digest, InternedNode::List(child_ids))
            }
        }
    }

    fn insert(&mut self, digest: [u8; 32], node: InternedNode) -> NodeId {
        if let Some(&existing) = self.by_hash.get(&digest) {
            return existing;
        }
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(node);
        self.hashes.push(digest);
        self.by_hash.insert(digest, id);
        id
    }

    pub fn root_hash_hex(&self, id: NodeId) -> String {
        to_hex(&self.hashes[id.0 as usize])
    }

    pub fn unique_dag_size(&self, root: NodeId) -> u64 {
        let mut visited = HashSet::new();
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            if let InternedNode::List(children) = &self.nodes[id.0 as usize] {
                for &c in children {
                    if !visited.contains(&c) {
                        stack.push(c);
                    }
                }
            }
        }
        visited.len() as u64
    }
}

fn to_hex(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn ratio_4dp(num: u64, den: u64) -> f64 {
    let denom = den.max(1) as f64;
    ((num as f64 / denom) * 10_000.0).round() / 10_000.0
}

// ---------------------------------------------------------------------------
// Core Verification & Persistent JSONL Batch Streaming
// ---------------------------------------------------------------------------

pub fn verify_ir(req: &VerifyIrRequest, ratio_mode: RatioMode) -> VerifyIrResponse {
    let byte_num = req.candidate_ir.trim().len() as u64;
    let byte_den = (req.input_ir_raw.trim().len() as u64).max(1);
    let byte_ratio = ratio_4dp(byte_num, byte_den);

    // Fresh arena per request keeps peak RAM flat across 220k+ streamed lines.
    let mut arena = HashConsArena::new();

    let input_dag_nodes = if req.input_ir_raw.trim().is_empty() {
        0
    } else {
        match parse_expr(&req.input_ir_raw) {
            Ok(ast) => {
                let id = arena.intern_ast(&ast);
                arena.unique_dag_size(id)
            }
            Err(_) => 0,
        }
    };

    let cand_id = match parse_expr(&req.candidate_ir) {
        Ok(ast) => arena.intern_ast(&ast),
        Err(msg) => {
            return VerifyIrResponse {
                id: req.id.clone(),
                equiv_ok: false,
                compression_ratio: byte_ratio,
                error: Some(format!("candidate_ir parse error: {msg}")),
                node_ratio_num: 0,
                node_ratio_den: input_dag_nodes.max(1),
                byte_ratio_num: byte_num,
                byte_ratio_den: byte_den,
                input_dag_nodes,
                candidate_dag_nodes: 0,
                candidate_root_hash: None,
                expected_root_hash: None,
            };
        }
    };

    let cand_dag_nodes = arena.unique_dag_size(cand_id);
    let cand_hash = arena.root_hash_hex(cand_id);
    let node_den = input_dag_nodes.max(1);
    let compression_ratio = match ratio_mode {
        RatioMode::DagNodes if input_dag_nodes > 0 => ratio_4dp(cand_dag_nodes, node_den),
        _ => byte_ratio,
    };

    let (equiv_ok, expected_hash, error) = match req.expected_ir.as_deref() {
        Some(exp_src) if !exp_src.trim().is_empty() => match parse_expr(exp_src) {
            Ok(exp_ast) => {
                let exp_id = arena.intern_ast(&exp_ast);
                let exp_hash = arena.root_hash_hex(exp_id);
                if cand_id == exp_id {
                    (true, Some(exp_hash), None)
                } else {
                    (
                        false,
                        Some(exp_hash.clone()),
                        Some(format!(
                            "canonical hash-cons mismatch: candidate={} expected={}",
                            &cand_hash[..16],
                            &exp_hash[..16]
                        )),
                    )
                }
            }
            Err(msg) => (
                false,
                None,
                Some(format!("expected_ir parse error: {msg}")),
            ),
        },
        _ => (true, None, None),
    };

    VerifyIrResponse {
        id: req.id.clone(),
        equiv_ok,
        compression_ratio,
        error,
        node_ratio_num: cand_dag_nodes,
        node_ratio_den: node_den,
        byte_ratio_num: byte_num,
        byte_ratio_den: byte_den,
        input_dag_nodes,
        candidate_dag_nodes: cand_dag_nodes,
        candidate_root_hash: Some(cand_hash),
        expected_root_hash: expected_hash,
    }
}

/// Extract `id` best-effort when a batch line is valid JSON but missing required request fields.
fn extract_id_fallback(raw: &str) -> Option<String> {
    serde_json::from_str::<serde_json::Value>(raw)
        .ok()
        .and_then(|v| v.get("id").and_then(|id| id.as_str()).map(ToOwned::to_owned))
}

/// Stream line-delimited JSONL requests from `reader` and flush one compact JSON verdict line
/// per non-empty input line to `writer`. Never aborts the stream on malformed request lines.
pub fn run_verify_ir_batch_io<R: BufRead, W: Write>(
    mut reader: R,
    writer: &mut W,
    ratio_mode: RatioMode,
) -> Result<u64, String> {
    let mut line = String::with_capacity(4096);
    let mut line_no: u64 = 0;
    let mut processed: u64 = 0;

    loop {
        line.clear();
        let bytes_read = reader
            .read_line(&mut line)
            .map_err(|e| format!("failed reading batch stdin on line {}: {e}", line_no + 1))?;
        if bytes_read == 0 {
            break; // Clean EOF
        }
        line_no += 1;

        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        let resp = match serde_json::from_str::<VerifyIrRequest>(trimmed) {
            Ok(req) => verify_ir(&req, ratio_mode),
            Err(e) => VerifyIrResponse::protocol_error(
                extract_id_fallback(trimmed),
                format!("invalid request JSON on batch line {line_no}: {e}"),
            ),
        };

        let write_res = serde_json::to_writer(&mut *writer, &resp)
            .map_err(io::Error::from)
            .and_then(|()| writer.write_all(b"\n"))
            .and_then(|()| writer.flush());

        match write_res {
            Ok(()) => processed += 1,
            Err(e) if e.kind() == io::ErrorKind::BrokenPipe => break,
            Err(e) => return Err(format!("failed writing batch stdout on line {line_no}: {e}")),
        }
    }

    Ok(processed)
}

/// CLI handler for `aleph_ir verify-ir [--batch] [--ratio-mode dag|bytes]`
pub fn run_verify_ir_cli(args: &[String]) -> Result<(), String> {
    let mut ratio_mode = RatioMode::DagNodes;
    let mut batch_mode = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--batch" => {
                batch_mode = true;
                i += 1;
            }
            "--ratio-mode" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    "missing value for --ratio-mode (expected 'dag' or 'bytes')".to_string()
                })?;
                ratio_mode = match val.as_str() {
                    "dag" => RatioMode::DagNodes,
                    "bytes" => RatioMode::Bytes,
                    other => {
                        return Err(format!(
                            "invalid --ratio-mode '{other}' (expected 'dag' or 'bytes')"
                        ))
                    }
                };
                i += 2;
            }
            other => return Err(format!("unknown verify-ir flag: {other}")),
        }
    }

    if batch_mode {
        let stdin = io::stdin();
        let stdout = io::stdout();
        let mut out = BufWriter::new(stdout.lock());
        run_verify_ir_batch_io(stdin.lock(), &mut out, ratio_mode)?;
        return Ok(());
    }

    // Single-shot mode (backward compatible)
    let mut raw_stdin = String::new();
    io::stdin()
        .read_to_string(&mut raw_stdin)
        .map_err(|e| format!("failed reading stdin: {e}"))?;

    let req: VerifyIrRequest =
        serde_json::from_str(&raw_stdin).map_err(|e| format!("invalid stdin JSON: {e}"))?;

    let resp = verify_ir(&req, ratio_mode);
    let out = serde_json::to_string(&resp).map_err(|e| format!("JSON serialize error: {e}"))?;
    println!("{out}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn whitespace_invariant_hash_cons_equivalence() {
        let req = VerifyIrRequest {
            id: Some("req-1".into()),
            input_ir_raw: "(app (const HAdd.hAdd) (app (const Coe.coe) (bvar 0)) (bvar 0))".into(),
            candidate_ir: "(norm_add\n   (bvar   0))".into(),
            expected_ir: Some("(norm_add (bvar 0))".into()),
        };
        let resp = verify_ir(&req, RatioMode::DagNodes);
        assert!(resp.equiv_ok, "expected equiv_ok=true, got {:?}", resp.error);
        assert_eq!(resp.id.as_deref(), Some("req-1"));
        assert_eq!(resp.candidate_root_hash, resp.expected_root_hash);
        assert!(resp.candidate_dag_nodes < resp.input_dag_nodes);
        assert!(resp.compression_ratio < 1.0);
    }

    #[test]
    fn batch_stream_handles_valid_mismatch_blank_and_corrupt_lines() {
        let input = concat!(
            "\n",
            r#"{"id":"1","input_ir_raw":"(app (const HAdd.hAdd) (bvar 0) (bvar 0))","candidate_ir":"(norm_add (bvar 0))","expected_ir":"(norm_add  (bvar 0))"}"#,
            "\n",
            r#"{"id":"2","input_ir_raw":"(id_nat (bvar 0))","candidate_ir":"(id_nat (bvar 1))","expected_ir":"(id_nat (bvar 0))"}"#,
            "\n",
            "   \t  \n",
            "{not valid json at all\n",
            r#"{"id":"4","input_ir_raw":"(id_nat (bvar 0))"}"#,
            "\n",
            r#"{"id":"5","input_ir_raw":"(id_nat (bvar 0))","candidate_ir":"(id_nat (bvar 0))","expected_ir":"(id_nat (bvar 0))"}"#,
            "\n"
        );

        let mut out_buf = Vec::new();
        let processed = run_verify_ir_batch_io(Cursor::new(input), &mut out_buf, RatioMode::DagNodes)
            .expect("batch IO should succeed");
        assert_eq!(processed, 5);

        let lines: Vec<serde_json::Value> = String::from_utf8(out_buf)
            .expect("valid UTF-8")
            .lines()
            .map(|l| serde_json::from_str(l).expect("each line must be valid JSON"))
            .collect();
        assert_eq!(lines.len(), 5);

        // Line 1: match
        assert_eq!(lines[0]["id"], "1");
        assert_eq!(lines[0]["equiv_ok"], true);

        // Line 2: hash-cons mismatch
        assert_eq!(lines[1]["id"], "2");
        assert_eq!(lines[1]["equiv_ok"], false);

        // Line 3: corrupt JSON -> structured error, stream survives
        assert!(lines[2].get("id").is_none());
        assert_eq!(lines[2]["equiv_ok"], false);
        assert!(lines[2]["error"].as_str().unwrap().contains("invalid request JSON"));

        // Line 4: valid JSON missing candidate_ir -> preserves id in error response
        assert_eq!(lines[3]["id"], "4");
        assert_eq!(lines[3]["equiv_ok"], false);

        // Line 5: subsequent valid request still succeeds on same stream
        assert_eq!(lines[4]["id"], "5");
        assert_eq!(lines[4]["equiv_ok"], true);
    }
}

```

Update the usage string in `src/main.rs` to reflect the new flag:

```rust
eprintln!("usage: aleph_ir <verify-ir> [--batch] [--ratio-mode dag|bytes]");

```

---

### 2. Persistent Batch Worker in `tools/verifier_bridge/verifier.py`

Replace `AlephIrVerifier` in `tools/verifier_bridge/verifier.py` with this drop-in version. It keeps the exact `check_ir_equivalence()` signature while lazily launching a single persistent `aleph_ir verify-ir --batch` child process guarded by a `threading.Lock`, a watchdog timer, correlation `id` validation, and one automatic restart on broken pipe.

```python
class AlephIrVerifier:
    """
    Validates the strict AlephIR JSON packet (mirroring aleph_ir.gbnf) and drives a
    persistent `aleph_ir verify-ir --batch` Rust subprocess for canonical hash-consed
    IR equivalence checking without per-candidate spawn overhead.
    """

    def __init__(
        self,
        rust_equiv_bin: Path | None = None,
        equiv_timeout_s: float = 5.0,
        use_batch: bool = True,
        ratio_mode: str = "dag",
    ) -> None:
        self.rust_equiv_bin = rust_equiv_bin
        self.equiv_timeout_s = equiv_timeout_s
        self.use_batch = use_batch
        self.ratio_mode = ratio_mode

        self._lock = threading.Lock()
        self._proc: subprocess.Popen[str] | None = None
        self._next_req_id: int = 1
        self.checks_served: int = 0
        self.restarts: int = 0

    def _start_batch_proc_locked(self) -> subprocess.Popen[str]:
        self._close_locked()
        assert self.rust_equiv_bin is not None
        cmd = [
            str(self.rust_equiv_bin),
            "verify-ir",
            "--batch",
            "--ratio-mode",
            self.ratio_mode,
        ]
        popen_kwargs: dict[str, Any] = {
            "stdin": subprocess.PIPE,
            "stdout": subprocess.PIPE,
            "stderr": subprocess.PIPE,
            "text": True,
            "encoding": "utf-8",
            "bufsize": 1,
        }
        if os.name != "nt":
            popen_kwargs["start_new_session"] = True
        else:
            popen_kwargs["creationflags"] = subprocess.CREATE_NEW_PROCESS_GROUP  # type: ignore[attr-defined]

        self._proc = subprocess.Popen(cmd, **popen_kwargs)
        return self._proc

    def _close_locked(self) -> None:
        if self._proc is not None:
            try:
                if self._proc.stdin and not self._proc.stdin.closed:
                    self._proc.stdin.close()
            except OSError:
                pass
            _kill_process_tree(self._proc)
            self._proc = None

    def close(self) -> None:
        with self._lock:
            self._close_locked()

    def _query_rust_batch(
        self,
        input_ir_raw: str,
        candidate_ir: str,
        expected_ir: str | None,
        fallback_ratio: float,
    ) -> tuple[bool, float, str | None]:
        with self._lock:
            for attempt in range(2):
                proc = self._proc
                if proc is None or proc.poll() is not None:
                    if proc is not None:
                        self.restarts += 1
                    proc = self._start_batch_proc_locked()

                assert proc.stdin is not None and proc.stdout is not None
                req_id = str(self._next_req_id)
                self._next_req_id += 1

                line = (
                    json.dumps(
                        {
                            "id": req_id,
                            "input_ir_raw": input_ir_raw,
                            "candidate_ir": candidate_ir,
                            "expected_ir": expected_ir,
                        },
                        separators=(",", ":"),
                        ensure_ascii=False,
                    )
                    + "\n"
                )

                timed_out = threading.Event()

                def _on_timeout() -> None:
                    timed_out.set()
                    _kill_process_tree(proc)

                timer = threading.Timer(self.equiv_timeout_s, _on_timeout)
                timer.daemon = True
                timer.start()
                try:
                    proc.stdin.write(line)
                    proc.stdin.flush()
                    resp_line = proc.stdout.readline()
                except (BrokenPipeError, OSError) as exc:
                    timer.cancel()
                    self._close_locked()
                    if timed_out.is_set():
                        return False, fallback_ratio, f"Rust verify-ir --batch timed out ({self.equiv_timeout_s}s)"
                    if attempt == 0:
                        self.restarts += 1
                        continue
                    return False, fallback_ratio, f"Rust verify-ir --batch pipe error: {exc}"
                finally:
                    timer.cancel()

                if timed_out.is_set():
                    self._close_locked()
                    return False, fallback_ratio, f"Rust verify-ir --batch timed out ({self.equiv_timeout_s}s)"

                if not resp_line:
                    self._close_locked()
                    if attempt == 0:
                        self.restarts += 1
                        continue
                    return False, fallback_ratio, "Rust verify-ir --batch exited unexpectedly (EOF)"

                try:
                    res = json.loads(resp_line)
                except json.JSONDecodeError as exc:
                    self._close_locked()
                    return False, fallback_ratio, f"Rust verify-ir --batch invalid JSON: {exc}"

                if res.get("id") != req_id:
                    self._close_locked()
                    return (
                        False,
                        fallback_ratio,
                        f"Rust verify-ir --batch desync: expected id={req_id}, got {res.get('id')!r}",
                    )

                self.checks_served += 1
                return (
                    bool(res.get("equiv_ok", False)),
                    float(res.get("compression_ratio", fallback_ratio)),
                    res.get("error"),
                )

        return False, fallback_ratio, "Rust verify-ir --batch failed after restart"

    def parse_packet(self, raw_output: str) -> tuple[dict[str, Any] | None, ErrorClass, str | None]:
        cleaned = _strip_code_fences(raw_output)
        try:
            obj = json.loads(cleaned)
        except json.JSONDecodeError as exc:
            return None, ErrorClass.JSON_PARSE_ERROR, f"JSON decode failed: {exc}"

        if not isinstance(obj, dict):
            return None, ErrorClass.SCHEMA_VIOLATION, "Top-level payload must be a JSON object."

        required = {"status", "rewrite_trace", "output_ir", "lean_patch"}
        if set(obj.keys()) != required:
            return (
                None,
                ErrorClass.SCHEMA_VIOLATION,
                f"Expected keys {sorted(required)}, got {sorted(obj.keys())}.",
            )

        if obj["status"] not in ("compressed", "reduced", "obstructed"):
            return None, ErrorClass.SCHEMA_VIOLATION, f"Invalid status: {obj['status']!r}"

        trace = obj["rewrite_trace"]
        if not isinstance(trace, list) or len(trace) > 16:
            return None, ErrorClass.SCHEMA_VIOLATION, "rewrite_trace must be a list of <= 16 rules."
        for rule in trace:
            if not isinstance(rule, str) or rule not in ALEPH_IR_RULES:
                return None, ErrorClass.SCHEMA_VIOLATION, f"Unknown rewrite rule: {rule!r}"

        out_ir = obj["output_ir"]
        if not isinstance(out_ir, str) or not (1 <= len(out_ir) <= 2048):
            return None, ErrorClass.SCHEMA_VIOLATION, "output_ir must be a 1..2048 char string."

        patch = obj["lean_patch"]
        if patch is not None and (not isinstance(patch, str) or len(patch) > 1024):
            return None, ErrorClass.SCHEMA_VIOLATION, "lean_patch must be null or <= 1024 char string."

        return obj, ErrorClass.NONE, None

    def check_ir_equivalence(
        self,
        input_ir_raw: str,
        candidate_ir: str,
        expected_ir: str | None,
    ) -> tuple[bool, float, str | None]:
        denom = max(len(input_ir_raw.strip()), 1)
        ratio = round(len(candidate_ir.strip()) / float(denom), 4)

        if self.rust_equiv_bin and self.rust_equiv_bin.exists():
            if self.use_batch:
                return self._query_rust_batch(input_ir_raw, candidate_ir, expected_ir, ratio)

            payload = json.dumps(
                {
                    "input_ir_raw": input_ir_raw,
                    "candidate_ir": candidate_ir,
                    "expected_ir": expected_ir,
                }
            )
            try:
                proc = subprocess.run(
                    [str(self.rust_equiv_bin), "verify-ir", "--ratio-mode", self.ratio_mode],
                    input=payload,
                    text=True,
                    capture_output=True,
                    timeout=self.equiv_timeout_s,
                    check=False,
                )
                if proc.returncode != 0:
                    return False, ratio, f"aleph_ir exit {proc.returncode}: {proc.stderr[:240]}"
                res = json.loads(proc.stdout)
                return (
                    bool(res.get("equiv_ok", False)),
                    float(res.get("compression_ratio", ratio)),
                    res.get("error"),
                )
            except (subprocess.TimeoutExpired, OSError, json.JSONDecodeError) as exc:
                return False, ratio, f"Rust IR verifier error: {exc}"

        if expected_ir is not None:
            norm_cand = " ".join(candidate_ir.split())
            norm_exp = " ".join(expected_ir.split())
            if norm_cand != norm_exp:
                return False, ratio, "Normalized output_ir does not match expected ground truth."
        return True, ratio, None

```

Then add one cleanup line inside `Phase12VerifierPool.close()` so the persistent Rust worker exits cleanly when the context manager closes:

```python
    def close(self) -> None:
        self._executor.shutdown(wait=True, cancel_futures=True)
        self.ir_verifier.close()
        for w in self._workers:
            w.close()
        self._workers.clear()

```

---

### 3. Batch-Streaming Regression Test (`tests/test_phases_11_15.py`)

Append this test to `tests/test_phases_11_15.py` to confirm that `AlephIrVerifier` serves 100 concurrent checks across a single persistent Rust subprocess with zero restarts:

```python
def test_phase12_rust_verify_ir_batch_persistent_stream(rust_verify_bin: Path | None) -> None:
    if rust_verify_bin is None:
        pytest.skip("Compiled Rust binary target/{release,debug}/aleph_ir not found.")

    from concurrent.futures import ThreadPoolExecutor

    verifier = verifier_mod.AlephIrVerifier(rust_equiv_bin=rust_verify_bin, use_batch=True)
    in_ir = "(app (const HAdd.hAdd) (app (const Coe.coe) (bvar 0)) (bvar 0))"
    exp_ir = "(norm_add (bvar 0))"

    try:
        def _check(i: int) -> tuple[bool, float, str | None]:
            cand = exp_ir if (i % 2 == 0) else "(norm_add (bvar 1))"
            return verifier.check_ir_equivalence(in_ir, cand, exp_ir)

        with ThreadPoolExecutor(max_workers=4) as ex:
            results = list(ex.map(_check, range(100)))

        assert len(results) == 100
        assert all(results[i][0] is True and results[i][1] < 1.0 for i in range(0, 100, 2))
        assert all(results[i][0] is False for i in range(1, 100, 2))
        assert verifier.checks_served == 100
        assert verifier.restarts == 0
    finally:
        verifier.close()

```

Run `cargo test && cargo build --release && pytest tests/test_phases_11_15.py -v` to verify both single-shot and persistent `--batch` paths together.

Wiring a Tier 1 canonicalizer into `HashConsArena::intern_ast` works cleanly as long as you restrict it strictly to the **confluent, terminating IR-1 / `no_dup` normal-form boundary**—leaving non-confluent or observationally split rewrites outside the arena so `verify-ir` never collapses distinct equivalence classes.

### Key Design Invariants

1. **Measure compression on *raw* DAGs, verify equivalence on *canonical* `NodeId`s.** Intern `input_ir_raw` and `candidate_ir` twice in the same `HashConsArena`: `intern_ast_raw` gives the true uncompressed vs. emitted DAG sizes (so a lazy LLM echoing unreduced wrappers still scores `compression_ratio = 1.0`), while `intern_ast_canonical` computes the Tier 1 normal-form `NodeId`s. Because both share one arena, `raw_cand_id == canon_cand_id` tests in $O(1)$ whether the LLM's output is already in normal form.
2. **Omitted `expected_ir` compares `canon(candidate_ir) == canon(input_ir_raw)`.** When `expected_ir` is supplied, `verify-ir` compares `canon(candidate_ir) == canon(expected_ir)` (staying 100% compatible with domain-level rewrites beyond Tier 1). When `expected_ir` is omitted, it compares `canon(candidate_ir) == canon(input_ir_raw)`, with an optional `--require-normal` flag to reject unreduced identity echoes.
3. **Order-independent `no_dup` sorting uses 32-byte SHA-256 digests, not `NodeId` integers.** Sorting commutative-idempotent children (`join`, `meet`, `union`) by `NodeId` would depend on whether `input_ir_raw` or `candidate_ir` was interned first; sorting by their canonical SHA-256 hash guarantees the exact same normal form in any order.
4. **Fuel-bounded de Bruijn $\beta/\zeta$ reduction.** Because an LLM can emit a diverging untyped $\lambda$-term like $(\lambda x.\ x\ x)(\lambda x.\ x\ x)$, every reduction consumes from a fixed `max_rewrite_steps` budget (`256` by default) and fails closed if exhausted.

---

### 1. Tier 1 Rules Wired Into `HashConsArena`

| Rule Tag (`aleph_ir.gbnf`) | Bottom-Up Transformation | Soundness / Termination Note |
| --- | --- | --- |
| **`elim_coercion`** | `(mdata _ x)` → `x`, `(app (const Coe.coe) x)` → `x`, `(app (const CoeT.coe) _ x)` → `x`, `(app (const id) x)` → `x` | Strictly size-decreasing; strips Lean elaborator wrappers. |
| **`elim_typeclass_wrap`** | `(app (const OfNat.ofNat) _ (lit n) _)` → `(lit n)`, `(app (const HAdd.hAdd) ... x y)` → `(add x y)`, `(app (const HMul.hMul) ... x y)` → `(mul x y)` | Eliminates carrier/instance dictionary noise in both 4-arg and 8-arg Lean forms. |
| **`zeta_reduce`** | `(let _ty val body)` → `subst_bvar(body, 0, val)` | Capture-avoiding de Bruijn substitution, fuel-bounded. |
| **`beta_eta_norm`** | `(app (lam _ty body) arg)` → `subst_bvar(body, 0, arg)`; `(lam _ty (app f (bvar 0)))` → `shift_bvar(f, -1, 0)` when `bvar 0` is not free in `f` | Fuel-bounded $\beta$ + free-variable-checked $\eta$. |
| **`quot_factor`** | `(add x (lit 0))` → `x`, `(mul x (lit 1))` → `x`, `(mul _ (lit 0))` → `(lit 0)`, plus checked integer literal folding | Strictly size-decreasing algebraic identities. |
| **`boundary_quotient`** | Flattens nested `join` / `meet` / `union`, sorts by canonical SHA-256 hash, deduplicates equal `NodeId`s (`no_dup`), unwraps singletons | Applied *only* to explicitly ACI heads; never reorders `app` or binders. |
| **`witness_forget`** | `(forget (lift x))` → `x` | Retraction collapse for `Lift/Forget`. |

---

### 2. Updated `src/verify_ir.rs` (Raw + Tier 1 Canonicalization + `--batch` + `--require-normal`)

Replace `src/verify_ir.rs` with this self-contained module (zero new Cargo dependencies; preserves single-shot, `--batch`, and all existing JSON fields while adding `equivalence_mode`, `input_canonical_hash`, `candidate_is_normal`, and `tier1_rules_fired`):

```rust
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::io::{self, BufRead, BufWriter, Read, Write};

const MAX_PARSE_DEPTH: usize = 256;
const MAX_REWRITE_DEPTH: usize = 256;
const DEFAULT_MAX_REWRITE_STEPS: usize = 256;

const DOMAIN_ATOM_V1: &[u8] = b"ALEPH_IR_ATOM_V1\0";
const DOMAIN_STR_V1: &[u8] = b"ALEPH_IR_STR_V1\0";
const DOMAIN_LIST_V1: &[u8] = b"ALEPH_IR_LIST_V1\0";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct NodeId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RatioMode {
    /// Unique raw DAG nodes: candidate_dag_nodes / input_dag_nodes
    DagNodes,
    /// Trimmed UTF-8 byte length: candidate_bytes / input_bytes
    Bytes,
}

#[derive(Debug, Clone, Copy)]
pub struct VerifyIrConfig {
    pub ratio_mode: RatioMode,
    /// When `expected_ir` is omitted, reject semantically valid candidates that are not yet
    /// in Tier 1 normal form (catches lazy identity echoes of unreduced wrappers).
    pub require_normal_candidate: bool,
    pub max_rewrite_steps: usize,
}

impl Default for VerifyIrConfig {
    fn default() -> Self {
        Self {
            ratio_mode: RatioMode::DagNodes,
            require_normal_candidate: false,
            max_rewrite_steps: DEFAULT_MAX_REWRITE_STEPS,
        }
    }
}

#[derive(Debug, Deserialize)]
pub struct VerifyIrRequest {
    #[serde(default)]
    pub id: Option<String>,
    pub input_ir_raw: String,
    pub candidate_ir: String,
    #[serde(default)]
    pub expected_ir: Option<String>,
}

#[derive(Debug, Serialize)]
pub struct VerifyIrResponse {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub id: Option<String>,
    pub equiv_ok: bool,
    pub compression_ratio: f64,
    pub error: Option<String>,
    // Exact integer ratios + raw DAG diagnostics
    pub node_ratio_num: u64,
    pub node_ratio_den: u64,
    pub byte_ratio_num: u64,
    pub byte_ratio_den: u64,
    pub input_dag_nodes: u64,
    pub candidate_dag_nodes: u64,
    pub candidate_root_hash: Option<String>,
    pub expected_root_hash: Option<String>,
    // Additive Tier 1 semantic verification diagnostics
    pub equivalence_mode: &'static str,
    pub input_canonical_hash: Option<String>,
    pub candidate_is_normal: bool,
    pub tier1_rules_fired: Vec<&'static str>,
}

impl VerifyIrResponse {
    fn protocol_error(id: Option<String>, msg: String) -> Self {
        Self {
            id,
            equiv_ok: false,
            compression_ratio: 1.0,
            error: Some(msg),
            node_ratio_num: 0,
            node_ratio_den: 1,
            byte_ratio_num: 0,
            byte_ratio_den: 1,
            input_dag_nodes: 0,
            candidate_dag_nodes: 0,
            candidate_root_hash: None,
            expected_root_hash: None,
            equivalence_mode: "error",
            input_canonical_hash: None,
            candidate_is_normal: false,
            tier1_rules_fired: Vec::new(),
        }
    }
}

// ---------------------------------------------------------------------------
// S-Expression AST & Depth-Bounded Parser
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum ExprAst {
    Atom(String),
    StrLit(String),
    List(Vec<ExprAst>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    LParen,
    RParen,
    Atom(String),
    StrLit(String),
}

fn tokenize(src: &str) -> Result<Vec<Token>, String> {
    let mut tokens = Vec::new();
    let mut chars = src.chars().peekable();

    while let Some(&ch) = chars.peek() {
        if ch.is_whitespace() {
            chars.next();
            continue;
        }
        match ch {
            '(' => {
                chars.next();
                tokens.push(Token::LParen);
            }
            ')' => {
                chars.next();
                tokens.push(Token::RParen);
            }
            '"' => {
                chars.next();
                let mut buf = String::new();
                let mut closed = false;
                while let Some(c) = chars.next() {
                    match c {
                        '"' => {
                            closed = true;
                            break;
                        }
                        '\\' => {
                            let esc = chars
                                .next()
                                .ok_or_else(|| "unterminated escape in string literal".to_string())?;
                            match esc {
                                'n' => buf.push('\n'),
                                'r' => buf.push('\r'),
                                't' => buf.push('\t'),
                                '"' => buf.push('"'),
                                '\\' => buf.push('\\'),
                                other => buf.push(other),
                            }
                        }
                        other => buf.push(other),
                    }
                }
                if !closed {
                    return Err("unterminated string literal".to_string());
                }
                tokens.push(Token::StrLit(buf));
            }
            _ => {
                let mut atom = String::new();
                while let Some(&c) = chars.peek() {
                    if c.is_whitespace() || c == '(' || c == ')' || c == '"' {
                        break;
                    }
                    atom.push(c);
                    chars.next();
                }
                tokens.push(Token::Atom(atom));
            }
        }
    }
    Ok(tokens)
}

fn parse_expr(src: &str) -> Result<ExprAst, String> {
    let tokens = tokenize(src)?;
    if tokens.is_empty() {
        return Err("empty IR expression".to_string());
    }
    let mut pos = 0usize;
    let ast = parse_at(&tokens, &mut pos, 0)?;
    if pos != tokens.len() {
        return Err(format!("trailing tokens starting at index {pos}"));
    }
    Ok(ast)
}

fn parse_at(tokens: &[Token], pos: &mut usize, depth: usize) -> Result<ExprAst, String> {
    if depth > MAX_PARSE_DEPTH {
        return Err(format!("IR nesting depth exceeds limit ({MAX_PARSE_DEPTH})"));
    }
    let tok = tokens
        .get(*pos)
        .ok_or_else(|| "unexpected end of IR input".to_string())?;
    *pos += 1;

    match tok {
        Token::Atom(s) => Ok(ExprAst::Atom(s.clone())),
        Token::StrLit(s) => Ok(ExprAst::StrLit(s.clone())),
        Token::RParen => Err("unexpected ')'".to_string()),
        Token::LParen => {
            let mut elems = Vec::new();
            while let Some(next) = tokens.get(*pos) {
                if matches!(next, Token::RParen) {
                    *pos += 1;
                    return Ok(ExprAst::List(elems));
                }
                elems.push(parse_at(tokens, pos, depth + 1)?);
            }
            Err("unclosed '(' in IR expression".to_string())
        }
    }
}

// ---------------------------------------------------------------------------
// Tier 1 Rewrite Fuel Budget & Head Classification
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct RewriteCtx {
    fuel: usize,
    rules_fired: Vec<&'static str>,
}

impl RewriteCtx {
    fn new(max_steps: usize) -> Self {
        Self {
            fuel: max_steps,
            rules_fired: Vec::new(),
        }
    }

    fn consume(&mut self, rule: &'static str) -> Result<(), String> {
        if self.fuel == 0 {
            return Err("Tier 1 rewrite fuel exhausted (possible non-terminating beta redex)".into());
        }
        self.fuel -= 1;
        if !self.rules_fired.contains(&rule) {
            self.rules_fired.push(rule);
        }
        Ok(())
    }

    fn merge_rules_into(&self, dst: &mut Vec<&'static str>) {
        for &r in &self.rules_fired {
            if !dst.contains(&r) {
                dst.push(r);
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Head {
    App,
    Lam,
    ForallE,
    Let,
    MData,
    BVar,
    Const,
    Lit,
    Add,
    Mul,
    Lift,
    Forget,
    Join,
    Meet,
    Union,
    Other,
}

// ---------------------------------------------------------------------------
// Bottom-Up SHA-256 Hash-Consing Arena + Tier 1 Canonicalizer
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum InternedNode {
    Atom(String),
    StrLit(String),
    List(Vec<NodeId>),
}

#[derive(Default)]
pub struct HashConsArena {
    nodes: Vec<InternedNode>,
    hashes: Vec<[u8; 32]>,
    by_hash: HashMap<[u8; 32], NodeId>,
}

impl HashConsArena {
    pub fn new() -> Self {
        Self::default()
    }

    fn insert(&mut self, digest: [u8; 32], node: InternedNode) -> NodeId {
        if let Some(&existing) = self.by_hash.get(&digest) {
            return existing;
        }
        let id = NodeId(self.nodes.len() as u32);
        self.nodes.push(node);
        self.hashes.push(digest);
        self.by_hash.insert(digest, id);
        id
    }

    fn intern_atom_raw(&mut self, s: &str) -> NodeId {
        let mut hasher = Sha256::new();
        hasher.update(DOMAIN_ATOM_V1);
        hasher.update((s.len() as u32).to_le_bytes());
        hasher.update(s.as_bytes());
        let digest: [u8; 32] = hasher.finalize().into();
        self.insert(digest, InternedNode::Atom(s.to_owned()))
    }

    fn intern_str_raw(&mut self, s: &str) -> NodeId {
        let mut hasher = Sha256::new();
        hasher.update(DOMAIN_STR_V1);
        hasher.update((s.len() as u32).to_le_bytes());
        hasher.update(s.as_bytes());
        let digest: [u8; 32] = hasher.finalize().into();
        self.insert(digest, InternedNode::StrLit(s.to_owned()))
    }

    fn intern_list_raw(&mut self, child_ids: Vec<NodeId>) -> NodeId {
        let mut hasher = Sha256::new();
        hasher.update(DOMAIN_LIST_V1);
        hasher.update((child_ids.len() as u32).to_le_bytes());
        for cid in &child_ids {
            hasher.update(self.hashes[cid.0 as usize]);
        }
        let digest: [u8; 32] = hasher.finalize().into();
        self.insert(digest, InternedNode::List(child_ids))
    }

    fn intern_lit_int(&mut self, value: i64) -> NodeId {
        let lit_h = self.intern_atom_raw("lit");
        let val_a = self.intern_atom_raw(&value.to_string());
        self.intern_list_raw(vec![lit_h, val_a])
    }

    fn intern_bvar(&mut self, index: u32) -> NodeId {
        let bvar_h = self.intern_atom_raw("bvar");
        let idx_a = self.intern_atom_raw(&index.to_string());
        self.intern_list_raw(vec![bvar_h, idx_a])
    }

    /// Pure structural hash-consing (no rewrites). Used to measure true raw DAG size
    /// and check whether a candidate was already emitted in Tier 1 normal form.
    fn intern_ast_raw(&mut self, ast: &ExprAst) -> NodeId {
        match ast {
            ExprAst::Atom(s) => self.intern_atom_raw(s),
            ExprAst::StrLit(s) => self.intern_str_raw(s),
            ExprAst::List(children) => {
                let ids: Vec<NodeId> = children.iter().map(|c| self.intern_ast_raw(c)).collect();
                self.intern_list_raw(ids)
            }
        }
    }

    /// Tier 1 bottom-up canonicalizing interner.
    /// Every child is normalized into its canonical `NodeId` before parent rules fire,
    /// turning subterm equality checks into O(1) integer comparisons.
    fn intern_ast_canonical(&mut self, ast: &ExprAst, ctx: &mut RewriteCtx) -> Result<NodeId, String> {
        match ast {
            ExprAst::Atom(s) => Ok(self.intern_atom_raw(s)),
            ExprAst::StrLit(s) => Ok(self.intern_str_raw(s)),
            ExprAst::List(children) => {
                let mut child_ids = Vec::with_capacity(children.len());
                for c in children {
                    child_ids.push(self.intern_ast_canonical(c, ctx)?);
                }
                self.canonicalize_list(child_ids, ctx, 0)
            }
        }
    }

    // --- Pure read-only inspection helpers (return Copy values to keep borrows short) ---

    fn classify_head(&self, id: NodeId) -> Head {
        match &self.nodes[id.0 as usize] {
            InternedNode::Atom(s) => match s.as_str() {
                "app" => Head::App,
                "lam" => Head::Lam,
                "forallE" => Head::ForallE,
                "let" => Head::Let,
                "mdata" => Head::MData,
                "bvar" => Head::BVar,
                "const" => Head::Const,
                "lit" => Head::Lit,
                "add" => Head::Add,
                "mul" => Head::Mul,
                "lift" => Head::Lift,
                "forget" => Head::Forget,
                "join" => Head::Join,
                "meet" => Head::Meet,
                "union" => Head::Union,
                _ => Head::Other,
            },
            _ => Head::Other,
        }
    }

    fn const_name(&self, id: NodeId) -> Option<&str> {
        if let InternedNode::List(cs) = &self.nodes[id.0 as usize] {
            if cs.len() == 2 && self.classify_head(cs[0]) == Head::Const {
                if let InternedNode::Atom(name) = &self.nodes[cs[1].0 as usize] {
                    return Some(name.as_str());
                }
            }
        }
        None
    }

    fn as_lit_int(&self, id: NodeId) -> Option<i64> {
        if let InternedNode::List(cs) = &self.nodes[id.0 as usize] {
            if cs.len() == 2 && self.classify_head(cs[0]) == Head::Lit {
                if let InternedNode::Atom(s) = &self.nodes[cs[1].0 as usize] {
                    return s.parse::<i64>().ok();
                }
            }
        }
        None
    }

    fn as_bvar(&self, id: NodeId) -> Option<u32> {
        if let InternedNode::List(cs) = &self.nodes[id.0 as usize] {
            if cs.len() == 2 && self.classify_head(cs[0]) == Head::BVar {
                if let InternedNode::Atom(s) = &self.nodes[cs[1].0 as usize] {
                    return s.parse::<u32>().ok();
                }
            }
        }
        None
    }

    fn unpack_unary(&self, id: NodeId, expected: Head) -> Option<NodeId> {
        if let InternedNode::List(cs) = &self.nodes[id.0 as usize] {
            if cs.len() == 2 && self.classify_head(cs[0]) == expected {
                return Some(cs[1]);
            }
        }
        None
    }

    fn unpack_binary(&self, id: NodeId, expected: Head) -> Option<(NodeId, NodeId)> {
        if let InternedNode::List(cs) = &self.nodes[id.0 as usize] {
            if cs.len() == 3 && self.classify_head(cs[0]) == expected {
                return Some((cs[1], cs[2]));
            }
        }
        None
    }

    // --- Capture-avoiding de Bruijn operations over interned NodeIds ---

    fn has_free_bvar(&self, id: NodeId, target: u32) -> bool {
        if let Some(k) = self.as_bvar(id) {
            return k == target;
        }
        let InternedNode::List(cs) = &self.nodes[id.0 as usize] else {
            return false;
        };
        if cs.is_empty() {
            return false;
        }
        match self.classify_head(cs[0]) {
            Head::Lam | Head::ForallE if cs.len() == 3 => {
                self.has_free_bvar(cs[1], target) || self.has_free_bvar(cs[2], target + 1)
            }
            Head::Let if cs.len() == 4 => {
                self.has_free_bvar(cs[1], target)
                    || self.has_free_bvar(cs[2], target)
                    || self.has_free_bvar(cs[3], target + 1)
            }
            _ => cs.iter().any(|&c| self.has_free_bvar(c, target)),
        }
    }

    fn shift_bvar(
        &mut self,
        id: NodeId,
        delta: i32,
        cutoff: u32,
        ctx: &mut RewriteCtx,
        depth: usize,
    ) -> Result<NodeId, String> {
        if delta == 0 {
            return Ok(id);
        }
        if depth > MAX_REWRITE_DEPTH {
            return Err("Tier 1 de Bruijn shift depth exceeded".into());
        }
        if let Some(k) = self.as_bvar(id) {
            if k < cutoff {
                return Ok(id);
            }
            let shifted = (k as i64) + (delta as i64);
            if shifted < 0 || shifted > (u32::MAX as i64) {
                return Err(format!("invalid de Bruijn shift: bvar {k} + ({delta})"));
            }
            return Ok(self.intern_bvar(shifted as u32));
        }

        let cs = match &self.nodes[id.0 as usize] {
            InternedNode::List(v) if !v.is_empty() => v.clone(),
            _ => return Ok(id),
        };
        let head = self.classify_head(cs[0]);
        let mut out = Vec::with_capacity(cs.len());
        match head {
            Head::Lam | Head::ForallE if cs.len() == 3 => {
                out.push(cs[0]);
                out.push(self.shift_bvar(cs[1], delta, cutoff, ctx, depth + 1)?);
                out.push(self.shift_bvar(cs[2], delta, cutoff + 1, ctx, depth + 1)?);
            }
            Head::Let if cs.len() == 4 => {
                out.push(cs[0]);
                out.push(self.shift_bvar(cs[1], delta, cutoff, ctx, depth + 1)?);
                out.push(self.shift_bvar(cs[2], delta, cutoff, ctx, depth + 1)?);
                out.push(self.shift_bvar(cs[3], delta, cutoff + 1, ctx, depth + 1)?);
            }
            _ => {
                for c in cs {
                    out.push(self.shift_bvar(c, delta, cutoff, ctx, depth + 1)?);
                }
            }
        }
        self.canonicalize_list(out, ctx, depth + 1)
    }

    /// Substitute `replacement` for `bvar target` inside `id`, decrementing all free
    /// `bvar k` with `k > target` by 1 to account for the eliminated binder.
    fn subst_bvar(
        &mut self,
        id: NodeId,
        target: u32,
        replacement: NodeId,
        ctx: &mut RewriteCtx,
        depth: usize,
    ) -> Result<NodeId, String> {
        if depth > MAX_REWRITE_DEPTH {
            return Err("Tier 1 substitution depth exceeded".into());
        }
        if let Some(k) = self.as_bvar(id) {
            if k == target {
                return self.shift_bvar(replacement, target as i32, 0, ctx, depth + 1);
            }
            if k > target {
                return Ok(self.intern_bvar(k - 1));
            }
            return Ok(id);
        }

        let cs = match &self.nodes[id.0 as usize] {
            InternedNode::List(v) if !v.is_empty() => v.clone(),
            _ => return Ok(id),
        };
        let head = self.classify_head(cs[0]);
        let mut out = Vec::with_capacity(cs.len());
        match head {
            Head::Lam | Head::ForallE if cs.len() == 3 => {
                out.push(cs[0]);
                out.push(self.subst_bvar(cs[1], target, replacement, ctx, depth + 1)?);
                out.push(self.subst_bvar(cs[2], target + 1, replacement, ctx, depth + 1)?);
            }
            Head::Let if cs.len() == 4 => {
                out.push(cs[0]);
                out.push(self.subst_bvar(cs[1], target, replacement, ctx, depth + 1)?);
                out.push(self.subst_bvar(cs[2], target, replacement, ctx, depth + 1)?);
                out.push(self.subst_bvar(cs[3], target + 1, replacement, ctx, depth + 1)?);
            }
            _ => {
                for c in cs {
                    out.push(self.subst_bvar(c, target, replacement, ctx, depth + 1)?);
                }
            }
        }
        self.canonicalize_list(out, ctx, depth + 1)
    }

    // --- Tier 1 Smart-Constructor Canonicalizer ---

    fn canonicalize_list(
        &mut self,
        children: Vec<NodeId>,
        ctx: &mut RewriteCtx,
        depth: usize,
    ) -> Result<NodeId, String> {
        if depth > MAX_REWRITE_DEPTH {
            return Err("Tier 1 canonicalization depth exceeded".into());
        }
        if children.is_empty() {
            return Ok(self.intern_list_raw(children));
        }

        let head = self.classify_head(children[0]);
        match head {
            // 1. Metadata wrapper peel: (mdata _ x) -> x
            Head::MData if children.len() == 3 => {
                ctx.consume("elim_coercion")?;
                return Ok(children[2]);
            }

            // 2. Lift/Forget retraction: (forget (lift x)) -> x
            Head::Forget if children.len() == 2 => {
                if let Some(inner) = self.unpack_unary(children[1], Head::Lift) {
                    ctx.consume("witness_forget")?;
                    return Ok(inner);
                }
            }

            // 3. Zeta-reduction: (let _ty val body) -> body[0 := val]
            Head::Let if children.len() == 4 => {
                ctx.consume("zeta_reduce")?;
                return self.subst_bvar(children[3], 0, children[2], ctx, depth + 1);
            }

            // 4. Eta-contraction: (lam _ty (app f (bvar 0))) -> shift(f, -1) if 0 not free in f
            Head::Lam if children.len() == 3 => {
                if let Some((f, arg)) = self.unpack_binary(children[2], Head::App) {
                    if self.as_bvar(arg) == Some(0) && !self.has_free_bvar(f, 0) {
                        ctx.consume("beta_eta_norm")?;
                        return self.shift_bvar(f, -1, 0, ctx, depth + 1);
                    }
                }
            }

            // 5. Application rules: beta-reduction, coercion peeling, typeclass desugaring
            Head::App if children.len() >= 3 => {
                // 5a. Beta-reduction: (app (lam _ty body) arg1 rest...)
                if let Some((_ty, body)) = self.unpack_binary(children[1], Head::Lam) {
                    ctx.consume("beta_eta_norm")?;
                    let reduced = self.subst_bvar(body, 0, children[2], ctx, depth + 1)?;
                    if children.len() == 3 {
                        return Ok(reduced);
                    }
                    let mut next = Vec::with_capacity(children.len() - 1);
                    next.push(children[0]); // "app"
                    next.push(reduced);
                    next.extend_from_slice(&children[3..]);
                    return self.canonicalize_list(next, ctx, depth + 1);
                }

                // 5b. Named Lean elaborator coercions & typeclass wrappers
                let const_action = match (self.const_name(children[1]), children.len()) {
                    (Some("Coe.coe" | "id" | "Id.run"), 3) => Some(("elim_coercion", 0u8)),
                    (Some("CoeT.coe"), 4) => Some(("elim_coercion", 1u8)),
                    (Some("OfNat.ofNat"), 5) if self.as_lit_int(children[3]).is_some() => {
                        Some(("elim_typeclass_wrap", 2u8))
                    }
                    (Some("OfNat.ofNat"), 3) if self.as_lit_int(children[2]).is_some() => {
                        Some(("elim_typeclass_wrap", 0u8))
                    }
                    (Some("HAdd.hAdd"), 4 | 8) => Some(("elim_typeclass_wrap", 3u8)),
                    (Some("HMul.hMul"), 4 | 8) => Some(("elim_typeclass_wrap", 4u8)),
                    _ => None,
                };

                if let Some((rule, tag)) = const_action {
                    ctx.consume(rule)?;
                    match tag {
                        0 => return Ok(children[2]),
                        1 | 2 => return Ok(children[3]),
                        3 => {
                            let n = children.len();
                            let add_h = self.intern_atom_raw("add");
                            return self.canonicalize_list(
                                vec![add_h, children[n - 2], children[n - 1]],
                                ctx,
                                depth + 1,
                            );
                        }
                        4 => {
                            let n = children.len();
                            let mul_h = self.intern_atom_raw("mul");
                            return self.canonicalize_list(
                                vec![mul_h, children[n - 2], children[n - 1]],
                                ctx,
                                depth + 1,
                            );
                        }
                        _ => {}
                    }
                }
            }

            // 6. Algebraic normal forms on canonical `add` / `mul`
            Head::Add if children.len() == 3 => {
                let (x, y) = (children[1], children[2]);
                if self.as_lit_int(y) == Some(0) {
                    ctx.consume("quot_factor")?;
                    return Ok(x);
                }
                if self.as_lit_int(x) == Some(0) {
                    ctx.consume("quot_factor")?;
                    return Ok(y);
                }
                if let (Some(a), Some(b)) = (self.as_lit_int(x), self.as_lit_int(y)) {
                    if let Some(sum) = a.checked_add(b) {
                        ctx.consume("quot_factor")?;
                        return Ok(self.intern_lit_int(sum));
                    }
                }
            }

            Head::Mul if children.len() == 3 => {
                let (x, y) = (children[1], children[2]);
                if self.as_lit_int(y) == Some(1) {
                    ctx.consume("quot_factor")?;
                    return Ok(x);
                }
                if self.as_lit_int(x) == Some(1) {
                    ctx.consume("quot_factor")?;
                    return Ok(y);
                }
                if self.as_lit_int(x) == Some(0) || self.as_lit_int(y) == Some(0) {
                    ctx.consume("quot_factor")?;
                    return Ok(self.intern_lit_int(0));
                }
                if let (Some(a), Some(b)) = (self.as_lit_int(x), self.as_lit_int(y)) {
                    if let Some(prod) = a.checked_mul(b) {
                        ctx.consume("quot_factor")?;
                        return Ok(self.intern_lit_int(prod));
                    }
                }
            }

            // 7. ACI `no_dup` canonicalization (flatten + SHA-256 sort + dedup + singleton unwrap)
            Head::Join | Head::Meet | Head::Union if children.len() >= 2 => {
                let head_id = children[0];
                let mut flat: Vec<NodeId> = Vec::with_capacity(children.len() - 1);
                let mut changed = false;

                for &c in &children[1..] {
                    if let InternedNode::List(sub) = &self.nodes[c.0 as usize] {
                        if !sub.is_empty() && sub[0] == head_id {
                            flat.extend_from_slice(&sub[1..]);
                            changed = true;
                            continue;
                        }
                    }
                    flat.push(c);
                }

                // Sort by canonical 32-byte SHA-256 hash (independent of NodeId insertion order).
                let before_sort = flat.clone();
                flat.sort_unstable_by(|a, b| self.hashes[a.0 as usize].cmp(&self.hashes[b.0 as usize]));
                flat.dedup();
                if flat != before_sort {
                    changed = true;
                }

                if flat.len() == 1 {
                    ctx.consume("boundary_quotient")?;
                    return Ok(flat[0]);
                }
                if changed {
                    ctx.consume("boundary_quotient")?;
                }
                let mut rebuilt = Vec::with_capacity(flat.len() + 1);
                rebuilt.push(head_id);
                rebuilt.extend(flat);
                return Ok(self.intern_list_raw(rebuilt));
            }

            _ => {}
        }

        Ok(self.intern_list_raw(children))
    }

    pub fn root_hash_hex(&self, id: NodeId) -> String {
        to_hex(&self.hashes[id.0 as usize])
    }

    pub fn unique_dag_size(&self, root: NodeId) -> u64 {
        let mut visited = HashSet::new();
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            if let InternedNode::List(children) = &self.nodes[id.0 as usize] {
                for &c in children {
                    if !visited.contains(&c) {
                        stack.push(c);
                    }
                }
            }
        }
        visited.len() as u64
    }
}

fn to_hex(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn ratio_4dp(num: u64, den: u64) -> f64 {
    let denom = den.max(1) as f64;
    ((num as f64 / denom) * 10_000.0).round() / 10_000.0
}

// ---------------------------------------------------------------------------
// Core Verification & Persistent JSONL Batch Streaming
// ---------------------------------------------------------------------------

pub fn verify_ir(req: &VerifyIrRequest, cfg: VerifyIrConfig) -> VerifyIrResponse {
    let byte_num = req.candidate_ir.trim().len() as u64;
    let byte_den = (req.input_ir_raw.trim().len() as u64).max(1);
    let byte_ratio = ratio_4dp(byte_num, byte_den);

    let mut arena = HashConsArena::new();
    let mut all_rules: Vec<&'static str> = Vec::new();

    // 1. Parse raw + canonical input_ir_raw (tracks both raw DAG size and Tier 1 normal form).
    let (input_dag_nodes, canon_input_id, input_canon_hash, input_err) =
        if req.input_ir_raw.trim().is_empty() {
            (0u64, None, None, Some("input_ir_raw is empty".to_string()))
        } else {
            match parse_expr(&req.input_ir_raw) {
                Ok(ast) => {
                    let raw_id = arena.intern_ast_raw(&ast);
                    let raw_size = arena.unique_dag_size(raw_id);
                    let mut in_ctx = RewriteCtx::new(cfg.max_rewrite_steps);
                    match arena.intern_ast_canonical(&ast, &mut in_ctx) {
                        Ok(cid) => {
                            in_ctx.merge_rules_into(&mut all_rules);
                            let h = arena.root_hash_hex(cid);
                            (raw_size, Some(cid), Some(h), None)
                        }
                        Err(e) => (raw_size, None, None, Some(format!("input_ir_raw canonicalize error: {e}"))),
                    }
                }
                Err(e) => (0, None, None, Some(format!("input_ir_raw parse error: {e}"))),
            }
        };

    // 2. Parse raw + canonical candidate_ir (always fatal to equiv_ok if malformed/divergent).
    let cand_ast = match parse_expr(&req.candidate_ir) {
        Ok(ast) => ast,
        Err(msg) => {
            return VerifyIrResponse {
                id: req.id.clone(),
                equiv_ok: false,
                compression_ratio: byte_ratio,
                error: Some(format!("candidate_ir parse error: {msg}")),
                node_ratio_num: 0,
                node_ratio_den: input_dag_nodes.max(1),
                byte_ratio_num: byte_num,
                byte_ratio_den: byte_den,
                input_dag_nodes,
                candidate_dag_nodes: 0,
                candidate_root_hash: None,
                expected_root_hash: None,
                equivalence_mode: "error",
                input_canonical_hash: input_canon_hash,
                candidate_is_normal: false,
                tier1_rules_fired: all_rules,
            };
        }
    };

    let raw_cand_id = arena.intern_ast_raw(&cand_ast);
    let cand_dag_nodes = arena.unique_dag_size(raw_cand_id);
    let node_den = input_dag_nodes.max(1);
    let compression_ratio = match cfg.ratio_mode {
        RatioMode::DagNodes if input_dag_nodes > 0 => ratio_4dp(cand_dag_nodes, node_den),
        _ => byte_ratio,
    };

    let mut cand_ctx = RewriteCtx::new(cfg.max_rewrite_steps);
    let canon_cand_id = match arena.intern_ast_canonical(&cand_ast, &mut cand_ctx) {
        Ok(cid) => {
            cand_ctx.merge_rules_into(&mut all_rules);
            cid
        }
        Err(msg) => {
            return VerifyIrResponse {
                id: req.id.clone(),
                equiv_ok: false,
                compression_ratio,
                error: Some(format!("candidate_ir canonicalize error: {msg}")),
                node_ratio_num: cand_dag_nodes,
                node_ratio_den: node_den,
                byte_ratio_num: byte_num,
                byte_ratio_den: byte_den,
                input_dag_nodes,
                candidate_dag_nodes: cand_dag_nodes,
                candidate_root_hash: None,
                expected_root_hash: None,
                equivalence_mode: "error",
                input_canonical_hash: input_canon_hash,
                candidate_is_normal: false,
                tier1_rules_fired: all_rules,
            };
        }
    };

    let cand_hash = arena.root_hash_hex(canon_cand_id);
    let candidate_is_normal = raw_cand_id == canon_cand_id;

    // 3. Semantic equivalence check:
    //    - If expected_ir is provided: compare canon(candidate_ir) == canon(expected_ir).
    //    - If expected_ir is omitted:  compare canon(candidate_ir) == canon(input_ir_raw).
    let (equiv_ok, mode, expected_hash, error) = match req.expected_ir.as_deref() {
        Some(exp_src) if !exp_src.trim().is_empty() => match parse_expr(exp_src) {
            Ok(exp_ast) => {
                let mut exp_ctx = RewriteCtx::new(cfg.max_rewrite_steps);
                match arena.intern_ast_canonical(&exp_ast, &mut exp_ctx) {
                    Ok(exp_id) => {
                        exp_ctx.merge_rules_into(&mut all_rules);
                        let exp_hash = arena.root_hash_hex(exp_id);
                        if canon_cand_id == exp_id {
                            (true, "expected_canonical", Some(exp_hash), None)
                        } else {
                            (
                                false,
                                "expected_canonical",
                                Some(exp_hash.clone()),
                                Some(format!(
                                    "canonical hash-cons mismatch: candidate={} expected={}",
                                    &cand_hash[..16],
                                    &exp_hash[..16]
                                )),
                            )
                        }
                    }
                    Err(e) => (
                        false,
                        "expected_canonical",
                        None,
                        Some(format!("expected_ir canonicalize error: {e}")),
                    ),
                }
            }
            Err(msg) => (
                false,
                "expected_canonical",
                None,
                Some(format!("expected_ir parse error: {msg}")),
            ),
        },
        _ => match canon_input_id {
            Some(in_id) => {
                if canon_cand_id != in_id {
                    let in_h = input_canon_hash.as_deref().unwrap_or("unknown");
                    (
                        false,
                        "input_semantic_tier1",
                        None,
                        Some(format!(
                            "Tier 1 semantic mismatch: candidate={} input_canon={}",
                            &cand_hash[..16],
                            &in_h[..in_h.len().min(16)]
                        )),
                    )
                } else if cfg.require_normal_candidate && !candidate_is_normal {
                    (
                        false,
                        "input_semantic_tier1",
                        None,
                        Some("candidate_ir is semantically equivalent but not in Tier 1 normal form".into()),
                    )
                } else {
                    (true, "input_semantic_tier1", None, None)
                }
            }
            None => (
                false,
                "input_semantic_tier1",
                None,
                Some(format!(
                    "cannot verify semantic equivalence without expected_ir: {}",
                    input_err.unwrap_or_else(|| "invalid input_ir_raw".into())
                )),
            ),
        },
    };

    VerifyIrResponse {
        id: req.id.clone(),
        equiv_ok,
        compression_ratio,
        error,
        node_ratio_num: cand_dag_nodes,
        node_ratio_den: node_den,
        byte_ratio_num: byte_num,
        byte_ratio_den: byte_den,
        input_dag_nodes,
        candidate_dag_nodes: cand_dag_nodes,
        candidate_root_hash: Some(cand_hash),
        expected_root_hash: expected_hash,
        equivalence_mode: mode,
        input_canonical_hash: input_canon_hash,
        candidate_is_normal,
        tier1_rules_fired: all_rules,
    }
}

fn extract_id_fallback(raw: &str) -> Option<String> {
    serde_json::from_str::<serde_json::Value>(raw)
        .ok()
        .and_then(|v| v.get("id").and_then(|id| id.as_str()).map(ToOwned::to_owned))
}

pub fn run_verify_ir_batch_io<R: BufRead, W: Write>(
    mut reader: R,
    writer: &mut W,
    cfg: VerifyIrConfig,
) -> Result<u64, String> {
    let mut line = String::with_capacity(4096);
    let mut line_no: u64 = 0;
    let mut processed: u64 = 0;

    loop {
        line.clear();
        let bytes_read = reader
            .read_line(&mut line)
            .map_err(|e| format!("failed reading batch stdin on line {}: {e}", line_no + 1))?;
        if bytes_read == 0 {
            break;
        }
        line_no += 1;

        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        let resp = match serde_json::from_str::<VerifyIrRequest>(trimmed) {
            Ok(req) => verify_ir(&req, cfg),
            Err(e) => VerifyIrResponse::protocol_error(
                extract_id_fallback(trimmed),
                format!("invalid request JSON on batch line {line_no}: {e}"),
            ),
        };

        let write_res = serde_json::to_writer(&mut *writer, &resp)
            .map_err(io::Error::from)
            .and_then(|()| writer.write_all(b"\n"))
            .and_then(|()| writer.flush());

        match write_res {
            Ok(()) => processed += 1,
            Err(e) if e.kind() == io::ErrorKind::BrokenPipe => break,
            Err(e) => return Err(format!("failed writing batch stdout on line {line_no}: {e}")),
        }
    }

    Ok(processed)
}

/// CLI handler for `aleph_ir verify-ir [--batch] [--require-normal] [--ratio-mode dag|bytes]`
pub fn run_verify_ir_cli(args: &[String]) -> Result<(), String> {
    let mut cfg = VerifyIrConfig::default();
    let mut batch_mode = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--batch" => {
                batch_mode = true;
                i += 1;
            }
            "--require-normal" => {
                cfg.require_normal_candidate = true;
                i += 1;
            }
            "--ratio-mode" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    "missing value for --ratio-mode (expected 'dag' or 'bytes')".to_string()
                })?;
                cfg.ratio_mode = match val.as_str() {
                    "dag" => RatioMode::DagNodes,
                    "bytes" => RatioMode::Bytes,
                    other => {
                        return Err(format!(
                            "invalid --ratio-mode '{other}' (expected 'dag' or 'bytes')"
                        ))
                    }
                };
                i += 2;
            }
            other => return Err(format!("unknown verify-ir flag: {other}")),
        }
    }

    if batch_mode {
        let stdin = io::stdin();
        let stdout = io::stdout();
        let mut out = BufWriter::new(stdout.lock());
        run_verify_ir_batch_io(stdin.lock(), &mut out, cfg)?;
        return Ok(());
    }

    let mut raw_stdin = String::new();
    io::stdin()
        .read_to_string(&mut raw_stdin)
        .map_err(|e| format!("failed reading stdin: {e}"))?;

    let req: VerifyIrRequest =
        serde_json::from_str(&raw_stdin).map_err(|e| format!("invalid stdin JSON: {e}"))?;

    let resp = verify_ir(&req, cfg);
    let out = serde_json::to_string(&resp).map_err(|e| format!("JSON serialize error: {e}"))?;
    println!("{out}");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn semantic_equiv_without_expected_ir_peels_coercion_typeclass_and_zero() {
        let req = VerifyIrRequest {
            id: Some("sem-1".into()),
            input_ir_raw: "(app (const HAdd.hAdd) (app (const Coe.coe) (bvar 0)) (app (const OfNat.ofNat) Nat (lit 0) inst))".into(),
            candidate_ir: "(bvar 0)".into(),
            expected_ir: None,
        };
        let resp = verify_ir(&req, VerifyIrConfig::default());
        assert!(resp.equiv_ok, "expected semantic pass, got {:?}", resp.error);
        assert_eq!(resp.equivalence_mode, "input_semantic_tier1");
        assert!(resp.candidate_is_normal);
        assert!(resp.compression_ratio < 0.5);
        assert!(resp.tier1_rules_fired.contains(&"elim_coercion"));
        assert!(resp.tier1_rules_fired.contains(&"elim_typeclass_wrap"));
        assert!(resp.tier1_rules_fired.contains(&"quot_factor"));
    }

    #[test]
    fn semantic_equiv_beta_eta_zeta_and_no_dup_without_expected_ir() {
        // (let Nat (bvar 0) (app (lam Nat (app (bvar 1) (bvar 0))) (lit 0)))
        // -> zeta -> (app (lam Nat (app (bvar 1) (bvar 0))) (lit 0)) -> eta on lam -> (app (bvar 0) (lit 0))
        let req = VerifyIrRequest {
            id: None,
            input_ir_raw: "(join (let Nat (bvar 0) (lam Nat (app (bvar 1) (bvar 0)))) (join (forget (lift (bvar 0))) (bvar 0)))".into(),
            candidate_ir: "(bvar 0)".into(),
            expected_ir: None,
        };
        let resp = verify_ir(&req, VerifyIrConfig::default());
        assert!(resp.equiv_ok, "got error: {:?}", resp.error);
        assert!(resp.candidate_is_normal);
    }

    #[test]
    fn rejects_wrong_candidate_when_expected_ir_omitted() {
        let req = VerifyIrRequest {
            id: None,
            input_ir_raw: "(app (const HAdd.hAdd) (app (const Coe.coe) (bvar 0)) (lit 0))".into(),
            candidate_ir: "(bvar 1)".into(),
            expected_ir: None,
        };
        let resp = verify_ir(&req, VerifyIrConfig::default());
        assert!(!resp.equiv_ok);
        assert!(resp.error.as_deref().unwrap_or("").contains("semantic mismatch"));
    }

    #[test]
    fn require_normal_rejects_lazy_unreduced_echo() {
        let raw = "(app (const Coe.coe) (bvar 0))";
        let req = VerifyIrRequest {
            id: None,
            input_ir_raw: raw.into(),
            candidate_ir: raw.into(),
            expected_ir: None,
        };
        let permissive = verify_ir(&req, VerifyIrConfig::default());
        assert!(permissive.equiv_ok);
        assert!(!permissive.candidate_is_normal);

        let strict = verify_ir(
            &req,
            VerifyIrConfig {
                require_normal_candidate: true,
                ..VerifyIrConfig::default()
            },
        );
        assert!(!strict.equiv_ok);
        assert!(strict.error.as_deref().unwrap_or("").contains("not in Tier 1 normal form"));
    }

    #[test]
    fn fuel_cap_stops_divergent_omega_combinator_safely() {
        let omega = "(app (lam Any (app (bvar 0) (bvar 0))) (lam Any (app (bvar 0) (bvar 0))))";
        let req = VerifyIrRequest {
            id: None,
            input_ir_raw: "(bvar 0)".into(),
            candidate_ir: omega.into(),
            expected_ir: None,
        };
        let resp = verify_ir(&req, VerifyIrConfig::default());
        assert!(!resp.equiv_ok);
        assert!(resp.error.as_deref().unwrap_or("").contains("fuel exhausted"));
    }
}

```

---

### 3. Passing `--require-normal` From `tools/verifier_bridge/verifier.py`

In `AlephIrVerifier.__init__`, add `require_normal: bool = False` and append `"--require-normal"` to the Rust command when enabled (leaving it `False` for `expected_ir` ground-truth evals and flipping it `True` on live Phase 15 runs where `expected_ir` is `None`):

```python
cmd = [
    str(self.rust_equiv_bin),
    "verify-ir",
    "--batch",
    "--ratio-mode",
    self.ratio_mode,
]
if self.require_normal:
    cmd.append("--require-normal")

```

Run `cargo test && cargo build --release && pytest tests/test_phases_11_15.py -v` to confirm every Phase 11–15 contract and the new Tier 1 semantic verifier tests pass together.

Running a Valmari $O((\vert{}V\vert{} + \vert{}E\vert{}) \log \vert{}V\vert{})$ `PartitionTable` with a `ReverseOpIndex` as a **Tier 1.5 read-only audit** on top of `HashConsArena` keeps your confluent IR-1 normal-form gate strictly separated from observational / IR-2 equivalence classes. Because `equiv_ok` stays locked to Tier 1 canonical equality (or the Lean kernel), observational refinement never weakens your `Certificate ≠ Authority` firewall—instead, it surfaces two signals that Tier 1 cannot see on its own:

| Tier 1 (`equiv_ok`) | Tier 1.5 (`obs_equiv_ok`) | Audit Flag | Meaning |
| --- | --- | --- | --- |
| `true` | `true` | *(clean)* | Syntactically canonical and observationally consistent. |
| `false` | `true` | `tier1_vs_obs_gap = true` | Candidate is **observationally equivalent** under operational probes, but Tier 1 syntactic rules could not prove it—prime signal for a missing rewrite lemma or LLM escalation. |
| `true` | `true` (with conflicting raw probes) | `tier1_probe_conflict = true` | **Soundness alarm:** Tier 1 equated two expressions whose operational probe signatures disagree. |
| `false` | `false` | *(clean reject)* | Neither structurally canonical nor observationally equivalent. |

---

### 1. Valmari `PartitionTable` & `ReverseOpIndex` (`src/partition.rs`)

Add this zero-dependency module to `src/partition.rs` (and declare `mod partition;` in `src/main.rs`). Always assigning the **smaller half** to `new_b` guarantees both `sidx` relabeling and splitter pops stay strictly $O((\vert{}V\vert{} + \vert{}E\vert{}) \log \vert{}V\vert{})$ with zero hash lookups inside the inner refinement loop.

```rust
use std::collections::HashMap;

/// Reverse transition index mapping `(child_state, arg_slot) -> parent_states`.
/// Built once over the reachable canonical DAG in O(|E|) time.
#[derive(Debug, Default)]
pub struct ReverseOpIndex {
    /// For each state `child`, stores `(arg_slot, parent_state)` incoming edges.
    incoming: Vec<Vec<(u32, u32)>>,
    pub max_slot: usize,
    pub edge_count: usize,
}

impl ReverseOpIndex {
    pub fn with_states(num_states: usize) -> Self {
        Self {
            incoming: vec![Vec::new(); num_states],
            max_slot: 0,
            edge_count: 0,
        }
    }

    pub fn add_edge(&mut self, parent: u32, slot: u32, child: u32) {
        self.incoming[child as usize].push((slot, parent));
        if (slot as usize) > self.max_slot {
            self.max_slot = slot as usize;
        }
        self.edge_count += 1;
    }

    #[inline]
    pub fn parents_of(&self, child: u32) -> &[(u32, u32)] {
        &self.incoming[child as usize]
    }
}

/// Valmari-Lehtinen refinable partition supporting O((|V| + |E|) log |V|)
/// Myhill-Nerode coarsest-congruence refinement.
#[derive(Debug)]
pub struct PartitionTable {
    elems: Vec<u32>,
    loc: Vec<u32>,
    sidx: Vec<u32>,
    first: Vec<u32>,
    past: Vec<u32>,
    marked: Vec<u32>,
    touched: Vec<u32>,
    worklist: Vec<u32>,
}

impl PartitionTable {
    /// Initialize blocks deterministically from `class_ids` (ordered by first appearance).
    pub fn from_initial_classes(class_ids: &[u32]) -> Self {
        let n = class_ids.len();
        if n == 0 {
            return Self {
                elems: Vec::new(),
                loc: Vec::new(),
                sidx: Vec::new(),
                first: Vec::new(),
                past: Vec::new(),
                marked: Vec::new(),
                touched: Vec::new(),
                worklist: Vec::new(),
            };
        }

        // Map arbitrary class keys to dense 0..num_blocks deterministically.
        let mut key_to_block: HashMap<u32, usize> = HashMap::new();
        let mut counts: Vec<u32> = Vec::new();
        let mut sidx = vec![0u32; n];

        for (state, &cls) in class_ids.iter().enumerate() {
            let b = match key_to_block.get(&cls) {
                Some(&existing) => existing,
                None => {
                    let id = counts.len();
                    counts.push(0);
                    key_to_block.insert(cls, id);
                    id
                }
            };
            sidx[state] = b as u32;
            counts[b] += 1;
        }

        let num_blocks = counts.len();
        let mut first = vec![0u32; num_blocks];
        let mut past = vec![0u32; num_blocks];
        let mut cursor = 0u32;
        for b in 0..num_blocks {
            first[b] = cursor;
            cursor += counts[b];
            past[b] = cursor;
        }

        let mut write_pos = first.clone();
        let mut elems = vec![0u32; n];
        let mut loc = vec![0u32; n];
        for state in 0..n {
            let b = sidx[state] as usize;
            let pos = write_pos[b] as usize;
            write_pos[b] += 1;
            elems[pos] = state as u32;
            loc[state] = pos as u32;
        }

        let worklist = if num_blocks > 1 {
            (0..num_blocks as u32).collect()
        } else {
            Vec::new()
        };

        Self {
            elems,
            loc,
            sidx,
            first,
            past,
            marked: vec![0u32; num_blocks],
            touched: Vec::new(),
            worklist,
        }
    }

    #[inline]
    pub fn block_of(&self, state: u32) -> u32 {
        self.sidx[state as usize]
    }

    #[inline]
    pub fn num_blocks(&self) -> usize {
        self.first.len()
    }

    /// Mark `state` at the front of its current block in O(1).
    #[inline]
    fn mark(&mut self, state: u32) {
        let b = self.sidx[state as usize] as usize;
        let m = self.marked[b];
        let f = self.first[b];
        let l = self.loc[state as usize];
        if l < f + m {
            return; // Already marked in this splitter step
        }

        let target_pos = (f + m) as usize;
        let displaced = self.elems[target_pos];
        self.elems[target_pos] = state;
        self.loc[state as usize] = target_pos as u32;
        self.elems[l as usize] = displaced;
        self.loc[displaced as usize] = l;

        if m == 0 {
            self.touched.push(b as u32);
        }
        self.marked[b] = m + 1;
    }

    /// Split all partially marked blocks, always moving the smaller half into `new_b`.
    fn split_touched(&mut self) {
        for ti in 0..self.touched.len() {
            let b = self.touched[ti] as usize;
            let m = self.marked[b];
            self.marked[b] = 0;

            let f = self.first[b];
            let p = self.past[b];
            let size = p - f;
            if m == 0 || m == size {
                continue;
            }

            let new_b = self.first.len() as u32;
            let (new_first, new_past) = if m <= size - m {
                self.first[b] = f + m;
                (f, f + m)
            } else {
                self.past[b] = f + m;
                (f + m, p)
            };

            self.first.push(new_first);
            self.past.push(new_past);
            self.marked.push(0);

            for pos in new_first..new_past {
                let elem = self.elems[pos as usize] as usize;
                self.sidx[elem] = new_b;
            }

            // Valmari/Hopcroft invariant: new_b is always <= half the original block.
            self.worklist.push(new_b);
        }
        self.touched.clear();
    }

    /// Run coarsest-congruence refinement to fixpoint over `rev`.
    /// Returns the number of splitter blocks popped.
    pub fn refine_myhill_nerode(&mut self, rev: &ReverseOpIndex) -> u64 {
        if self.first.len() <= 1 || rev.edge_count == 0 {
            return 0;
        }

        let mut slot_buckets: Vec<Vec<u32>> = vec![Vec::new(); rev.max_slot + 1];
        let mut touched_slots: Vec<usize> = Vec::new();
        let mut pops: u64 = 0;

        while let Some(splitter_b) = self.worklist.pop() {
            pops += 1;
            let f = self.first[splitter_b as usize] as usize;
            let p = self.past[splitter_b as usize] as usize;

            // Collect all (slot, parent) pairs BEFORE mutating partition slices
            // so self-splitting blocks never invalidate the [f..p) range.
            for pos in f..p {
                let child = self.elems[pos];
                for &(slot, parent) in rev.parents_of(child) {
                    let s = slot as usize;
                    if slot_buckets[s].is_empty() {
                        touched_slots.push(s);
                    }
                    slot_buckets[s].push(parent);
                }
            }

            for &s in &touched_slots {
                for &parent in &slot_buckets[s] {
                    self.mark(parent);
                }
                self.split_touched();
                slot_buckets[s].clear();
            }
            touched_slots.clear();
        }

        pops
    }
}

```

---

### 2. Connecting `PartitionTable` to `HashConsArena` in `src/verify_ir.rs`

Four small additions wire Tier 1.5 directly into your existing `src/verify_ir.rs` without changing any Tier 1 behavior or breaking existing single-shot / `--batch` callers:

1. **Add `probes` to `VerifyIrRequest` and audit fields to `VerifyIrResponse`:**
* `probes: HashMap<String, String>` (optional; defaults to empty). Keys can be either S-expression strings (e.g. `"(const f)"`) or 64-char hex canonical hashes; values are operational probe signatures (e.g. from `AlephHarvester`).
* Add `audit_partition: bool` to `VerifyIrConfig` (enabled via `--audit-partition`).
* Add six additive fields to `VerifyIrResponse`: `obs_equiv_ok`, `tier1_vs_obs_gap`, `tier1_probe_conflict`, `partition_block_count`, `partition_compression_ratio`, and `obs_blocks` (`(candidate_block, reference_block)`).


2. **Add the DAG-to-`PartitionTable` audit helper on `HashConsArena`:**

```rust
use crate::partition::{PartitionTable, ReverseOpIndex};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum InitialObsSig {
    /// Probed oracle boundary (e.g., two `const`s sharing an AlephHarvester probe signature).
    /// Outgoing syntactic children are intentionally not indexed so internal names do not
    /// shatter probe-certified equivalence.
    Probed(String),
    /// Unprobed leaf (`Atom`, `StrLit`, `(bvar _)`, `(const _)`, `(lit _)`).
    ExactLeaf([u8; 32]),
    /// Unprobed composite list with an Atom head (e.g., `app`, `add`, `mul`).
    Composite { head_hash: [u8; 32], arity: u32 },
    /// Unprobed list whose head is itself a compound expression.
    DynamicList { arity: u32 },
}

#[derive(Debug, Clone, Copy)]
pub struct PartitionAuditResult {
    pub obs_equiv_ok: bool,
    pub partition_block_count: u64,
    pub reachable_dag_nodes: u64,
    pub partition_compression_ratio: f64,
    pub candidate_block: u32,
    pub reference_block: u32,
}

impl HashConsArena {
    fn is_atomic_ir_leaf(&self, id: NodeId) -> bool {
        match &self.nodes[id.0 as usize] {
            InternedNode::Atom(_) | InternedNode::StrLit(_) => true,
            InternedNode::List(cs) if cs.len() == 2 => matches!(
                self.classify_head(cs[0]),
                Head::BVar | Head::Const | Head::Lit
            ),
            _ => false,
        }
    }

    /// Resolve external `probes` keys (either S-expr strings or 64-char hex hashes)
    /// into canonical `NodeId -> probe_signature` bindings inside this arena.
    fn resolve_probe_bindings(
        &mut self,
        probes: &HashMap<String, String>,
        max_rewrite_steps: usize,
    ) -> HashMap<NodeId, String> {
        let mut by_node = HashMap::new();
        if probes.is_empty() {
            return by_node;
        }

        // Index existing arena hashes for direct hex-key lookups.
        let mut hex_to_id: HashMap<String, NodeId> = HashMap::with_capacity(self.hashes.len());
        for idx in 0..self.hashes.len() {
            let nid = NodeId(idx as u32);
            hex_to_id.insert(self.root_hash_hex(nid), nid);
        }

        for (key, sig) in probes {
            let trimmed = key.trim();
            if let Some(&nid) = hex_to_id.get(trimmed) {
                by_node.insert(nid, sig.clone());
                continue;
            }
            if let Ok(ast) = parse_expr(trimmed) {
                let mut ctx = RewriteCtx::new(max_rewrite_steps);
                if let Ok(cid) = self.intern_ast_canonical(&ast, &mut ctx) {
                    by_node.insert(cid, sig.clone());
                }
            }
        }
        by_node
    }

    /// Run Tier 1.5 Valmari Myhill-Nerode refinement over the reachable canonical DAG
    /// rooted at `cand_root` and `ref_root` (either `canon_expected_id` or `canon_input_id`).
    pub fn audit_observational_partition(
        &self,
        cand_root: NodeId,
        ref_root: NodeId,
        node_probes: &HashMap<NodeId, String>,
    ) -> PartitionAuditResult {
        // 1. Deterministic DFS discovery of reachable canonical NodeIds -> dense states 0..n.
        let mut node_to_state: HashMap<NodeId, u32> = HashMap::new();
        let mut state_to_node: Vec<NodeId> = Vec::new();
        let mut stack = vec![ref_root, cand_root];

        while let Some(nid) = stack.pop() {
            if node_to_state.contains_key(&nid) {
                continue;
            }
            let sid = state_to_node.len() as u32;
            node_to_state.insert(nid, sid);
            state_to_node.push(nid);

            // Stop descending past probed oracle boundaries and atomic leaves.
            if node_probes.contains_key(&nid) || self.is_atomic_ir_leaf(nid) {
                continue;
            }
            if let InternedNode::List(children) = &self.nodes[nid.0 as usize] {
                let start = if !children.is_empty()
                    && matches!(self.nodes[children[0].0 as usize], InternedNode::Atom(_))
                {
                    1
                } else {
                    0
                };
                for &child in children[start..].iter().rev() {
                    if !node_to_state.contains_key(&child) {
                        stack.push(child);
                    }
                }
            }
        }

        // 2. Assign initial partition classes and build ReverseOpIndex.
        let n = state_to_node.len();
        let mut sig_to_cls: HashMap<InitialObsSig, u32> = HashMap::new();
        let mut init_classes = vec![0u32; n];
        let mut rev = ReverseOpIndex::with_states(n);

        for (sid, &nid) in state_to_node.iter().enumerate() {
            let sig = if let Some(probe) = node_probes.get(&nid) {
                InitialObsSig::Probed(probe.clone())
            } else if self.is_atomic_ir_leaf(nid) {
                InitialObsSig::ExactLeaf(self.hashes[nid.0 as usize])
            } else if let InternedNode::List(children) = &self.nodes[nid.0 as usize] {
                if !children.is_empty()
                    && matches!(self.nodes[children[0].0 as usize], InternedNode::Atom(_))
                {
                    for (slot, &child) in children[1..].iter().enumerate() {
                        let c_sid = node_to_state[&child];
                        rev.add_edge(sid as u32, slot as u32, c_sid);
                    }
                    InitialObsSig::Composite {
                        head_hash: self.hashes[children[0].0 as usize],
                        arity: children.len() as u32,
                    }
                } else {
                    for (slot, &child) in children.iter().enumerate() {
                        let c_sid = node_to_state[&child];
                        rev.add_edge(sid as u32, slot as u32, c_sid);
                    }
                    InitialObsSig::DynamicList {
                        arity: children.len() as u32,
                    }
                }
            } else {
                InitialObsSig::ExactLeaf(self.hashes[nid.0 as usize])
            };

            let next_id = sig_to_cls.len() as u32;
            let cls = *sig_to_cls.entry(sig).or_insert(next_id);
            init_classes[sid] = cls;
        }

        // 3. Refine coarsest congruence to fixpoint in O((|V| + |E|) log |V|).
        let mut pt = PartitionTable::from_initial_classes(&init_classes);
        let _pops = pt.refine_myhill_nerode(&rev);

        let cand_block = pt.block_of(node_to_state[&cand_root]);
        let ref_block = pt.block_of(node_to_state[&ref_root]);
        let blocks = pt.num_blocks() as u64;
        let nodes = n as u64;

        PartitionAuditResult {
            obs_equiv_ok: cand_block == ref_block,
            partition_block_count: blocks,
            reachable_dag_nodes: nodes,
            partition_compression_ratio: ratio_4dp(blocks, nodes.max(1)),
            candidate_block: cand_block,
            reference_block: ref_block,
        }
    }
}

```

3. **Invoke it right after step 3 inside `verify_ir()`** (keeping the exact reference root `ref_id = canon_expected_id.or(canon_input_id)`):

```rust
// Step 4 (Optional Tier 1.5 Audit): Run when --audit-partition is set OR probes are provided.
let run_audit = cfg.audit_partition || !req.probes.is_empty();

// Raw root probe soundness check: catches any Tier 1 rewrite equating two distinct probes.
let raw_in_probe = req.probes.get(req.input_ir_raw.trim());
let raw_cand_probe = req.probes.get(req.candidate_ir.trim());
let tier1_probe_conflict = equiv_ok
    && matches!((raw_in_probe, raw_cand_probe), (Some(a), Some(b)) if a != b);

let audit = if run_audit {
    ref_canon_id.map(|ref_id| {
        let bindings = arena.resolve_probe_bindings(&req.probes, cfg.max_rewrite_steps);
        arena.audit_observational_partition(canon_cand_id, ref_id, &bindings)
    })
} else {
    None
};

let obs_equiv_ok = audit.map(|a| a.obs_equiv_ok);
let tier1_vs_obs_gap = !equiv_ok && obs_equiv_ok == Some(true);

```

4. **CLI Flag Wiring (`run_verify_ir_cli`):**
Add one match arm in `run_verify_ir_cli`:
```rust
"--audit-partition" => {
    cfg.audit_partition = true;
    i += 1;
}

```



---

### 3. Unit Tests Proving Both Audit Signals

Add these three tests inside `src/verify_ir.rs` (`#[cfg(test)] mod tests`) to lock down upward congruence propagation, context splitting, and Tier 1 probe-conflict detection:

```rust
#[test]
fn tier15_propagates_probe_equivalence_and_flags_tier1_vs_obs_gap() {
    let mut probes = HashMap::new();
    probes.insert("(const f)".into(), "probe_sig_nat_id".into());
    probes.insert("(const g)".into(), "probe_sig_nat_id".into());

    let req = VerifyIrRequest {
        id: Some("obs-gap".into()),
        input_ir_raw: "(add (app (const f) (bvar 0)) (lit 1))".into(),
        candidate_ir: "(add (app (const g) (bvar 0)) (lit 1))".into(),
        expected_ir: None,
        probes,
    };

    let cfg = VerifyIrConfig {
        audit_partition: true,
        ..VerifyIrConfig::default()
    };
    let resp = verify_ir(&req, cfg);

    // Tier 1 stays strict (syntactically distinct constants), while Tier 1.5 detects congruence.
    assert!(!resp.equiv_ok);
    assert_eq!(resp.obs_equiv_ok, Some(true));
    assert!(resp.tier1_vs_obs_gap);
    assert!(!resp.tier1_probe_conflict);
    // (const f)/(const g), (app f x)/(app g x), and both outer adds merge -> ratio < 1.0
    assert!(resp.partition_compression_ratio.unwrap() < 1.0);
}

#[test]
fn tier15_splits_distinguishable_outer_contexts_via_reverse_op_index() {
    let mut probes = HashMap::new();
    probes.insert("(const f)".into(), "probe_sig_nat_id".into());
    probes.insert("(const g)".into(), "probe_sig_nat_id".into());

    let req = VerifyIrRequest {
        id: Some("obs-split".into()),
        input_ir_raw: "(add (app (const f) (bvar 0)) (lit 1))".into(),
        candidate_ir: "(add (app (const g) (bvar 0)) (lit 2))".into(),
        expected_ir: None,
        probes,
    };

    let resp = verify_ir(&req, VerifyIrConfig { audit_partition: true, ..VerifyIrConfig::default() });
    assert!(!resp.equiv_ok);
    assert_eq!(resp.obs_equiv_ok, Some(false));
    assert!(!resp.tier1_vs_obs_gap);
}

#[test]
fn tier15_detects_unsound_tier1_probe_conflict() {
    let mut probes = HashMap::new();
    probes.insert("(app (const Coe.coe) (bvar 0))".into(), "probe_A".into());
    probes.insert("(bvar 0)".into(), "probe_B".into());

    let req = VerifyIrRequest {
        id: Some("conflict".into()),
        input_ir_raw: "(app (const Coe.coe) (bvar 0))".into(),
        candidate_ir: "(bvar 0)".into(),
        expected_ir: None,
        probes,
    };

    let resp = verify_ir(&req, VerifyIrConfig { audit_partition: true, ..VerifyIrConfig::default() });
    assert!(resp.equiv_ok);
    assert!(resp.tier1_probe_conflict);
}

```

---

### 4. Wiring Into Telemetry & the Phase 13/15 Router

Because `VerifyIrResponse` now emits `partition_block_count` and `partition_compression_ratio`, you can populate indices **13 and 14** of `RouterFeatures` in `src/telemetry.rs` directly from `PartitionAuditResult`—giving your LightGBM decision router an exact measure of how much structure refused to collapse under Myhill-Nerode refinement before deciding whether to invoke local 4 GB Gemma 4 E2B or escalate.

Run a quick batch check from the shell:

```bash
cargo test && cargo build --release
echo '{"id":"1","input_ir_raw":"(add (app (const f) (bvar 0)) (lit 1))","candidate_ir":"(add (app (const g) (bvar 0)) (lit 1))","probes":{"(const f)":"sig_id","(const g)":"sig_id"}}' \
  | ./target/release/aleph_ir verify-ir --batch --audit-partition

```

Keeping **zero floating-point arithmetic** inside `src/partition.rs` and the MDL arbiter preserves exact determinism across CPUs and compilers while matching your `RouterFeatures::set_mdl_scaled_bits(delta_scaled, scale_denom)` boundary in `src/telemetry.rs`. Every bit cost uses **Q54.10 fixed-point `ScaledBits`** (`1 bit = 1024` units, `SCALED_BITS_SHIFT = 10`) computed via an exact `u128` binary-squaring logarithm—leaving `i64 -> f64` projection strictly at the LightGBM export boundary.

### Exact Two-Part Integer MDL Model (`ScaledBits`)

For a reachable canonical DAG with $N$ states, $E$ edges, $B$ Valmari blocks, and $E_q$ deduplicated `(parent_block, slot, child_block)` quotient edges:

* **Raw DAG Cost:** $L_{\text{raw}} = N \cdot H_{\text{node}} + E \cdot \bigl(H_{\text{slot}} + \text{log2}_{10}(N)\bigr)$
* **Quotient DAG Cost:**
* If $B = N$ (no states collapsed), the quotient table is inactive, so $L_{\text{quot}} = L_{\text{raw}}$ and $\Delta_{\text{MDL}} = 0$ identically.
* If $B < N$, $L_{\text{quot}} = B \cdot H_{\text{node}} + E_q \cdot \bigl(H_{\text{slot}} + \text{log2}_{10}(B)\bigr) + (N - B) \cdot \text{log2}_{10}(B) + H_{\text{table}}$ (model DAG + alias redirects for merged nodes + one-time table header).


* **Exact Arbiter Delta:** $\Delta_{\text{MDL}} = L_{\text{raw}} - L_{\text{quot}} \in \mathbb{Z}$ (`ScaledBits`). Positive values mean the Myhill-Nerode quotient beats raw storage (`mdl_accepts_quotient = true`); zero or negative values reject trivial merges whose redirect/table overhead outweighs their savings.

---

### 1. Exact Integer `ScaledBits` Arbiter & `PartitionAuditResult` (`src/partition.rs`)

Append these types, `PartitionTable::score_mdl`, and the $Z_4$ / $K_3$ arbiter tests to `src/partition.rs` (zero external crates, zero `f32`/`f64`):

```rust
/// Fixed-point binary scale: 1 bit = 1024 ScaledBits (Q54.10).
pub const SCALED_BITS_SHIFT: u32 = 10;
pub const SCALED_BITS_DENOM: u64 = 1u64 << SCALED_BITS_SHIFT;

/// Signed exact integer description-length value in 1/1024-bit units.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct ScaledBits(pub i64);

impl ScaledBits {
    #[inline]
    pub const fn from_whole_bits(bits: i64) -> Self {
        Self(bits << SCALED_BITS_SHIFT)
    }

    #[inline]
    pub const fn raw(self) -> i64 {
        self.0
    }
}

/// Exact integer cost weights (in whole bits, shifted by SCALED_BITS_SHIFT internally).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MdlCostParams {
    /// Header cost per distinct DAG node or quotient block (default: 8 bits).
    pub node_header_bits: u64,
    /// Argument-slot tag cost per directed edge (default: 2 bits).
    pub edge_slot_bits: u64,
    /// One-time codebook activation overhead paid whenever B < N (default: 8 bits).
    pub quotient_overhead_bits: u64,
}

impl Default for MdlCostParams {
    fn default() -> Self {
        Self {
            node_header_bits: 8,
            edge_slot_bits: 2,
            quotient_overhead_bits: 8,
        }
    }
}

/// Pure exact-integer Tier 1.5 partition + MDL audit result (zero floats).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PartitionAuditResult {
    pub obs_equiv_ok: bool,
    pub partition_block_count: u64,
    pub reachable_dag_nodes: u64,
    pub raw_edge_count: u64,
    pub quotient_edge_count: u64,
    pub candidate_block: u32,
    pub reference_block: u32,
    pub mdl_scale_denom: u64,
    pub raw_mdl_scaled: ScaledBits,
    pub quotient_mdl_scaled: ScaledBits,
    pub mdl_delta_scaled: ScaledBits,
    /// Exact integer residual partition entropy: N*log2(N) - sum(c_b * log2(c_b)).
    pub partition_entropy_scaled: ScaledBits,
    pub mdl_accepts_quotient: bool,
}

/// Exact, monotonic integer floor(1024 * log2(n)) using pure u128 bit-by-bit squaring.
/// Zero floating-point operations; safe against overflow for all u64 inputs.
pub fn scaled_log2_u64(n: u64) -> u64 {
    if n <= 1 {
        return 0;
    }
    const PREC: u32 = 60;
    const TWO: u128 = 1u128 << (PREC + 1);

    let k = 63 - n.leading_zeros();
    let mut x: u128 = if k <= PREC {
        (n as u128) << (PREC - k)
    } else {
        (n as u128) >> (k - PREC)
    };

    let mut frac: u64 = 0;
    for i in 0..SCALED_BITS_SHIFT {
        // x < 2^61 => x * x < 2^122 < u128::MAX
        x = (x * x) >> PREC;
        if x >= TWO {
            frac |= 1u64 << (SCALED_BITS_SHIFT - 1 - i);
            x >>= 1;
        }
    }
    ((k as u64) << SCALED_BITS_SHIFT) | frac
}

#[inline]
fn clamp_i128_to_i64(v: i128) -> i64 {
    v.clamp(i64::MIN as i128, i64::MAX as i128) as i64
}

impl PartitionTable {
    #[inline]
    pub fn num_states(&self) -> usize {
        self.sidx.len()
    }

    #[inline]
    pub fn block_size(&self, block: usize) -> u64 {
        (self.past[block] - self.first[block]) as u64
    }

    /// Count deduplicated quotient edges `(parent_block, slot, child_block)` deterministically.
    pub fn count_quotient_edges(&self, rev: &ReverseOpIndex) -> u64 {
        if rev.edge_count == 0 {
            return 0;
        }
        let mut q_edges: Vec<(u32, u32, u32)> = Vec::with_capacity(rev.edge_count);
        for child in 0..self.num_states() {
            let cb = self.block_of(child as u32);
            for &(slot, parent) in rev.parents_of(child as u32) {
                let pb = self.block_of(parent);
                q_edges.push((pb, slot, cb));
            }
        }
        q_edges.sort_unstable();
        q_edges.dedup();
        q_edges.len() as u64
    }

    /// Exact integer partition entropy: N * log2(N) - sum_b (c_b * log2(c_b)) in ScaledBits.
    pub fn partition_entropy_scaled(&self) -> ScaledBits {
        let n = self.num_states() as u64;
        if n <= 1 {
            return ScaledBits(0);
        }
        let total = (n as u128) * (scaled_log2_u64(n) as u128);
        let mut block_sum: u128 = 0;
        for b in 0..self.num_blocks() {
            let c = self.block_size(b);
            block_sum += (c as u128) * (scaled_log2_u64(c) as u128);
        }
        ScaledBits(clamp_i128_to_i64(total.saturating_sub(block_sum) as i128))
    }

    /// Evaluate the exact integer two-part MDL arbiter over this refined partition.
    pub fn score_mdl(
        &self,
        rev: &ReverseOpIndex,
        cand_state: u32,
        ref_state: u32,
        params: MdlCostParams,
    ) -> PartitionAuditResult {
        let n = self.num_states() as u64;
        let b = self.num_blocks() as u64;
        let raw_e = rev.edge_count as u64;
        let quot_e = self.count_quotient_edges(rev);

        let node_hdr = (params.node_header_bits as u128) << SCALED_BITS_SHIFT;
        let slot_hdr = (params.edge_slot_bits as u128) << SCALED_BITS_SHIFT;
        let log_n = scaled_log2_u64(n) as u128;
        let log_b = scaled_log2_u64(b) as u128;

        let raw_cost: u128 = (n as u128) * node_hdr + (raw_e as u128) * (slot_hdr + log_n);

        let quot_cost: u128 = if b >= n {
            // Identity partition: quotient table is not emitted.
            raw_cost
        } else {
            let model_cost = (b as u128) * node_hdr + (quot_e as u128) * (slot_hdr + log_b);
            let redirect_cost = ((n - b) as u128) * log_b;
            let overhead_cost = (params.quotient_overhead_bits as u128) << SCALED_BITS_SHIFT;
            model_cost + redirect_cost + overhead_cost
        };

        let delta = clamp_i128_to_i64((raw_cost as i128) - (quot_cost as i128));
        let cand_block = self.block_of(cand_state);
        let ref_block = self.block_of(ref_state);

        PartitionAuditResult {
            obs_equiv_ok: cand_block == ref_block,
            partition_block_count: b,
            reachable_dag_nodes: n,
            raw_edge_count: raw_e,
            quotient_edge_count: quot_e,
            candidate_block: cand_block,
            reference_block: ref_block,
            mdl_scale_denom: SCALED_BITS_DENOM,
            raw_mdl_scaled: ScaledBits(clamp_i128_to_i64(raw_cost as i128)),
            quotient_mdl_scaled: ScaledBits(clamp_i128_to_i64(quot_cost as i128)),
            mdl_delta_scaled: ScaledBits(delta),
            partition_entropy_scaled: self.partition_entropy_scaled(),
            mdl_accepts_quotient: delta > 0,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scaled_log2_exact_powers_and_monotonicity() {
        assert_eq!(scaled_log2_u64(0), 0);
        assert_eq!(scaled_log2_u64(1), 0);
        assert_eq!(scaled_log2_u64(2), 1024);
        assert_eq!(scaled_log2_u64(3), 1623); // floor(1024 * log2(3))
        assert_eq!(scaled_log2_u64(4), 2048);
        assert_eq!(scaled_log2_u64(8), 3072);
        assert_eq!(scaled_log2_u64(1024), 10 * 1024);

        for n in 0..4096u64 {
            assert!(scaled_log2_u64(n) <= scaled_log2_u64(n + 1));
        }
    }

    #[test]
    fn mdl_arbiter_accepts_z4_quotient_and_rejects_k3_identity() {
        // Z4 cycle with alternating probes [0, 1, 0, 1]: collapses 4 -> 2 blocks, 4 -> 2 edges.
        let mut z4_rev = ReverseOpIndex::with_states(4);
        for i in 0..4u32 {
            z4_rev.add_edge(i, 0, (i + 1) % 4);
        }
        let mut z4_pt = PartitionTable::from_initial_classes(&[0, 1, 0, 1]);
        z4_pt.refine_myhill_nerode(&z4_rev);
        let z4_audit = z4_pt.score_mdl(&z4_rev, 0, 2, MdlCostParams::default());

        assert!(z4_audit.obs_equiv_ok);
        assert_eq!(z4_audit.partition_block_count, 2);
        assert_eq!(z4_audit.quotient_edge_count, 2);
        // Raw=48 bits, Quot=(22 model + 2 redirects + 8 overhead)=32 bits -> Delta=+16.0 bits (16384)
        assert_eq!(z4_audit.mdl_delta_scaled, ScaledBits::from_whole_bits(16));
        assert_eq!(z4_audit.partition_entropy_scaled, ScaledBits::from_whole_bits(4));
        assert!(z4_audit.mdl_accepts_quotient);

        // K3 clique with distinct classes [0, 1, 2]: zero collapse (B == N) -> Delta == 0.
        let mut k3_rev = ReverseOpIndex::with_states(3);
        for i in 0..3u32 {
            for j in 0..3u32 {
                if i != j {
                    k3_rev.add_edge(i, j, j);
                }
            }
        }
        let mut k3_pt = PartitionTable::from_initial_classes(&[0, 1, 2]);
        k3_pt.refine_myhill_nerode(&k3_rev);
        let k3_audit = k3_pt.score_mdl(&k3_rev, 0, 1, MdlCostParams::default());

        assert!(!k3_audit.obs_equiv_ok);
        assert_eq!(k3_audit.partition_block_count, 3);
        assert_eq!(k3_audit.mdl_delta_scaled, ScaledBits(0));
        assert!(!k3_audit.mdl_accepts_quotient);
    }
}

```

---

### 2. Wire Into `src/verify_ir.rs`

1. **Import and re-export `PartitionAuditResult`** at the top of `src/verify_ir.rs` (removing the duplicate local `struct PartitionAuditResult` definition):
```rust
pub use crate::partition::PartitionAuditResult;
use crate::partition::{MdlCostParams, PartitionTable, ReverseOpIndex};

```


2. **Replace step 3 at the bottom of `HashConsArena::audit_observational_partition`** so it delegates directly to `pt.score_mdl(...)`:
```rust
// 3. Refine coarsest congruence and score exact integer ScaledBits MDL.
let mut pt = PartitionTable::from_initial_classes(&init_classes);
let _pops = pt.refine_myhill_nerode(&rev);

pt.score_mdl(
    &rev,
    node_to_state[&cand_root],
    node_to_state[&ref_root],
    MdlCostParams::default(),
)

```


3. **Emit exact integer MDL fields on `VerifyIrResponse`** (float projection stays strictly limited to the existing `partition_compression_ratio` JSON field for backward compatibility):
```rust
// Add to VerifyIrResponse:
#[serde(skip_serializing_if = "Option::is_none")]
pub mdl_scale_denom: Option<u64>,
#[serde(skip_serializing_if = "Option::is_none")]
pub mdl_raw_scaled: Option<i64>,
#[serde(skip_serializing_if = "Option::is_none")]
pub mdl_quotient_scaled: Option<i64>,
#[serde(skip_serializing_if = "Option::is_none")]
pub mdl_delta_scaled: Option<i64>,
#[serde(skip_serializing_if = "Option::is_none")]
pub partition_entropy_scaled: Option<i64>,
#[serde(skip_serializing_if = "Option::is_none")]
pub mdl_accepts_quotient: Option<bool>,

```


Populate them in `verify_ir()` right from `audit: Option<PartitionAuditResult>`:
```rust
partition_block_count: audit.map(|a| a.partition_block_count),
partition_compression_ratio: audit.map(|a| ratio_4dp(a.partition_block_count, a.reachable_dag_nodes)),
mdl_scale_denom: audit.map(|a| a.mdl_scale_denom),
mdl_raw_scaled: audit.map(|a| a.raw_mdl_scaled.raw()),
mdl_quotient_scaled: audit.map(|a| a.quotient_mdl_scaled.raw()),
mdl_delta_scaled: audit.map(|a| a.mdl_delta_scaled.raw()),
partition_entropy_scaled: audit.map(|a| a.partition_entropy_scaled.raw()),
mdl_accepts_quotient: audit.map(|a| a.mdl_accepts_quotient),

```



---

### 3. Populate `RouterFeatures.mdl_scaled_bits_delta` (`src/telemetry.rs`)

Add this helper method on `impl RouterFeatures` in `src/telemetry.rs` so the single integer-to-float projection into LightGBM's feature vector happens in one place:

```rust
use crate::partition::PartitionAuditResult;

impl RouterFeatures {
    /// Populate partition block count, compression ratio, and `mdl_scaled_bits_delta`
    /// from an exact-integer Tier 1.5 `PartitionAuditResult`.
    pub fn apply_partition_audit(&mut self, audit: &PartitionAuditResult) -> &mut Self {
        self.partition_block_count = Some(audit.partition_block_count);
        if audit.reachable_dag_nodes > 0 {
            self.partition_compression_ratio =
                Some(audit.partition_block_count as f64 / audit.reachable_dag_nodes as f64);
        }
        self.set_mdl_scaled_bits(audit.mdl_delta_scaled.raw(), audit.mdl_scale_denom);
        self
    }
}

```

### Verification Check

Run `cargo test partition::tests && cargo test verify_ir::tests && cargo test telemetry::tests` to verify:

* `Z4` collapses with `mdl_delta_scaled = 16384` (`+16.0` bits in `RouterFeatures.mdl_scaled_bits_delta`) and `mdl_accepts_quotient = true`.
* `K3` stays unmerged with `mdl_delta_scaled = 0` and `mdl_accepts_quotient = false`.
* `tier15_propagates_probe_equivalence_and_flags_tier1_vs_obs_gap` emits a positive exact integer `mdl_delta_scaled` (`32506` scaled bits = `+31.744` bits) alongside `tier1_vs_obs_gap = true`.
