# First small LLM in 24 hours: a lemma suggester trained on AlephIR exports

AuthorityEffect: None. This is a plan. Nothing in it has been built or run.

Written 2026-12-31 against `dbccpage/omega_codex` main `c182df99ec`, Lean 4.35.0.
Sources combined: `alephir_planning_phases_11_15.md` (the phases 11-15 notes),
`the_delusion.md`, `the_delusion_review_000.md`, and the lemma-reuse experiment plan
("does learned mathematics make new mathematics cheaper?", the thread
"Test whether stored lemmas make proofs cheaper").

## 0. Short answer: good idea or hallucination?

The goal (build one small model end to end, learn the whole process, collect AlephIR
data) is sound and fits in 24 hours **if the model's job is kept tiny and its output is
judged by Lean, not by the model**. The phases 11-15 notes are not a plan to run as
written. They are a tooling survey plus generated code, and the code would accept
false results. The lemma-reuse plan is the best-checked of the documents.
This plan keeps its harness and gates and adds one trained model as one more condition.

| Source | What to keep | What to drop |
|---|---|---|
| Phases 11-15 notes | Small open model, LoRA on a free T4, constrained output, model output is untrusted until checked, split by group never by line | The 24-feature LightGBM router, `verify_ir.rs` and the Python verifier (a second verifier beside Lean), `kernel_verified: true` as a self-declared field, `record_id = sha256(module+decl+ir_version)`, Gemma 4 E2B on a 4 GB GPU, free cloud API "teacher traces", Modal "free hosting", miniF2F as evidence |
| `the_delusion.md` | The conjecture in section 11 (more verified mathematics lowers the cost of unseen problems) and the eight-step cycle in section 12 | The product and council vision for now |
| `the_delusion_review_000.md` | Its refutations (router labels are censored; E2B needs CPU offload for 4 GB; Modal is not free; use `lake comparator`, not a new verifier) and its baseline ladder B0 to B7 | Its roadmap R0 to R6 as a schedule. It was written without repository access (its own table says BLOCKED) and much of R1 already landed in phases 01-10.1 |
| Lemma-reuse plan | Everything: targets, memory, leak rules, tactic steps, gates G1-G5, bootstrap by module | Nothing. This plan does not run its test set before that thread does |

## 1. What we build

A **lemma suggester**. Input: a theorem statement. Output: up to 8 names of earlier
lemmas. That is all the model does.

Why this task:

- **Labels are free and already in AlephIR.** Every `export-ir-v2` theorem record has
  `deps_value`, the constants its real proof uses, even when the body is omitted
  (`docs/EXPORT_IR_V2.md`). No model or person writes labels.
- **Output is tiny and checkable.** A list of names. A wrong name is filtered out by a
  lookup; a wrong lemma just fails in Lean. The model can never make a false theorem count.
- **It plugs straight into the lemma-reuse harness** as one more condition, `L`, beside
  `N`, `M100` (BM25), `R100` (random) and `O` (the real proof's lemmas, a ceiling).
  That gives a direct answer: does a trained model beat counting shared constants?
- **No LLM API at all.** The only model is the one we train. Zero paid calls.

Floats appear only inside training and sampling. They never decide truth: the Lean
kernel does.

### Two tracks

| Track | Model | Why |
|---|---|---|
| **A (main)** | LoRA fine-tune of `Qwen/Qwen3-0.6B` (Apache 2.0) on a free Kaggle or Colab T4 | Small enough for a free T4 in a few hours; already reads code-like text; teaches the full pipeline (data, tokenizer, training, export, inference, evaluation) |
| B (stretch, only if A finishes by hour 16) | A from-scratch transformer of about 10-20M parameters on the same data, same T4 | "Build an LLM" literally: own tokenizer, own training loop. Expect it to lose to BM25; the point is the process and a second number |

## 2. Data: what AlephIR must produce

**Corpus.** The same one the lemma-reuse thread uses: `Init.Data.*` and `Std.Data.*` from
Lean 4.35.0, plus their import closure. Reuse that thread's export and database if it
passes its section 4 checks. Do not export twice. If it is not ready, export with its
section 4 commands. Keep the Aleph tree out of this first run; it is the next run
(Jeremy's direction: perfect AlephIR on our own corpus in batches of 100 modules).

**One training pair per theorem** (`aleph_ir.premise-pair/v1`):

| field | source |
|---|---|
| `target` | module, name, statement content address (`expr-merkle/v1`) |
| `family` | first three name parts, as in the lemma-reuse plan |
| `input` | the statement serialized from `type_tree` in prefix form: constant names, binder kinds, de Bruijn indices. **Never** the target's name, proof, docs, `deps_value` or `deps_direct` |
| `label` | `deps_value` names that are non-internal theorems in the target's import closure (the same set as condition `O`), sorted |
| `label_dropped` | how many `deps_value` names were dropped and why (definition, instance, internal, same module) |

Drop targets with an empty label and count them. Drop targets whose
`deps_value_status` is not `complete` and count them.

**Splits.** Families are assigned by hash, as in the lemma-reuse plan.

- If that thread has committed `frozen.json`: train only on families it lists in
  neither development nor test. Our validation set comes from those leftover families.
  Our model sees its test targets only after its test run is finished.
- If it has not frozen yet: use the same hashing rule with our own salt, train on
  80% of families, validate on 10%, test on 10%. Report that the result is not
  comparable to theirs.

Either way: no family in two splits, and also apply its leak rules (same L2a key,
closes by `exact`, generated names) across splits. Report every count.

**AlephIR phase 10.1 Task A and G records** (PR #1901: A = 57, G = 50 on T100) are too few
to train on. Use them only as a side check after training: give the model one member of
a verified family and see whether it names another member. Report the count, whatever it is.

**Builder.** One script, `omega_engine/alephir/experiments/first_llm/build_pairs.py`
(Python is allowed under `omega_engine/alephir`). It reads the schema-5 database and the
export shards, writes `pairs.jsonl.gz`, `splits.json`, and `manifest.json`
(input hashes, counts, drops, seed). Running it twice must give the same bytes.
Reuse `_const_names` from `aleph_ir/infrastructure/retrieval_eval.py` for constants.

## 3. The 24 hours

Times are targets, not measurements. Hours 0-4 run on the cloud box or laptop CPU;
hours 4-10 on a free GPU notebook; Lean checks on CPU.

| Hours | Step | Done when |
|---|---|---|
| 0-1 | Ask the lemma-reuse thread for its database path, `frozen.json` state and family rule. Check inputs (Lean 4.35.0, schema 5, F11b query returns no rows) | Inputs named in `manifest.json` |
| 1-3 | Write and test `build_pairs.py`; unit tests for: name never in `input`, no family in two splits, labels only from import closure, byte-identical rerun | Tests pass; counts printed |
| 3-4 | **Gate D (data):** at least 5,000 training pairs and 300 test targets, under 5% dropped as incomplete. Below 2,000 training pairs: stop Track A, report, and go to section 6 | Gate D result written |
| 4-5 | Upload `pairs.jsonl.gz` as a private Kaggle dataset (Init and Std are Apache 2.0; still private by default). Notebook: install `transformers`, `peft`, `trl`; load Qwen3-0.6B in fp16 | Notebook runs one forward pass |
| 5-6 | **Untrained baseline** `L0`: prompt the untuned model on 200 validation targets, greedy, parse names | Valid-name rate and recall@8 of `L0` recorded |
| 6-7 | **Smoke run:** 500 pairs, 1 epoch. Loss must fall; outputs must be name lists | Gate S passed |
| 7-10 | **Full run:** LoRA r=16, alpha 32, lr 1e-4, max length 1024, 1-2 epochs, pick the checkpoint by validation recall@8. Log time, GPU memory, tokens/s | Adapter saved and downloaded |
| 10-11 | **Suggest:** for every test target, sample 8 candidates, keep names that exist in the target's import closure (a lookup, not a model), dedupe, pad nothing | `suggestions.jsonl` with invalid-name counts |
| 11-12 | Cheap score with no Lean: recall@8 against `label` for `L0`, `L`, BM25, random | Table in `RESULTS.md` |
| 12-17 | **Lean score:** run the lemma-reuse runner on the same test targets with conditions `N`, `M100`, `R100`, `L`, `O`. Same steps, same 10 CPU-second limit, same kernel and axiom check, every success rechecked in a fresh process | `attempts.jsonl.gz` |
| 17-19 | Analysis: proved rate and mean cost per condition, paired by target, 95% intervals from 10,000 bootstrap samples over modules. List every target `L` lost that `M100` proved | `RESULTS.md` verdict first |
| 19-24 | Buffer. Track B if time allows. Fill the AlephIR data log (section 5). Open the PR | PR open, not merged |

If Kaggle's quota or session ends, Colab's free T4 runs the same notebook. If neither
gives a GPU, Track A stops at `L0` and the plan still delivers the data, the baselines and
the process log.

## 4. Gates and how to read the result

| Gate | Pass | If it fails |
|---|---|---|
| D Data | Section 3, hours 3-4 | Stop Track A; report counts |
| H Harness | The lemma-reuse G1 controls pass in our copy: `sorry` never counts, 20 false statements never proved, the target's own name is unknown | Stop; fix the harness |
| S Smoke | Loss falls over 500 pairs; at least half the outputs parse as name lists | Fix prompt format before the full run |
| V Validity | After training, at least 50% of suggested names exist in the import closure | Report it; still run Lean on what remains |

| Result | Requirement |
|---|---|
| Model adds something | `L` proves more than `M100`, interval above zero, and costs no more |
| Model matches BM25 | Intervals overlap zero. Expected for a first 0.6B run on a few thousand pairs |
| Model is worse | `L` below `M100`. Still a result: the deterministic method wins at this size |

Whatever happens, the first run counts as finished when every stage ran and left its
files. The scientific claim covers these libraries, this model, these tactics and limits only.

## 5. AlephIR data to collect on the way

The second goal is more data from the AlephIR phases. Record, per module, in
`first_llm/alephir_log.jsonl`:

- export, ingest and normal-forms wall time and peak RSS (`--max-memory` setting used);
- records, theorems, `deps_value_status` counts, public-stub records;
- pairs made, pairs dropped by reason, label length distribution;
- families and split counts; leak-rule removals by rule;
- builder wall time and output bytes.

This shows where Rust or Python is slow (Lean compile time is fixed) and what share of
the corpus becomes usable training data. The same log format then carries over to the
Aleph tree batches of 100 modules.

## 6. Cost, machines and limits

- **Money:** $0. No API calls, no paid GPU.
- **GPU:** Kaggle free notebooks (quota about 30 GPU-hours a week, per Kaggle's own
  docs; the exact amount floats and the hardware offered has changed this year) or
  Colab free T4. One full run should use well under 10 hours. Not measured yet.
- **CPU for Lean:** the laptop at 2 workers with `LEAN_NUM_THREADS=1`, or the cloud box.
  Do not run it alongside a 4 GB AlephIR ingest on the same machine (that killed the
  cloud worker twice). Free GitHub Actions runners on this public repository are an
  option, but the standing rule is laptop-only CI, so that needs Jeremy's yes first.
- **Laptop:** never trains. It only runs Lean checks and, optionally, the downloaded
  adapter for a few test prompts on CPU.

## 7. What was checked and what was not

Checked for this plan:

- `deps_value` and `deps_value_status` exist in `export-ir-v2` (`docs/EXPORT_IR_V2.md`).
- `_const_names`, `_build_idf`, `_bm25_score` exist in
  `aleph_ir/infrastructure/retrieval_eval.py`.
- `aleph-ir acquire` and `aleph-ir dataset` (Task A and G, group splits, admission
  states) are documented on the phase 10.1 branch (PR #1901, open, not merged). The
  counts A = 57 and G = 50 come from that thread's notes; I did not rerun them.
- The repository is public (GitHub API), so standard Actions runners are free for it.
- Qwen3-0.6B exists on Hugging Face under Apache 2.0.
- Kaggle's documentation says the weekly GPU quota is 30 hours or more.
- The review's own access table says it never saw this repository or the phases 11-15
  candidate file, so its statements about our code are unverified by its authors.

Not checked:

- Any code in the phases 11-15 notes (not run). The lemma-reuse plan reports that its
  Rust and Lean checkers accept false results; I did not reproduce that.
- The vendor facts in the notes and the review (Gemma 4 sizes, free API tiers, Modal
  pricing, `lake comparator` issue numbers, GigaLean counts).
- How many theorems in `Init.Data.*` and `Std.Data.*` give a non-empty label. Gate D
  measures it.
- Training time, GPU memory and recall for Qwen3-0.6B on this data.
- Anything in the lemma-reuse plan beyond reading it; its table of probe results is its
  own claim.

## 8. Where phases 11-15 go after this

| Old phase | Now |
|---|---|
| 11 Dataset | `build_pairs.py` here; Task A and G from `aleph-ir dataset` join when there are enough of them. F11b and F15 must be fixed before any Aleph-tree training data |
| 12 Verifier | The lemma-reuse runner plus `aleph-blind-replay` and `lake comparator`. No new verifier |
| 13 Baselines | `N`, `M100`, `R100`, `O`, `L0` here |
| 14 Training | This plan's Track A, once. A larger run waits for the lemma-reuse verdict and the Aleph-tree data |
| 15 Closed loop | Hold. No router. If `L` ever beats `M100`, the next step is suggestions feeding the same tactic cascade, with failures logged as new data |

Deliverables of the 24-hour run go in `omega_engine/alephir/experiments/first_llm/`:
`build_pairs.py` and its tests, `manifest.json`, the notebook, `suggestions.jsonl`,
`results/attempts.jsonl.gz`, `alephir_log.jsonl`, and `RESULTS.md` (verdict first,
then the tables, failures, limits and exact commands). Model weights stay out of git.
