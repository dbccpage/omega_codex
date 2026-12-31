# First local LLM factory in 24 hours

AuthorityEffect: None. A model built here has no mathematical authority; Lean decides.

Revision 2, 2026-12-31, after Jeremy's review of PR #1912 (verdict: approve the
direction, revise the execution). Written against `dbccpage/omega_codex` main
`c182df99ec`, Lean 4.35.0.

Sources: `alephir_planning_phases_11_15.md`, `the_delusion.md`,
`the_delusion_review_000.md`, the lemma-reuse experiment plan, and Jeremy's review.

## 0. What changed in revision 2

| Review finding | Change |
|---|---|
| The model was the deliverable | **The factory is the deliverable.** The first model only proves it works |
| No local deployment milestone | A trained model must run in a fresh local process, offline (G09-G11) |
| Free GPU is a single point of failure | F0, a 1-5M parameter model trained on CPU, must finish whatever happens to F2 |
| No repeatable interface | Stages with versioned inputs, outputs and manifests, and a stage cache (section 3) |
| No resource envelope | Preflight stage measures RAM, disk, CPU, GPU; stages run one at a time |
| 5,000 pairs blocked everything | Three data thresholds: smoke, preliminary, meaningful (section 4) |
| Model gets 8 lemmas, BM25 got 100 | Matched budgets: R8, M8, L0, L all give 8 lemmas |
| Proof dependencies as labels | They are observed, not minimal or complete. `O` is an oracle baseline, **not** an upper bound |
| Family = first three name parts is weak | Also exclude by statement address, L2a key and verified AlephIR relationships |
| Deployment formats unclear | F0: own checkpoint + local runner. F2: adapter + base revision, merged and quantized where it works |
| Prefix serialization may be long | Measure lengths; exclude over-length targets with a reason, never truncate silently |
| No retraining cycle | A second dataset generation and checkpoint is required (G15, G16) |

## 1. Verdict on the sources (unchanged)

The phases 11-15 notes are a tool survey plus generated code that would accept false
results (a second verifier beside Lean, self-declared `kernel_verified: true`, a router
trained on censored labels, Gemma 4 E2B on a 4 GB GPU). `the_delusion_review_000.md`
never saw the repository (its own access table says BLOCKED). The lemma-reuse plan is
the checked one and supplies the harness, gates and leak rules. Keep from the notes:
small open model, LoRA on a free T4, model output untrusted until Lean checks it, group
splits.

## 2. The first task: lemma suggestion

Input: a theorem statement, serialized from the AlephIR `type_tree` (prefix tokens:
node tags, constant names, binder kinds, de Bruijn indices). Never the target's name,
proof, docs, `deps_value` or `deps_direct`.

Output: up to 8 lemma names.

Supervision: `deps_value` names that are non-internal theorems from another module of
the corpus. These are the lemmas the stored proof happens to use. They are not minimal,
unique or complete. An unlisted lemma is not a negative example, and a failed tactic
attempt does not show a lemma is irrelevant.

Later tasks (verified equivalence, proof reuse, specialization, counterexamples,
obstructions) plug into the same builder as new record kinds once AlephIR emits
verified evidence for them. None are fabricated now.

## 3. The factory

One Python package, `omega_engine/alephir/experiments/first_llm/` (Python is allowed
under `omega_engine/alephir`), run from a terminal:

```
python -m experiments.first_llm run --config CONFIG.json --work WORK_DIR [--until STAGE]
```

| Stage | Reads | Writes |
|---|---|---|
| `preflight` | the machine | `preflight.json`: OS, RAM, CPU, GPU, disk, Python, Rust, Lean, torch |
| `extract` | Lean `.olean` files, or an existing export directory | export-ir-v2 shards + receipts (reuses `aleph-export-ir`; unchanged modules are not re-exported) |
| `build` | shards, receipts, module imports, optional AlephIR relationships | `pairs.jsonl.gz`, `exclusions.jsonl` |
| `validate` | pairs | split assignment, leak checks, frozen eval list, length report |
| `tokenize` | pairs, splits | vocabulary, token id files |
| `train` | tokens, model profile | checkpoint (resumable), loss log |
| `export` | checkpoint | self-contained model file + hashes |
| `infer` | exported model, statements | `suggestions.jsonl` |
| `eval-retrieval` | suggestions, baselines | recall@8, precision@8, valid-name rate |
| `eval-lean` | suggestions per condition | Lean outcomes per attempt |

Every stage writes `WORK/cache/<stage>/<key>/manifest.json`: config, input and output
hashes, wall and CPU seconds, peak RSS, status. The key covers config, input hashes and
the stage's own code, so a changed input or changed code reruns that stage. That is how a
second generation reuses unchanged work. The gate report is written by hand in
`experiments/first_llm/REPORT.md`.

No database, registry service, web app or orchestration framework. The AlephIR schema-5
database and `aleph-ir acquire` relationships are read when present; nothing new is
stored there.

## 4. Data thresholds

| Level | Training pairs | Eval targets | Use |
|---|---|---|---|
| Smoke | at least 200 | at least 50 | Proves the factory runs. No claim about learning |
| Preliminary | at least 5,000 | at least 300 | First learning numbers, reported with intervals |
| Meaningful | 500 test targets from families not used before | 500 | Comparable to the lemma-reuse verdict (its own 500 are spent) |

**Splits.** Group = union-find over module family (first three name parts), statement
content address, L2a normal-form key where available, and verified AlephIR relationships.
Split by salted SHA-256 of the group: 80 train, 10 validation, 10 test. The eval list is
frozen and hashed before training. Lemma-reuse dev and test families are never trained on
once that thread publishes them. Semantic non-leakage is not established.

## 5. Model profiles

| Profile | Model | Compute | Required |
|---|---|---|---|
| **F0** | Decoder-only transformer, 1-5M parameters, own word-level tokenizer (one token per AlephIR node tag or constant) | CPU | **Yes** |
| F1 | Same code, 10-20M parameters | CPU or GPU | If preflight allows |
| F2 | Qwen3-0.6B + LoRA (r 16, alpha 32, lr 1e-4 as a start) | Free Kaggle or Colab T4 | If a GPU is available |

F0 records parameter count, seed, tokens seen, loss curve, validation loss, peak memory,
checkpoint size, and proves the trained weights differ from the initial ones and reload in
a fresh process. F0 is not expected to beat BM25.

F2 deliverables: the LoRA adapter, the exact base revision, and a merged checkpoint and
a quantized file only where a local runtime loads them in a test. Not claimed otherwise.

## 6. Evaluation (matched budgets)

| Condition | Lemmas given |
|---|---|
| N | none |
| R8 | 8 random eligible lemmas, same statement-size quarter |
| P8 | the 8 most frequent training labels that are eligible (popularity control) |
| M8 | 8 by BM25 over statement constants (reusing `retrieval_eval.py` helpers) |
| L0 | untrained model of the same profile, up to 8 |
| L | trained model, up to 8 |
| O | the observed dependencies, up to 8 (oracle baseline, not an upper bound) |

M100 and R100 stay in the lemma-reuse experiment. Lean scoring uses the lemma-reuse
runner when it is shared; until then a probe built from its Appendix A with lemma lists
(steps 4-6). Negative controls: `sorry` never counts, false statements never prove,
the target's own name is unknown. Record valid-name rate, recall@8, precision@8 against
observed dependencies, proved rate, CPU and wall time, inference time, memory, invalid
outputs, timeouts, refusals. Report losses as well as wins.

## 7. Second generation

Change the admitted evidence in a small, controlled way (for example add a module family,
or revoke a set of pairs), build generation 2 with a new manifest, show which stages were
skipped and which reran, and train checkpoint 2. Say whether it was trained fresh or
continued. Continued training does not remove the influence of revoked pairs; only
retraining does.

## 8. Resources

Sequential stages, streaming readers, bounded memory, resumable checkpoints, files
between stages. AlephIR keeps its 2 GB per-process cap. Training, large Lean batches and
AlephIR ingests never run at the same time unless preflight shows room. A stage over its
budget stops with `refused:resource` instead of taking the machine down.

## 9. Schedule

| Hours | Work |
|---|---|
| 0-2 | Revise this plan; preflight; build AlephIR tools; smoke export |
| 2-5 | Factory stages; smoke dataset; first F0 checkpoint |
| 5-7 | Reload, offline inference, Lean check of suggestions; first factory report |
| 7-10 | Second generation and checkpoint; fix reproducibility; freeze F0 |
| 10-17 | F2 on a free T4 if available, else F1 locally |
| 17-21 | Export and local deployment of the best model; matched-budget evaluation |
| 21-24 | Fixes, instructions, commit and push, final report |

If an experiment threatens the F0 path, stop it.

## 10. Acceptance gates

G01 preflight · G02 AlephIR extraction reused · G03 dataset reproducible ·
G04 provenance recorded · G05 eval split frozen · G06 leak controls run ·
G07 F0 trained · G08 checkpoint saved · G09 reloaded in a fresh process ·
G10 local inference · G11 offline inference · G12 Lean harness connected ·
G13 negative controls pass · G14 matched-budget evaluation · G15 second dataset
generation · G16 second checkpoint · G17 resources recorded · G18 instructions
reproduced · G19 F2 trained and deployed (conditional) · G20 committed and pushed.

Each is reported PASS, PARTIAL, FAIL or BLOCKED. The factory is not complete unless a
trained model runs locally. G19 never blocks F0.

Final verdict is one of: FACTORY COMPLETE — LOCAL TRAINED MODEL OPERATIONAL;
FACTORY COMPLETE — PRETRAINED MODEL ADAPTATION ALSO OPERATIONAL; FACTORY PARTIAL —
<obstruction>; FACTORY BLOCKED — <obstruction>.

## 11. Artifacts

Code, configs, manifests, tests and `REPORT.md` go in git. Weights, datasets and token
files do not: they go to `/mnt/project-files/first_llm/<generation>/` with their hashes,
and the report says how to fetch them. PowerShell examples are in the package README.

## 12. What was checked for this plan, and what was not

Checked: `deps_value` and `deps_value_status` in `export-ir-v2`; `_const_names`,
`_build_idf`, `_bm25_score` in `retrieval_eval.py`; `aleph-ir acquire` and
`aleph-ir dataset` documented on the phase 10.1 branch (PR #1901, A = 57 and G = 50
from that thread's notes, not rerun); repository public; Qwen3-0.6B under Apache 2.0;
Kaggle documents a 30-hour-or-more weekly GPU quota; `aleph-export-ir` builds and exports
`Init.Data.List.Perm` here in 0.4 s (101 records, 98 theorems, all `deps_value` complete).

Not checked: any code in the phases 11-15 notes; their vendor facts; training time and
memory for any profile; how many Init/Std theorems yield a usable pair (the `validate`
stage measures it); the lemma-reuse plan's own probe numbers.

## 13. Where phases 11-15 go

| Old phase | Now |
|---|---|
| 11 Dataset | Factory `build` and `validate`; Task A and G join when there are enough |
| 12 Verifier | Lemma-reuse runner, `aleph-blind-replay`, `lake comparator`. No new verifier |
| 13 Baselines | N, R8, P8, M8, L0, O here; M100, R100 in lemma-reuse |
| 14 Training | F0, F1, F2 here |
| 15 Closed loop | Hold. No router. Failed attempts are kept as evidence for the next generation |
