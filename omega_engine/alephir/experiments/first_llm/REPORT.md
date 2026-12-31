# First local LLM factory: gate report

**FACTORY COMPLETE — LOCAL TRAINED MODEL OPERATIONAL.** The model is weak. Data level is
smoke, so the learning numbers support no claim. AuthorityEffect: None (Lean decides).

## Trained
- **F0:** 1,925,568 parameters, 170 s on 4 CPUs, best validation loss 2.647 (gen1).
- **F0 gen2:** 1,917,696 parameters, 161 training pairs revoked, retrained fresh, 2.714.
- **F1:** 11,828,736 parameters, 834 s, 2.692 (epoch 4, then overfits). Peak RAM 6.75 GB.
- **Data:** 3,377 pairs from Lean 4.35.0 Init and Std (train 2395, validation 461, test 308).
  Only 77 test targets can be checked in Lean.

## Results on 77 test targets (8 lemmas each)

| Condition | Proved | Recall@8 | Precision@8 |
|---|---|---|---|
| N, none | 5 | | |
| R8, random | 5 | 0.007 | 0.002 |
| P8, most popular | 6 | **0.267** | 0.145 |
| M8, BM25 | **18** | 0.143 | 0.062 |
| L0, untrained F0 | 5 | 0.001 | 0.005 |
| L, F0 gen1 | 6 | 0.178 | 0.109 |
| L, F0 gen2 | 6 | 0.207 | 0.130 |
| L, F1 | 6 | 0.214 | 0.186 |
| O, observed dependencies | 10 | 0.958 | 1.000 |

- **Learned:** names real lemmas (F0 95%, untrained 32%, F1 69%) and hits some true
  dependencies.
- **Failed:** proves one more target than no lemmas; loses to popularity on recall and to
  BM25 on proofs. Ten times the parameters did not help.
- O is not a ceiling: it is unranked and the probe's tactic script is small.
- Gen1 and gen2 differ by less than this sample can separate.

## Gates

| Gate | Status | Note |
|---|---|---|
| G01 preflight | PASS | |
| G02 AlephIR extraction reused | PASS | `aleph-export-ir`; 833 shards identical to the lemma-reuse export |
| G03 dataset reproducible | PASS | pairs, splits, vocabulary, F0 weights identical on rebuild; extraction not repeated |
| G04 provenance | PASS | hashes in every manifest |
| G05 eval split frozen | PASS | `eval_targets.json` sha256 `47ff18a5…` |
| G06 leak controls | PASS | 0 groups or statements across splits; meaning-level leakage not checked |
| G07 F0 trained | PASS | |
| G08 checkpoint saved | PASS | |
| G09 fresh-process reload | PASS | |
| G10 local inference | PASS | p50 20 ms (F0), 63 ms (F1); about 260 MB (F0), 340 MB (F1) |
| G11 offline inference | PASS | run in a network namespace with no network |
| G12 Lean harness | PARTIAL | `lean/LemmaProbe.lean`, built from the lemma-reuse appendix; not PR 1918's runner |
| G13 negative controls | PASS | `sorry` 5/5, own name 5/5, false statements 20/20 rejected |
| G14 matched-budget eval | PASS | table above |
| G15 second dataset | PASS | gen2 |
| G16 second checkpoint | PASS | gen2 |
| G17 resources recorded | PASS | inference RAM in the F0 manifests is overstated (parent's peak); fixed, values above are remeasured |
| G18 instructions reproduced | PARTIAL | run on Linux only; PowerShell and Windows paths not run |
| G19 Qwen3-0.6B LoRA | BLOCKED | no GPU here and no Kaggle or Colab access; notebook not run |
| G20 committed and pushed | PASS | branch `claude/project-thread-i4k51j`, PR 1912 |

## Artifacts
`first_llm/{gen1,gen2,gen1-f1}/` in the project files: models, vocabulary, Lean attempts,
`SHA256SUMS`. None are in git. Weights were trained on the cloud box, not the laptop.

## Reproduce and next generation
See [README.md](README.md). Configs: `gen1_smoke.json` (F0), `gen2.json` (revocation),
`gen1_f1.json` (F1).

## Next
The limit is data (2,395 training pairs; the preliminary level needs 5,000). Add modules
beyond Init and Std before any bigger model. The lemma-reuse test set is spent; do not
tune on it.
