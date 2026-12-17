COMMON RESEARCH PACKET

# ALEPH-IR-006 common research packet

AuthorityEffect: None. This packet is a research brief. It is not an authorization to change the architecture, to add a normal-form contract, or to launch a corpus run.

Pinned revision: `e4afcfd7cca6c6d459a4a60961d7b9e7e8027dfb` on `feat/aleph-ir-ball-production` (omega_codex). Parent of the production repair is `804d56c035de4c1c3e1dfc3f700e7ed5dacf9fde`. The repair commit changes `fm/aleph_ir/aleph_ir/production.py`, `fm/aleph_ir/aleph_ir/ball.py`, and `fm/aleph_ir/tests/test_production_defects.py`. Paths below were read at that revision. Line numbers are from that tree.

The directory name `normal_forms/` is not present at this revision. The catalogue that is present is `omega_engine_normal_forms/`. `src/aleph/ir/` at this revision contains a small Rust crate (`Cargo.toml`, `src`), not a second Python IR.

## What already exists

Aleph IR is a Python pipeline under `fm/aleph_ir/aleph_ir/` plus Lean sources under `fm/lean/Aleph/` and a Rust check crate at `code/rust/checks/normal_forms/`. The pipeline modules in this tree include `inventory.py`, `index.py`, `ir.py`, `detect.py`, `generalize.py` (anti-unification), `obstruction.py`, `lift_forget.py`, `refine.py`, `verify.py`, `compression.py`, `export_receipt.py`, `ball.py`, and `production.py`.

Module identity is structured. `canon_module` (`inventory.py`) displays components so that `A.«B.C»` and `A.B.C` stay distinct. `dependency_fingerprint` is `H(dep-fp/v1, source digest, sorted child fingerprints)`. It is an invalidation fingerprint. Completeness is `closure_status`, not a bit inside the digest.

`DeclRecord` (`ir.py`) stores module, name, kind, level parameters, type tree, body tree, binder lists, and dependency lists. Trees use de Bruijn variables, sorts, constants, application, lambda, pi, let, nat, string, and projection. Binder names are erased from the trees and kept in the binder lists.

`detect.py` groups declarations and emits candidate pairs. At line 631 a bucket walks `itertools.combinations` of the records in that bucket. `bucket_pairs` also takes `max_pairs_per_bucket`. The architectural review in `fm/aleph_ir/ALEPH_IR_004_ARCHITECTURAL_REVIEW.md` records that this cap bounds emission, not the combinations loop. That review is a document in the tree. It is not a new measurement made for this packet.

Ball normal form is the name `AlephIR.BallNormalForm` (`production.py`, `NORMAL_FORM`). `pack_records` builds a shared DAG, an optional string table, and a literal encoding, keeps the smallest encoding that unpacks to the same canonical records, and records raw bytes, packed bytes, and dictionary bytes. Unpack is `unpack_records`. A demo source path and the names `Aleph.left` / `Math.right` on the demo modules are refused.

The production repair at this revision, which tests call directly:

```python
def budget_exhausted(started_at, now, budget_s=None) -> bool:
    limit = DEFAULT_RUNTIME_BUDGET_S if budget_s is None else budget_s
    return float(now) >= float(started_at) + float(limit)
```

`DEFAULT_RUNTIME_BUDGET_S` is 6 hours from the start of the run. There is no calendar deadline in `production.py`.

```python
def resume_reuse_decision(stored, *, exporter_digest, dependency_digest,
                          environment_digest, artifact_digest) -> dict:
    # accept only when all four stored digests equal the current digests
```

```python
def verification_report(*, byte_integrity, record_reconstruction, kernel_replay,
                        mathematical_equivalence, independent_process,
                        independent_implementation) -> dict:
    # digest_only is byte integrity without the other three checks
    # full_verification requires all four checks
    # independent_process is not independent_implementation
```

`package_ownership` reads `lakefile.toml` or `lakefile.lean` and `lean-toolchain` from the source directory upward. An absent lakefile leaves the package empty. It does not write the name Aleph. `classify_shards` refuses a selected module whose JSONL is missing or whose bytes do not match `artifact_digest`. `_save_state` writes a temporary file and replaces `run_state.json`. A file that is not valid JSON, or that lacks `checkpoint: complete`, is not resumed.

These functions are engineering repairs. They are not theorems about mathematical compression.

## Six views, not six systems

The following names are research distinctions. They are not an authorized split of the software.

| View | What it would have to represent |
|---|---|
| Source IR | Lean source and which package owns the declaration |
| Kernel IR | Elaborated types, terms, and proofs |
| Structural IR | Shared expression structure after binder-name erasure |
| Equivalence IR | A relationship with a stated equivalence and a check |
| Generative IR | A generator, a typed substitution, and a residual |
| Obstruction IR | A distinction a protected question still needs |

Three different claims must stay apart:

1. `P_i = G[sigma_i]`: proof-term compression, if every `P_i` reconstructs.
2. `T_i = F[theta_i]`: many theorems are instances of one law. This is a different claim from (1).
3. `N(x) = N(y)` while `q(x) != q(y)`: `N` erases a distinction `q` still needs. That pair is an obstruction witness, not a successful compression.

## What was measured

These figures are the PR 1390 experimental baseline preserved by the assignment. This campaign did not re-run the estate and did not read the Math corpus.

| Measurement | Reported result |
|---|---:|
| Aleph modules classified | 939 |
| Successfully exported | 544 |
| Failed | 237 |
| Blocked | 158 |
| Extracted declarations | 45,527 |
| Extracted theorem bodies | 18,180 |
| Raw JSONL storage | about 1.48 GB |
| Shard digest mismatches | 0 |
| Verified mathematical equivalences in that run | 0 |
| Math Lean files awaiting | 190,773 |

Four-module Ball account reported with that baseline, also not re-run here:

| Measurement | Reported result |
|---|---:|
| Declarations | 172 |
| Raw bytes | 567,793 |
| Packed bytes | 284,716 |
| Storage reduction | 49.85% |
| Record reconstruction | reported exact |

A fresh check at this revision, on one synthetic declaration, not on those 172 declarations: `python ballc.py run` twice packed the same archive bytes, and `unpack` reproduced the input record. A missing input and a demo record exited 2. `verify --digest-only` exited 2 with `full_verification` false and with record reconstruction, kernel replay, and mathematical equivalence all false. That check does not confirm the 49.85% figure.

`search` in the production payload sets `verified_pairs` to 0. A packed archive can round-trip records and still have no mathematical equivalence.

## What has been proved, checked, or only conjectured

Proved, in the sense of a Lean declaration present at this revision, includes statements in files such as:

- `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean` (`Factors`, fiber and quotient constructions cited by `fm/aleph_ir/ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md`)
- `fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean` (`Descends`, `Adequate`, `quotientStep`, `adequate_iff_quotient`)
- `fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean` (the append obstruction and `no_partition_append_decoder`)
- `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean` (`SameProfile` by cross-multiplication, without division)
- `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean`

The compression-experiments note in the same directory says which of those declarations is a total decoder, which is a quotient endomorphism, and which is only fiber constancy. A generator that replaces `Descends` with `adequate_iff_quotient` is a different statement. This packet does not re-prove those Lean files.

Finitely checked, by executable tests or by the pilot note, and only for the fixture each test names:

- `tests/test_production_defects.py` at this revision: ten regressions for the production repairs.
- `tests/test_ball_production.py`: missing input, demo refusal, digest-only refusal, archive round-trip.
- Pilot note `fm/aleph_ir/pilot/Aleph_IR_NF.md`, as quoted by the architectural review: 12 definitional equalities recompiled, of which body matching misses 7. Those counts are the note's counts. They were not recomputed for this packet.

Conjectural, and not established by the measurements above:

- That the 45,527 declarations have a generating system `B = (G, Theta, C, R)` with `Decode(B, i)` equivalent to declaration `i` and with positive cost delta.
- That C0 subtree sharing is evidence for C4 (shared laws and normal forms).
- That a detected law pattern satisfies a normal-form contract.
- Any corpus-scale claim about the 190,773 Math files.

## Normal-form contracts

`omega_engine_normal_forms/index.yaml` begins `schema_version: smplx.nf.contract.index.v0` and lists active and draft contract ids. Three contracts the assignments may use, with the status fields copied from their YAML at this revision:

- Primitive Difference Normal Form, `nf.derivation.pdnf`: `theory_status: established`, `contract_status: draft`, `verification_status: executable`. The purpose line says it excludes an asserted difference that carries no witness or no consequence.
- Integer Ray Normal Form, `nf.derivation.irnf`: `theory_status: established`, `contract_status: draft`, `verification_status: absent`. The header comment says no bound local contract evaluator is supplied. The protected skeleton lists carrier, primitive weights, total mass, and gcd factor. Erased structure lists arbitrary positive scalar multiples and floating-point approximations.
- Boundary-Quotient Normal Form, `nf.change.bqnf`: `theory_status: proposed`, `contract_status: draft`, `verification_status: absent`. The non-claims say it does not authorize policy use, does not prove transport of compiled shapes, and does not guarantee multi-master consistency. MIN and MAX are not given the additive repair licence stated for SUM, COUNT, and AVG.

`WeightProfile.lean` states `SameProfile` by cross-multiplication. The compression note says that file does not state a gcd-1 primitive representative and is not an IRNF instance. A name match is not contract satisfaction.

Rust checkers live under `code/rust/checks/normal_forms/`. The architectural review records that `BqnfValidator::evaluate` returns `Unsupported` for MAX and MIN aggregates. That sentence is the review's reading. This packet does not re-execute the Rust crate.

## Known counterexamples already written down

From `ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md` at this revision, which should be treated as a note, not as a new proof:

- A total decoder is not a quotient decoder. `Descends` is `Factors` of `p` and `p ∘ t`. `quotientStep` is an endomorphism of `Image p`.
- `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`. It does not mention `FiniteCochain`. Identifying those carriers is refused by the note.
- The append obstruction `no_partition_append_decoder` is not a reason to delete `combine_normalizeColumn`, and the converse is also refused.
- Empty source versus a total decoder is a separate witness from `empty_source_no_factors`.

## Current limits

- Estate extraction and Math ingestion are out of scope for this campaign.
- Stages S0–S4 in `ALEPH_IR_004_IMPLEMENTATION_ROADMAP.md` are proposed gates. They have not been launched here.
- Digest agreement is not reconstruction, kernel replay, or mathematical equivalence.
- An independent operating-system process running the same verifier is not an independently implemented verifier.
- Candidate generation can still enumerate pairs inside a bucket. The emission cap is not a proof that the enumeration stopped.
- Package identity is whatever the lakefile says. Much of `fm/lean/Aleph` may have no lakefile beside the file. Empty package is an honest absence.

## External starting points, not commitments

Equality saturation and e-graphs, typed anti-unification, proof compression, library learning, dependent-type intermediate languages, proof-producing rewriting, minimum description length, partition refinement, behavioral equivalence, abstract interpretation, counterexample-guided abstraction refinement, algebraic specifications, grammar compression, and categorical presentations are starting points. LeanDojo and `egg` are names to investigate. None of them is adopted by this packet. A reference a model remembers but did not open must be marked unverified.

## Interfaces an external reader can cite

- `canon_module`, `module_components`, `dependency_fingerprint` in `fm/aleph_ir/aleph_ir/inventory.py`
- `DeclRecord`, `exact_key`, `type_key` in `fm/aleph_ir/aleph_ir/ir.py`
- `bucket_pairs` in `fm/aleph_ir/aleph_ir/detect.py`
- `anti_unify` in `fm/aleph_ir/aleph_ir/generalize.py`
- `pack_records`, `unpack_records`, `verify_archive`, `budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards` in `fm/aleph_ir/aleph_ir/production.py`
- Entry: `fm/aleph_ir/ballc.py` calls `aleph_ir.ball.main`

Do not invent a second copy of these. A proposal should say which function it would call, and which obligation that function does not discharge.


ASSIGNMENT

Disagreement target: R3 equivalence locus.

Recorded responses, unedited, already stored:

- `responses/R3/nvidia_nemotron-3-ultra-550b-a55b_free.md` says the equivalence relation must be an explicit field on `DeclRecord` and in the Ball archive, and classifies that recommendation as SUPPORTED.
- `responses/R3/meta_muse-ember-1.1_free.md` says equivalence must be a separate Equivalence IR object carrying the relation, a proof-producing checker, the protected skeleton, the erased structure, and the obstruction class, and says not to adopt equality saturation as a merging engine.
- `responses/R3/nvidia_nemotron-3.5-super-vl_free.md` says `detect.py` / `bucket_pairs` and `generalize.py` must carry a contract id from `omega_engine_normal_forms/index.yaml` and refuse a pair whose `DeclRecord` cannot present that contract's protected skeleton. It does not require a new field on every `DeclRecord`.

These three placements are not the same commitment. A field on every exported record, a separate equivalence object, and a contract-id gate on candidate generation can each be added or refused independently.

Hold or revise one placement. Say which recorded claim you reject and which distinction would be erased by adopting only one of them. Use the packet's counterexamples (`finSum_eq_period` versus `FiniteCochain`, total decoder versus quotient decoder, `no_partition_append_decoder`). Do not propose a new catalogue and do not treat a vote among these three responses as authorization.


# Required response format

Return these sections in order. Use the headings below verbatim.

## D.1 Executive conclusion

State the central conclusion. Say whether the existing Aleph approach should be continued, modified, experimentally challenged, or abandoned in one particular respect.

## D.2 Established research

Give relevant mathematics or systems. For each item give a title, authors, year, and a DOI or arXiv id when you can. Mark every reference you did not open as unverified. Say why the result matters here. Do not write a survey.

## D.3 Comparison against Aleph

Use the file and function names in the common packet. Say what should be kept, what is missing, and what would duplicate an existing function.

## D.4 Mathematics

Give definitions, a theorem statement, or a counterexample. Separate a formula you have not executed from one you have. Do not emit a large Lean development.

## D.5 Positive example

One concrete example, using the Aleph declarations named in the packet when they fit.

## D.6 Negative example

One counterexample or obstruction. Name the assumption that fails.

## D.7 Bounded experiment

One experiment that could be run later. Give inputs, the algorithm, expected outputs, how to check it, success, failure, and a resource bound. Do not claim you ran it unless you show the execution.

## D.8 Recommendations

Label each recommendation as one of: continue existing implementation, repair existing implementation, prototype an alternative, investigate a mathematical obstruction, defer pending evidence, reject.

## D.9 Claim classification

Classify each substantive conclusion as PROVED, CHECKED, MEASURED, SUPPORTED, CONJECTURED, REFUTED, or UNRESOLVED. A label PROVED needs a proof you actually give. CHECKED needs an execution you actually performed. MEASURED needs a measurement you actually made. Otherwise use CONJECTURED or UNRESOLVED. State non-claims.

Agreement with this prompt is not evidence. You have no repository access beyond the excerpts in the packet. You have no tool use in this call.


Repository revision of the packet: e4afcfd7cca6c6d459a4a60961d7b9e7e8027dfb
