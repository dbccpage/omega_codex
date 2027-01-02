# Omega Engine v0

Package `_v0` in `src/omega_engine_v0`. The white barn is `src/white_barn`. The compressed UROS tower index is `src/uros_tower`. They are one crate. AuthorityEffect is None.

The signed-graph section below is the 2×2 repair fixture. It is not the tower, and it is not a 420-slot lambda table. The YAML files do not replace `_ow/uros_ascent_tower/ascent_tower/registry.md` or `registry.json`.

`src/finite.rs` is the finite-category law check borrowed from the historical catkit copies. `src/kan.rs` is the finite left and right Kan size calculation from those copies. A missing tuple index is a refusal. The calculation is not a universal-property certificate. The historical Burnside estimate was not borrowed. Files that needed Python bindings or serde, the float Fock magnitudes, and the magic-state step that deletes a node were not borrowed.

## Three quantities

These stay different types.

- Phi is the declared obstruction magnitude. `floor` is the weight of the fundamental-cycle syndrome after the protected-cycle coordinates are eliminated. `residual` is 1 while that protected cycle is still in the report. The label `floor+residual` is not Separation's `0+ε`. `residual` is not a Hamming weight.
- Epsilon is a remaining distinction between constructions or inputs. The number of edges whose signs differ under a vertex gauge is one example. It is not the definition of every epsilon, and it is not a norm.
- C is operation cost: the `ops` counts returned by the basis walk, the elimination, the mask search, and the simple-cycle search. Cost is not Phi and not epsilon.

Changing a signing is not discovering cohomology. Two gauge-equivalent signings are two inputs on one level, not two lambdas. A gauge preserves cycle sums. A repair may change an unprotected class. It must preserve the declared protected distinction. Healing does not claim to preserve the cohomology class.

## Representation

The initial presentation is the edge-sign vector `s` in F2^E. The old regression still searches edge flips: the least index of each odd fundamental cycle whose edge set literally equals the protected set is skipped, and the uncrystallized path is an exponential mask on unprotected edges. Literal edge-set equality is the wrong test for membership in the protected subspace. A protected cycle may be a sum of basis cycles.

The richer presentation is the fundamental-cycle evaluation matrix `B: F2^E -> F2^r`. The obstruction is `b = B s`. `P` has one row per declared protected cycle, the edge support of that cycle. Extra frozen edges are further rows. A permitted repair `x` satisfies

```
B(s + x) = b_target
P x = 0
```

which is the stacked system `(B; P) x = (b_target + B s; 0)`. `b_target` is a vector in the span of the protected-cycle coordinates that reproduces the current protected parities. Feasibility is Gaussian elimination over F2. One solution is returned. Hamming weight is not minimized. If a protected support is not in the cycle space, the result is `BadGraph`. If the system is infeasible, the result is `Infeasible`. That is not reported as a clear.

Descent sets `s' = s + x` and recomputes the fundamental syndrome and the protected image from the new signing. `discover` runs that independent check on the two training graphs and refuses when it disagrees. `apply_generator` calls the solver stored on the generator. It does not call `heal_once`.

## What the fixtures do

Overlapping triangles `(0,1,2)` and `(0,1,3)`, with sign 1 only on `(0,2)`, plus an even protected triangle on `4,5,6`. The least-index flip selects the shared edge `(0,1)`, moves the odd parity onto the other triangle, and leaves the floor positive, so that regression does not report a clear. The stacked repair flips an edge that lies on only the odd triangle. Both unprotected triangles become even, the protected triangle stays even, and the floor is 0.

K4 with sign 1 only on `(0,2)` and protected cycle `(0,2,3)`. That triangle is the sum of two fundamental cycles, and the parity constraint is not in the image of the Gram matrix of its coordinate. The repair returns `Infeasible`. It does not succeed by making the protected cycle even.

The bowtie is unchanged as a fixture: odd triangle `(0,1,2)`, even protected triangle `(0,3,4)`. A lawful repair clears the odd triangle and leaves the protected triangle even. `admit_lambda` checks the protected sign before Phi, so a protected edge is `ErasedDistinction`. After the floor is 0, flipping a repaired edge back is `IncreasesPhi`. `heal_once` on a triangle whose every edge is protected is `ErasedDistinction`, because every flip that would lower the floor changes the protected sign.

`separate` requires the same ordered edge endpoints, or an explicit vertex transport that pulls signs back onto those endpoints. Equal vertex count, edge count, and syndrome length are not enough.

`retrospective_merge` returns Ok only when the cycle-space rows span the same space on the same ordered edges, or when produced signings agree under a stated correspondence. Equal odd-cycle flags and equal cycle rank are `ReadoutIsNotEquivalence`. The receipt names that correspondence and the euler controls. It does not print `merge=Ok`. `merge_euler_with_syndrome` still never returns Ok. `repetition_as_law` always returns `RepetitionIsNotALaw`. `vanished_class_as_h1_zero` is unchanged. `large_group_generator_average` and a generator list still return `NotBurnside` with no orbit count. K4 with every sign 1 still compares fundamental-basis search cost with the simple-cycle search. A path, a single edge, and a 65-vertex one-edge graph return `BadGraph("no cycle to cut")`. The simple-cycle walk keeps a word-vector visited mask.

## Aleph statements that were located

Searched `fm/lean/Aleph` only. No file there is a GF(2) solver for this stacked system, so the elimination above is local to this crate and was not copied from a library.

- `0.4.1.0.0.IntegerCochains.lean`: `Cochain1`, `d0`, `d1`, `coboundary_nilpotent`, `isHarmonic`, `exact_harmonic_orthogonal`. Integer coboundary. `d1` evaluates one cycle. It is not elimination over F2.
- `0.4.1.13.4.FiniteObstruction.lean`: `triGauge`, `tri_gauge_even_parity`, `tri_all_ones_no_gauge`, `pathGauge`, `path_gauge_solves`, `self_loop_no_gauge`. Bool gauge equations. An odd triangle has no solution. That is the dual problem (solve for vertex values), not `(B; P)`.
- `0.4.1.13.10.CochainBoundary.lean`: `residuals`, `flipAt`, `boundary`, `diffs`, `xorAll`, `archivePass`, `archive_residuals`. A parent walk selects edges and the check recomputes `boundary`. That pattern is an independent image check for a vertex boundary, not the cycle matrix used here.
- `0.4.1.13.7.CapBoundedElimination.lean`: `orders`, `capSearch`, `capSearch_some`, `capSearch_none_iff`. Permutation search, not row reduction.
- `0.4.2.3.2.SignedCutCyclePartition.lean`: `EvenDegrees`, `GraphicCircuit`, `evenDegrees_partition`. Even-degree supports, not a linear solver.
- `0.8.5.1.0.SourceGluingCycleRepairNotes.lean`: `BinaryCycleFeasibility` is named, and `ported_owed_partition` lists it in `owedFiles`, not in the carried files. It is not a solver in this tree.

## Lambdas 151–154

The four operations are stated in `_ow/uros_ascent_tower/ascent_tower/uros_operations.md`, in the source `uros_structural_compress_expand_metatrans_repswitch.md`, section 1.2. Compression (151) reduces complexity while preserving essential structure. Expansion (152) enriches a compressed form with detail. Meta-Translation (153) moves a structure between domains. Representation Switching (154) changes the mode of presentation. The thesis says reasoning reduces to these four. The same file pairs compression with expansion and still lists all four. The source `structural_metareasoning_analyst.md` inside `_ow/uros_ascent_tower/ascent_tower/structural_metareasoning.md` does not contain these four sentences. Later files reuse the integers 151–154 for other kernels. The archive does not reduce the four.

The move from edge signs to `B` is a representation change: the computation that becomes available is elimination of `(B; P) x = (b_target + B s; 0)`. The least-index flip is not an instance of that system. On the overlapping triangles it leaves the floor positive. The fundamental-cycle rows and the simple-cycle rows span the same cycle space on the bowtie, and that agreement is the retrospective merge. This crate does not add four traits.

## Governing principle (RN-030)

Introduce new structure only when a concrete obstruction demonstrates the inadequacy of existing structure. A preference for a cleaner shape, a second presentation of the same construction, or a name that reads better is not an obstruction. An obstruction is a named case the existing structure gets wrong, refuses, or cannot express, stated so that a reader can reproduce the failure against the structure that was already there.

Enforcement is prospective and mechanical, in the narrow form a check can honestly carry. The contract test `new_structure_requires_a_named_obstruction` (in `tests/_v0_contract.rs`) scans `src/` for `pub struct`, `pub enum` and `pub trait` names. Every name in the adoption baseline pinned in that test (181 names at main `72cce7d42`, 2026-12-25) is pre-existing structure and needs no row. Any name outside the baseline must appear in the ledger below with its obstruction named, or the test fails. The check enforces the record, not the judgment: whether the named obstruction genuinely demonstrates inadequacy is a review question, and the ledger exists so that question has something concrete to be asked about. Renaming a baseline type makes the new name new structure under this rule; that is deliberate, since a rename is where duplicate owners hide.

## Structure admission ledger (RN-030)

| Type | Obstruction: the concrete failure of existing structure that required it |
|---|---|
| — | No post-adoption structure had been admitted before the nvidia salvage slice below. The test that guards this ledger is itself a test, not a type, and adds no structure. |
| `OpsConfig` | Obstruction: the crate's checkers, signed-graph repair, Kan quotient and gate/budget decision functionals existed only as separate library pieces and round-based LLM plumbing; no structure carried the operational run's store location, bridge path, AlephIR binary and operation budget as one configuration a demand could be executed against, so the demand -> retrieval -> decision -> execution -> verification -> receipt chain had no carrier. |
| `OpsDisposition` | Obstruction: `domain::gate::Terminal` names run terminals for the round harness, but no type distinguished the operational outcomes the acceptance record must not fold together — verified vs reused-after-re-verification vs repaired vs lifted vs residual vs budget-stalled vs tamper-rejected — so a reused or tampered result could not be labelled differently from a fresh verification. |
| `OpsReceipt` | Obstruction: `VerificationResult` binds one claim to one checker run; no record type carried a whole demand's retrieval record, executed operads, obstruction witness, repair or lift, Woland gate output, continuation predicate result, model expenditure (calls/tokens/cost) and remaining obligations as one digest-bound receipt the engine itself reads back for reuse and tamper checks. Corrective pass 2 (PR #2044 AMBER review): the digest is canonical form v3 — the repo's existing JCS implementation (`jcs_subset.rs`, included by `include!`, not a new serialization framework) over every material field including `reuse_kind`/`source_receipt` (which distinguish verified-result caching from certificate verification and carry the original evidence reference across repeated reuse); receipt validation is strict typed JSON parsing (duplicate keys, missing/mistyped fields, non-null `authority_effect` refused); v1/v2 delimiter receipts remain verifiable as historical evidence with their weaker integrity guarantees documented in the run record. |
| `ArmKind` | Obstruction: the Python ablation (Stage 9) distinguished monolithic vs split arms only by stringly `kind` fields compared at runtime; no typed arm kind existed in `_v0`, so a misspelled or swapped treatment could not be refused at construction. |
| `ArmConfig` | Obstruction: `_v0` had no declared-arm structure at all — nothing bound an ablation arm's seeds, models, crucible/checker identity, budgets, origin, and problem/state/checker/prompt digests into one immutable declaration a run record could be checked against, so declared-vs-executed divergence was unrepresentable. |
| `AblationRefusal` | Obstruction: the pairing and counting failures (seed-set mismatch, receipt reuse, duplicate run id, claimed-vs-replayed terminal mismatch) had no typed refusal type in `_v0`; without it the ablation discipline could only fail by panic or silent miscount. |
| `RunRecord` | Obstruction: no structure carried a replayed run's arm + seed + run id + receipt digest + terminal + replay level + synthetic-checker flag as one record, so counting rules (unique run id, no receipt reuse, CheckerReexecuted-only mathematical terminals) had nothing to operate on. |
| `ArmTally` | Obstruction: no per-arm tally separated counted terminals from unverified ones (synthetic-checker runs, below-reexecution mathematical terminals) and incompletes; a single counts map would fold synthetic VERIFIED into verified counts, the exact failure the Python stage existed to prevent. |
| `AblationTable` | Obstruction: no table type carried both arms' tallies together with execution origin, never-promoted research status, the synthetic-origin empirical-claim fence, and AuthorityEffect None as one auditable result. |
| `Relation` | Obstruction: the crate had no finite witness-relation type over shared variables — `FiniteCategory` is a named-arrow table, not a relation — so the RN-016/RN-017 claims about endpoint composition erasing a shared binding, and composition by natural join, had no carrier on which they could be checked at all. |
| `StarWitness` | Obstruction: the RN-018 four-vertex star existed only as prose in `experiments/research_nuggets.md`; its edges and leaf supports had no named finite record a checker could run against, so pairwise compatibility, cycle rank and the absence of a global state were uncheckable as stated. |
| `ResultExposure` | Obstruction: `VerificationResult` carries no dependencies field and no unresolved-obligations field, and its failures are a single detail string, so the RN-014 five-section exposure (verified content, dependencies, unresolved obligations, provenance, localized failures) cannot be produced from the existing result type. |
| `ExposureRefusal` | Obstruction: exposure construction can fail (a result with an empty claim id), and no existing refusal type covers it — the per-checker refusal types are keyed to claim checking, not to exposure of a finished result. |
| `TemplateAudit` | Obstruction: `TemplateSpec` has no preserved-distinctions, erased-distinctions or verification-demand fields, so the RN-020 six-field template record cannot be formed from the existing template type, and nothing refused an incomplete template record. |
| `AuditRefusal` | Obstruction: an audit refusal must name the missing RN-020 field; `TemplateRefusal` covers template construction and rendering failures, not audit completeness, so an incomplete audit record had no typed refusal. |
| `Validity` | Obstruction: validity existed only as prose labels in claim ledgers; RN-021 requires validity as a field independent of novelty, and no type in the crate carried it. |
| `Novelty` | Obstruction: novelty was not represented anywhere in the crate, so a verified-but-established result and a novel-but-invalid one could not be distinguished by any record (RN-021). |
| `ProvenanceClass` | Obstruction: the four RN-022 provenance classes (imported, represented, independently reconstructed, independently verified) existed only as words in review prose; `ResultProvenance` has two classes and is about checker origin, not about how a mathematical item entered the record. |
| `EvaluationRecord` | Obstruction: no record type combined validity, novelty and provenance for one item, so the RN-021/RN-022 evaluation ledger had nothing to keep its rows in, and nothing could refuse a verified label supplied without a checker run. |
| `EvaluationRefusal` | Obstruction: the verified-class gate (RN-022) needs typed refusals for a verified claim without a checker-run reference and for a checker-run reference decorating an unverified class; no existing refusal type names either failure. |
| `QuipRefusal` | Obstruction: no existing refusal type can say that two states were measured on different terms, that a reading set is empty, or which compression level lost which fact; `symbol_wire::Refusal::ResidualOpen` carries no level. |
| `Terms` | Obstruction: two density observations could be compared although their sampler, feature map or pair checker differed; no type in the crate carried those shared rows, so the comparison could not be refused. |
| `Reading` | Obstruction: `sbe_process` takes one text and returns one state, so several sampled readings of the same prompt with their counts could not be represented. |
| `QuipState` | Obstruction: the 28-bin letter-pair state puts every digit in one bin, so replacing 15359 by 99999 leaves it exactly unchanged; no state over readings existed. |
| `Question` | Obstruction: nothing in the crate paired a question with the replies each reading predicts, so the value of asking could not be computed. |
| `QuestionScore` | Obstruction: an entropy drop and its cost had no typed result, so a question that costs more than it removes could not be told from a useful one. |
| `PairVerdict` | Obstruction: `SignedGraph` signs are 0 or 1, so an unrelated pair had to be recorded as agreement or contradiction, which creates false cycles. |
| `TwoCamps` | Obstruction: the signed-graph repair needs a protected cycle and returns a changed signing; it does not name the claims on an odd cycle for a person to recheck. |
| `ClaimGroups` | Obstruction: three mutually exclusive open answers form an odd triangle and are consistent; the sign test alone reports them as a fault. |
| `LevelRecord` | Obstruction: `renormalize` handles one level of `key=value` lines and records no size, so loss against compression could not be tracked across levels of prose. |
| `PartEffect` | Obstruction: `app::ablation` tallies two declared arms over seeds; it cannot say which part of one prompt carries the effect. |
| `QuipRoute` | Obstruction: `symbol_wire::Route` has only refuse and repair, so asking the person a question was not a possible outcome. |
| `QuipReport` | Obstruction: the state's entropy and its ordinary-probability twins had no common record, so a gain could be reported without the baseline it must beat. |

## Measurement

Verified Lean theorems are counted only when the log names `_V0Sign`, contains `EXIT:0`, contains no `error:` line, and contains the SHA-256 of the current `lean/_V0Sign.lean` bytes. Otherwise the count is 0, including when the log is absent. Historical verification stays 0. The cost row is a comparison inside this successor. It is not evidence that a historical archive was compressed.

## Open

Whether a protected cycle of even weight in its own coordinate can be given a smaller target than "the class in the protected span" is not settled here. The K4 fixture is the infeasible case of the target above. Epistemic renormalization is not identified with Phi or with epsilon. This crate does not import that code.
