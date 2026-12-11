# Lean source ownership

[Source register](SourceTaxonomy.tsv) · [Native DAG subjects](../../dag/taxonomy/dag_subjects.tsv) · [Imported TFQM source graph](../../atlas/reconstruction_tfqm.tsv) · [Mixed declaration reviews](../../governance/lean/math_ownership/mixed_declarations.tsv)

Each row identifies one of the 3,587 Lean sources that lived under `lean4/` at `2262b47cea76e6ff04e581de621ebd308d0a301a`. Search by theorem in `purpose`, by ID in the DAG and Atlas columns, or by either filename. Open `current_home` for the maintained file. `proposed_home` records the destination to test for sources still at their old paths. `home_basis` explains the decision and flags a destination occupied by different bytes.

For the full current estate, filter the file inventory by `fm/lean/` or `lean4/`. The receipt index gives the registered and current source paths and compares their bytes with the receipt. [File inventory](../../dag/taxonomy/file_estate.tsv) · [Lean receipt index](../../dag/taxonomy/lean_source_bindings.tsv)

| Question | Evidence in the register |
| --- | --- |
| What does the file do? | `purpose` and `review_evidence` give the individual Slice 2 review. `role` distinguishes mathematical implementations, applications, mixed files, test fixtures, historical sources, and Lake configuration. |
| Which programme or edition uses it? | `source_collection`, `source_lake_targets` and `source` identify the source package and its reviewed callers in Lake. A blank Lake field means the review recorded no target. |
| Where does the native DAG cite it? | `native_dag_ids` and `native_artifact_roles` record the IDs and roles from the native artifact inventory. A document reference can point to a proof file. Proof receipts are a separate registration. `reviewed_subjects` uses the DAG’s controlled subject vocabulary. |
| How does it enter the Atlas? | `atlas_file_topic` requires a matching Git blob in the published file index. The three Atlas claim columns preserve primary, claim-specific and contextual links. `tfqm_source_ids`, `tfqm_stages` and `tfqm_stage_topics` refer to the imported source graph. Empty fields indicate missing recorded links. |
| Is it a statement, its solution, or an implementation? | A generated TFQM challenge and its solution share a `contract_node`. `paired_source` retains the other edition identity and the two rows have different roles. The source comparison checks every cited theorem and the seven pairs of import groups. |
| Does another file contain these exact bytes? | `source_blob` and `source_sha256` bind the original file. `current_blob` binds the current edition. `other_exact_sources` lists every other tracked regular Lean file with the current body under `lean4/` or `fm/lean/`. Equal basenames alone never establish a match. |

## Physical homes

- Shared mathematics goes in the subject directories under [Math](Math/). For example, [FiniteCochain](Math/AlgebraicTopology/FiniteCochain.lean) proves that every cocycle on the represented triangle is a coboundary. Lean reports `propext` and `Quot.sound` for that theorem. [EffectFrameBusch](Math/QuantumInfo/Measurements/EffectFrameBusch.lean) studies finite measurement effects. Its three-dimensional representation uniqueness theorem uses `propext`, `Classical.choice` and `Quot.sound`.
- Upstream snapshots that were stored at `fm/lean/_external` now live in [External](Math/External/). Three basenames already exist at the Math root with different bytes (`PvsNP.lean`, `RiemannHypothesis.lean`, and `23.lean`); the moved copies stay under `External/` so those roots are unchanged. The fourteen files are not Lake roots in `fm/lean/lakefile.toml` or `Math/lakefile.lean`. They import `FormalConjectures` and `QuantumComputation`, which neither package requires. `fm/lean/Aleph` does not import them.
- Anomalon Cosmos core files moved out of the flat `fm/lean/` root live in [AnomalonCosmos](AnomalonCosmos/) (`Apartness*`, `Beginning`, `Minimality*`, `MinimalSeparation`, `NoOutside*`, `ObsDescent`, `Primitive*`). Duplicate flat copies under `fm/lean/` whose subfolder owners already existed under `Math/`, `U0/`, `U1/`, `WitnessedDifference/`, `Research/`, `Studies/`, or `Archive/` have been removed, and `SourceTaxonomy.tsv` has been updated to point `current_home` at the surviving paths.
- Genesis source editions live in [U1/Archive](U1/Archive/). The original programme’s module layout remains available to its Lake targets. Other archived packages occupy [Archive](Archive/). A historical path can instead resolve to an existing subject owner. For example, the MUB challenge and solution for the same target each retain their own source identity in [MUB](MUB/).
- Generated contract checks live in [ProofChecks/Tfqm/Contract](ProofChecks/Tfqm/Contract/). The MUB entries already held in the MUB programme reuse their existing bodies. [Handoffs](Handoffs/) groups the published handoff modules and their companion checks.
- For a mixed file, `proposed_home` identifies the application’s source. `slice2_named_declarations` counts names found by that parser, and `mixed_declarations_reviewed` counts decisions applicable to the current bytes. The parse status records partial results. Use the separate declaration review to select the pieces that qualify for Math. For example, nine named selections in [LggrVIII](LGGR/LggrVIII.lean) cover report collisions and integer cochains. Its `open_chain_exactness` theorem constructs a potential for two specified edges. The selection ledger records the qualified names, exact original lines and proposed Math owner.

Nineteen older DAG source pins differ from the later `lean4` import. Sixteen point back to an exact original already preserved in the experiments. The remaining three earlier Git blobs are in [Archive/DagEditions](Archive/DagEditions/). The DAG layout names those older editions, while the `lean4` IDs continue to name their later imports.

The register accounts for all 908 historical paths. They resolve to 893 physical source bodies, including 158 that FM already held. The 301 TFQM statement/solution pairs cover 1,492 statement instances. Their frozen challenges include deliberately open proofs. Both roles and the raw bytes survive relocation.

## Placement status

The register assigns a proposed home to every source in the cohort. Verified transfers account for 1,547 original paths. All 25 surviving Slice 2 decisions to reuse existing math sources have a physical FM home. Among the 2,040 paths still in `lean4/`, the next checks follow the reviewed role.

| Remaining source role | Paths | What the placement still needs |
| --- | ---: | --- |
| Whole-file mathematics | 1,053 | Check the mathematical subject, public import names, application callers and the owning Lake target. |
| Verification fixtures | 392 | Preserve the tested programme, expected failures and replay entry point. |
| Applications or studies | 321 | Move the owning package with its registered targets and receipts. |
| Mixed application and mathematics | 213 | Review named declaration boundaries and dependencies before extracting mathematics. |
| Shared implementations | 61 | Resolve the public clients to one implementation and replay them together. |

Eighty-one of these 2,040 paths already have an exact FM peer. Five transferred source identities still have a second body in a separately registered FM module. The check rejects three copies of a cohort body and any additional copy of a transferred historical body. Five proposed tensor destinations differ from their sources by import qualification. Inspect `proposed_existing_blob` and the declaration imports before using those destinations.

From the repository root, `lake -d fm/lean build QuantumPhysics` checks the public module `GleasonRationalPlane` used by both TFQM contract files for TFQ-1014. Its source has the same bytes as the reviewed TFQM edition. It proves that the specified binary frame function on nonzero rational 2-vectors is invariant under nonzero scaling, sums to one on orthogonal frames, and has no quadratic representation. Lean 4.33.0 reports `propext`, `Classical.choice` and `Quot.sound` for each of its five theorems. The two Rust controls check bounded integer rays and the witness `(1, 2)`, where the forced quadratic form gives `3/5` and the binary function gives `1`. [Lean proof](Sciences/Physics/Quantum/GleasonRationalPlane.lean) · [TFQ-1014 derivation](../../dag/derivations/tfqm/derivations/10_finite_qm_core/tfq_1014_fq_gleason_d2_rational_plane_obstruction.md) · [Rust controls](../../code/rust/tests/finite_frame_and_quotient.rs)

The Lean governance record binds the proof at its original TFQM path, which the relocation map resolves to the same FM bytes. The Rust governance record binds the current test source. [Lean record](../../governance/lean4/Tfqm/GleasonRationalPlane.contract.score.yaml) · [Rust record](../../governance/rust/records/tests/finite_frame_and_quotient.rs/record.contract.score.yaml)

The real- and complex-sphere implementations each have one owner in `Math/QuantumInfo`. For the 19 Lean sources in the imported Gleason audit, the register can also resolve citations that use the original `lean4/<module>.lean` spelling. Each link requires both an explicit TFQM citation and the original path's matching SHA-256. This connects the two sphere proofs to TFQ-1056, TFQ-1058 and TFQ-1059. The records retain their imported IDs and their separate claim terms. [Quantum guide](Sciences/Physics/Quantum/README.md) · [Imported source pins](../../dag/derivations/tfqm/derivations/evidence/lean_receipts/gleason_lean_audit.json)

The continuum shadow and development each have a single source in `Sciences/Physics/Quantum`. They implement phases 3 and 4 of the TFQM measurement programme. The imported record TFQ-1060 cites both modules. Their Rust receipt producers run exact finite instances, including nine-ray tomography and factorized states. The source register preserves the earlier `Math/QuantumInfo` proposal and records the verified programme home separately. [Quantum guide](Sciences/Physics/Quantum/README.md) · [TFQ-1060 derivation](../../dag/derivations/tfqm/derivations/10_finite_qm_core/tfq_1060_fq_born_qi3_continuum_completion.md)

## Reproduce the checks

Run these from the repository root in a checkout of the edition being checked.

```sh
python governance/lean/math_ownership/source_edition.py check
python governance/lean/math_ownership/source_edition.py export lean4/Tfqm /tmp/tfqm-replay
```

The export creates a fresh directory with the original module paths, companion files and executable bits. It verifies Git object digests before installing the directory. This makes old package-relative imports and the original contract groups usable without maintaining another checked-in copy. On Windows, supply a new directory under the local temporary directory.

The register can be regenerated from the completed Slice 2 checkpoint. Its catalog SHA-256 is `96e32e9ed6eda1218945729c2d35fce904b03bc8e00f354ed44514df54da27fd`. The regeneration verifies each original source against Git and joins the preserved DAG and Atlas editions. The ordinary check above uses only the repository.

```sh
python governance/lean/math_ownership/source_taxonomy.py --checkpoint /path/to/completed-slice-2 --target HEAD --check
```

[Slice 2 checkpoint procedure](../../governance/lean/math_ownership/README.md) · [Receipt path aliases](../../dag/derivations/lean_receipt_relocations.json)
