# Slice 2 lean4 ownership audit

The [source ownership register](../../../fm/lean/SourceTaxonomy.md) joins the Slice 2 review to the DAG, Atlas, physical transfers and exact duplicate inventory.

The input is the Git tree at `37ca8550acf142eed9ef6b0f68d6805dc4382019`.
The audit reads every tracked Lean source under `lean4` and checks its
checkout bytes against the Git blob before scanning. The catalogue includes
ordered imports, named declarations with line spans, the nearest tracked
toolchain pin, the stock parser result, and a separate elaboration status.
It also includes current Lake routes, possible importers, DAG index
references and byte-identical paths.

All **3,702 original files have an ownership decision**. The final 2,948
extend the 754-path checkpoint. All 48 files with an exact copy under
`fm/lean/math` have been reviewed. The stock parser recovered 94,453
named declarations and issued diagnostics for 639 files. The elaboration
column records 967 matching historical passes, five standalone passes and
2,730 files without a matching run.
[Complete checkpoint](checkpoints/complete-ownership-summary.json) · [Subject ledgers](reviews) · [754-path checkpoint](checkpoints/computation-finite-to-continuum-summary.json)

| Ownership decision | Original files |
| --- | ---: |
| Move the whole mathematical source | 1,187 |
| Extract specified math from a mixed file | 214 |
| Reuse a byte-identical source | 64 |
| Retain a shared implementation | 62 |
| Retain with its application | 322 |
| Retain as a verification fixture | 945 |
| Preserve a historical source | 908 |

The [Slice 2 closeout and three parallel work orders](PARALLEL_SLICES.md) reconcile these decisions with the current package layout and give the starting inputs for Slices 3–5.

Use the [five-slice acceptance checklist](ROADMAP_CHECKLIST.md) to compare a candidate revision with the original roadmap, replay its Lean and Rust pilots, and identify the remaining ownership and translation work.

## Mixed declarations in Slice 3

The 214 `extract_math` files contain 10,276 named declarations recovered by the Slice 2 parser. The parser recorded diagnostics for 41 files and the original audit matched elaboration evidence for 105. Use the declaration report to select work from the original file reviews and see which decisions still apply at a candidate commit. Its JSON Lines output includes one record for every mixed file, including files with partial parses. Each selection binds the source digest, qualified name and original line span. The report also identifies its catalog digest, decision ledger digest and target Git revision. [Declaration decisions](mixed_declarations.tsv) · [Report](mixed_declarations.py)

```sh
python3 -B governance/lean/math_ownership/mixed_declarations.py \
  --checkpoint ../omega-math-ownership-parallel-report --target HEAD --summary
```

Omit `--summary` for the per-file declarations, proposed owners and original review evidence. An unselected declaration is `unreviewed`. A changed or missing source makes an existing decision `needs_revalidation`. A registered whole-file move with the same blob preserves the decision. `propose_extraction` records a proposed math owner. A performed extraction still needs its new module, consumer checks and receipt.

The first ledger covers all 11 named declarations in `AuthIncompleteness.Core` at source SHA-256 `28aba23d3c11dfe5847c72fe8fac86f4041ee5e979776f5ce0e6b3d81fdc29ce`. Four declarations concern arbitrary report functions and Boolean predicates. They define factorization and adequacy, prove that a total report-only decision requires adequacy, and prove that two proposals with the same report and different validity obstruct such a decision. The seven declarations about `Packet` and its example receipts stay with the caller. These decisions leave 10,265 declarations awaiting selection. [Reviewed source](https://github.com/dbccpage/omega_codex/blob/e285a72883d415cc73697094771537a181bfe739/lean4/AuthIncompleteness/Core.lean)

Running `lean --json lean4/AuthIncompleteness/Core.lean` on the original source with Lean 4.33.0 (`d8b18978322d`) and 4.36.0 (`611c117bfaf7`) reproduced all four `#print axioms` results. The two general theorems and the two application theorems `self_receipt_blocks_authorization` and `complete_receipt_decides_toy_contract` all have empty axiom lists. The proposed extraction must preserve the qualified imports used by the standalone authorization packages. [Omega caller](../../../fm/lean/TfqmAuth/Omega/AuthorizationComparison.lean) · [Owning Lake route](../../../fm/lean/TfqmAuth/Omega/lakefile.toml)

## Run

Run the audit from a checkout containing these tools and the pinned input
bytes under `lean4` and `fm/lean`. If those sources have moved, copy this
audit directory to the same path in a worktree at the input revision.
The standalone math tree can stay outside the checkout. The audit uses Git
tree metadata to match copies there. At the pinned input it reads
`fm/lean/math`. In a revision containing `fm/lean/Math` it renders proposed
destinations with the directory spellings from that revision. A proposed
destination still needs a matching blob before it counts as a reusable source.
Python 3.11 or later and the Lean version pinned by the input revision are
sufficient. [Current math package](../../../fm/lean/Math/)

```sh
python3 -B governance/lean/math_ownership/audit.py \
  --revision 37ca8550acf142eed9ef6b0f68d6805dc4382019 \
  --out ../omega-math-ownership-parallel-report
```

Use `--lean /path/to/lean` to select an installed compiler. The run writes
`catalog.jsonl` and `summary.json`. The summary records the catalogue digest,
coverage, and counts for review, syntax and elaboration. The bulk catalogue
is local to the output directory. Repeating the same inputs produces the
same output bytes.

## Read the results

The scanner uses Lean's header and command parsers with the stock environment.
It handles ordinary namespaces, sections and mutual declaration blocks.
Imported and source-defined syntax extensions can require their owning
package to parse cleanly. A row with `stock_diagnostics` includes the error
count and the first five diagnostics. Its declaration list can be partial.
An elaboration row marked `recorded_pass` cites saved checks whose source,
dependency digests and toolchain match the snapshot. Dependencies in
archived source trees are read at the same Git revision.

Lake routes come from the root, FM and tracked TOML packages under `lean4`,
`dag` and `experiments`. The summary lists each matching package's toolchain.
A file's directory pin and its consumer's package pin can differ. The
`TFQMTensor` target, for instance, selects Lean 4.35.0 for files whose
nearest directory pin is 4.33.0. Possible importers are
name matches across the tracked source roots and can include candidates
from multiple packages. Resolve each affected import in its package before
moving it. DAG index links identify existing records for review.

Reviewed dispositions bind to source digests. The audit carries forward
matching Diţă and historical-source decisions and verifies byte equality
before recommending reuse. A changed reviewed digest is marked stale.
[Original review ledger](reviews.tsv) · [Subject review ledgers](reviews) · [MUB source map](../../../fm/lean/MUB/source_map.tsv)

`check_duplicate` rows need a review of declaration identity, target
ownership and consumers. `review_required` rows need a decision from the
source and its callers. The complete ownership review precedes relocation.
The Fermat proposal reuses the byte-identical number-theory file. Its
owning target and callers will be checked under the consolidated layout.
[Fermat receipt](../../../dag/derivations/11_registered_modules/fermat_primes/evidence/lean.json)

## First inventory

The run reconciled 3,702 paths with Git. Lean 4.33.0 recovered 94,453
declaration names and reported stock parser diagnostics in 639 files.
The audit matched 967 recorded elaboration checks, including 100 files
with stock parser diagnostics. The other 2,735 files have `not_run`
elaboration status. The syntax scanner adapts the earlier implementation
from local revision `12dc27d70cc8b210c75d0b3f26a78f5042226d59` on
`codex/unify-math`.

The first ledger had 91 reviewed dispositions. The 3,611 pending paths included
252 duplicate candidates. In total, 48 `lean4` paths have a byte-identical
counterpart under `fm/lean/math`.

## Duplicate and provenance review

The second batch increased reviewed ownership decisions from 91 to 135.
Forty decisions name existing math copies as the proposed source homes.
Each pair has the same Git blob, and each decision cites the source
declarations and an elaboration check. Four decisions record the
`SourceWalkShared` owners already used by the root and FM packages.
[Review ledger](reviews.tsv)

The reuse decisions cover 35 matching recorded checks and five standalone
Lean 4.33.0 elaborations. The standalone run used the pinned source bytes
and appended `#print axioms` queries for all 68 named theorems in those
five files. All queries passed.

- `FiniteObstructionTwoComplexes.d1_d0` states `d1 (d0 f) = 0` for
  `f : V3 → Int`. It uses `propext` and `Quot.sound`.
- `TwoMarkCoboundary.all_self_coboundaries_zero` gives zero at both
  diagonal positions for each of the four two-mark maps. It uses `propext`.
- `TensorProductImport.tensor_on_deltas` identifies the tensor of the
  two Boolean point indicators with the indicator of the pair. It uses
  `propext`.

The receipt records every query result and the input digests.
[Standalone elaboration receipt](standalone_elaboration.json)

Seven candidates with math copies needed package-level review at that checkpoint. Two
`Core` paths expose the same `ProjectionFiber.Core` declarations through
different module names. Four candidates import Mathlib, including the
FQCD source that also imports `FermionSignWilsonDiracGamma5`.
`TensorCompositionBoundary` needs the `HWKernel` import resolved in
its owning package.

The TFQM intake manifests now supply provenance to the catalogue. At the
pinned revision, 335 files match the recorded import bytes.
`Imported/LegacyTopLevel/PrimitiveDifference.lean` has a different digest,
and nine recorded paths are absent under the current TFQM source root.
That checkpoint left 3,567 open decisions.

## TFQM verification fixtures

Each challenge contains theorem statements with open proofs. Each paired
solution repeats the statement and supplies the cited declaration, including
its universe arguments. The review reconstructed each solution from its
challenge, compared the complete texts and checked the DAG node identifier.
All 616 sources also matched the paths and SHA-256 digests in their governance
companions. The seven pairs of import lists partition the 301 module pairs.
This accounts for 1,492 paired statements and 548 new disposition decisions.
The earlier ledger already covered 68 of these files. The catalogue records
each pair, its node and the cited theorem names. The underlying implementations
have their own review rows when present under `lean4`.
[Pair checker](tfqm_contracts.py) · [TFQM graph](../../../dag/derivations/tfqm/derivation_dag.json)

## Projection and tensor ownership

The flat TFQM `Core` and the qualified projection-fiber `Core` share the
same declarations and bytes. Four TFQM package targets select the flat
module and six fiber modules import the qualified one. Both can use the
same existing math source. `fm/lean/Core.lean` declares `WitnessedDifference`
structures and has separate consumers. The migration needs to preserve the
meaning of each package's `import Core`. The fiber replay records
`classOf S x = classOf S y ↔ S.r x y`, with `Quot.sound` and `propext`.
[Fiber replay](../../../dag/derivations/integration/tfqm/projection_fibers_replay.json) · [Finite Hilbert package](../../../lean4/TfqmFiniteHilbert/lakefile.toml)

The three matrix modules have existing math copies. `TensorOperationalCone`
imports the rank-one cone argument, `TensorReachability` imports the rectangular
Schmidt basis theorem, and `TensorCoordinates` imports Hermitian tomography.
The historical Stage 27 transfer binds the source hashes and Lean 4.35.0
replays. It also records a Lean 4.33.1 allocation failure in the cone module.
The proposed math homes still require relocation checks under the chosen pin.
[Stage 27 transfer](../../../dag/derivations/integration/tfqm/tensor_stage.md)

`TensorCompositionBoundary` mixes two mathematical results with the Hilbert
walker's interface test. The review compiled the existing definitions and
proofs from the line starting `def tensor` through the line preceding
`structure NonForcingPack`, inside their original namespace on Lean 4.33.0.
The probe source SHA-256 was
`9732c203957af98f81885dcc5bf278e36e04564ef00f8cb03330509263079f45`.
The integer Bell table has no product factorization (`propext`), and splitting
and rejoining a function on `Sum Bool Bool` returns that function (`Quot.sound`).
The ledger assigns these declarations to math and keeps the `NonForcingPack`
test with the caller. The probe covers those two proofs only.
[Reviewed decisions](reviews.tsv) · [Finite Hilbert source bindings](../../../dag/derivations/integration/tfqm/finite_hilbert.json)

`FQCD/StrongCouplingAreaLaw.lean` has a byte-identical math copy. The block
from `animalGeometricSum` through `geometric_sum_bound` gives a reusable real
bound. For `0 ≤ z ≤ 1/5` and a natural `A0 ≥ 1`, it bounds
`z ^ A0 / (1 - z)` by `(1/4) ^ A0`. The proposed home for that block is
`fm/lean/math/fqcd/GeometricSum.lean`. The subsequent lattice specialization
and the Wilson–Dirac interface belong with FQCD. In particular, the Abelian
area-law theorem uses the supplied `cluster_expansion_bound`. The original
Lean 4.35.0 receipt lists `propext`, `Classical.choice` and `Quot.sound`
for the area-law theorem. Rechecking the extraction is a subsequent step.
[FQCD decision](reviews/fqcd.tsv) · [Original replay](../../../dag/derivations/evidence/lean_receipts/campaign_tfq-1052_lean_replay.json)

## Compare the checkpoint with file moves

Use a Git commit available in the checkout. The comparison verifies the
saved catalogue against its digest and baseline Git tree. It looks up
moved paths in the target's receipt relocation map and checks their Git
blobs. It also reports changed files, new `lean4` paths and unregistered
copies. The review status in each row belongs to the original checkpoint.

```sh
python3 -B governance/lean/math_ownership/compare_moves.py \
  --checkpoint ../omega-math-ownership-parallel-report \
  --target dd26a6ffd783d9a2edf093575314c440c8d3ef66
```

At the earlier 689-decision checkpoint, all 3,702 original paths and blobs
matched `1d25e0c54c2d` on `main`.
PR #808 at `83d637b6cc02` moved 103 of them. Each old path has a registered
destination with exactly one copy of its original blob in the target's Lean
tree. The other 3,599 still match at their original paths. The 38 previously
reviewed sources have new destinations. The other 65 comprise 53 computation
and 12 finite-to-continuum sources that were pending at that checkpoint.
[Verified move map](checkpoints/pr808-moves-83d637b6.json) · [Migration PR](https://github.com/dbccpage/omega_codex/pull/808)

The 17 Diţă sources appear under `fm/lean/math` as `DitaTorus.lean` and
`DitaTorus/` at the PR head. At that revision the six active `MUB.*` modules
lived under `fm/lean/mub`. The review proposed `fm/lean/math/mub` and
called for preserving the Diţă library's import path and one physical
home for each module.
Their current home is [fm/lean/MUB](../../../fm/lean/MUB/README.md).
[MUB source map at the compared revision](https://github.com/dbccpage/omega_codex/blob/83d637b6cc0268af58fe5efe0b4fdd2f242f7ea4/fm/lean/mub/source_map.tsv)

## Computation and finite-to-continuum review

All 65 paths pending in the original #808 move comparison now have a
digest-bound decision in the ledger. Each row names the mathematical
construction and cites a proof receipt or the derivation that uses it.
The proposed homes follow the existing module names under
`fm/lean/math/Computation` and `fm/lean/math/FiniteToContinuum`.
[Reviewed decisions](reviews.tsv) · [Original move comparison](checkpoints/pr808-moves-83d637b6.json)

Two files illustrate how consumers determined ownership. `ModularDigons`
uses `FaceZp` and `unsatFaces` from `PhiOneDichotomyFixtures`, and
`WitnessedDifference.FibreRadius` uses its rational residual. Those definitions
belong to the math library alongside their finite examples. In
`R7DisjointInterchange`, `disjoint_native` proves that either order of two
disjoint swaps is accepted in arbitrary word contexts. The three execution
counts in that file belong to the fixed checker on three specific tapes.
[Modular digon consumer](https://github.com/dbccpage/omega_codex/blob/37ca8550acf142eed9ef6b0f68d6805dc4382019/lean4/Computation/ModularDigons.lean) · [Residual consumer](https://github.com/dbccpage/omega_codex/blob/37ca8550acf142eed9ef6b0f68d6805dc4382019/lean4/WitnessedDifference/FibreRadius.lean) · [Disjoint swap derivation](../../../dag/derivations/owe_350_r7_presentation_paths/disjoint_interchange.md)

The pinned inventory matches proof receipts for 52 of the 65 files.
For example, `ReachCertificate.check_sound` proves that an accepted
certificate gives a reachable target under the supplied rules. Its receipt
lists `propext` and `Quot.sound`. For a cyclic character with a value
different from one, `CharacterOrthogonality.nontrivial_sum_zero` proves
that its finite sum vanishes over the supplied scalars with no zero divisors.
Its receipt lists `Quot.sound`. The other 13 files have source and ownership
evidence and retain the inventory’s `not_run` elaboration status.
[Rewrite checker receipt](../../../dag/derivations/08_spine/evidence/lean_receipts/computation_reach_certificate_verification.json) · [Character receipt](../../../dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_character_orthogonality_verification.json)

At #808 revision `ce5a7ec0b081`, each of the 65 proposed paths is both
the unique location of its original Git blob and a named root of its
owning Lake library. The original `FiniteToContinuum` target omitted
`Owe10FiniteTerms` from its roots. The compared revision registers it.
All 103 moves now have an ownership decision. For the earlier 38, the
historical proposed paths differ from the registered destinations.
The other 3,599 baseline sources still match at their original paths.
[Lake configuration at the compared revision](https://github.com/dbccpage/omega_codex/blob/ce5a7ec0b081cc89b55a7c600d788efd843e4e15/lakefile.toml)

## Subject reviews

Each TSV row binds an original path and SHA-256 to an ownership decision,
its proposed owner and the evidence used to identify its current role.
The audit reads the original ledger and every `reviews/*.tsv` file. It
checks source paths against the pinned input, validates each destination
against its disposition, and resolves evidence files and cited Lake targets.
The five standalone checks use the later receipt that ships with this audit.
A changed source makes its decision stale. A different canonical home for a
shared implementation or an exact-reuse decision must still have identical
bytes. For `extract_math`, read the reason for the
specific declarations and the caller that keeps the remainder. Proposed
owners need their public imports, package routes and replay consumers
checked at relocation time.

The original odd-characteristic MUB package and its central reference copy
have identical bytes. Its saved Lean 4.35.0 replay assumes a supplied
nontrivial unitary additive character on a finite field of odd
characteristic. On those terms `mub_family` gives the unnormalised pairing
identity across its `q + 1` indexed bases. The receipt lists `propext`,
`Classical.choice` and `Quot.sound`. The construction of the complex
character remains open in that file. The independent qubit result
`mub2_three_bases_orthogonality_and_unbiasedness` uses explicit
Gaussian-integer vectors in `WitnessedDifference.GaussianIntQuantumReadout`.
The ledger identifies their extraction from the project-specific readout.
[Odd-characteristic replay](../../../dag/derivations/integration/ready_intake_50/odd_characteristic/campaign_mub-prime-power-construction-odd_lean_replay.json) · [MUB source map](../../../fm/lean/MUB/source_map.tsv) · [Qubit decision](reviews/witnessed-difference.tsv)

All 42 `ProjectionObstruction` sources have corresponding FM math files.
Twenty are byte-identical. The remaining 22 have identical declaration
and proof lines, with differences confined to case and underscores in the
imports. Twenty of these decisions point to existing math destinations.
Two files contain axiom-print queries and stay verification fixtures. Package-level
import resolution and elaboration are still required before unifying the
routes. The stricter `reuse_existing_math_source` decision requires exact
bytes.
[Projection decisions](reviews/projection-obstruction.tsv)

The TFQM review traced bare `Imported.LegacyTopLevel.*` imports through the
Grade One replay as well as the package-qualified names. This identified
six live dependencies that the stock import-name index did not resolve.
The Reasoning ledger records 56 pinned upstream sources and 38 forwarding
modules that call 254 named proofs. The 15 rejected
`Research/UnnamedStructure/C1` mutants stay paired with their refutations
and the recorded failure of each attempted proof.
[TFQM decisions](reviews/tfqm.tsv) · [Reasoning and OWE-200 decisions](reviews/reasoning-owe200.tsv) · [C1 counterexample decisions](reviews/research-fixtures.tsv)

## Routes for the first moves

At `efdbf01f3cab`, all original files retained their paths and bytes on
`main`. At `dd26a6ffd783` in #808, 103 had exactly one location at their
registered destination and the other 3,599 retained their original paths
and bytes. Sixty-five proposed paths match the registered destination.
The table below lists the 38 that differ. Sixteen change only the
capitalization of `Computation`. Use the registered routes for that
revision. The proposed homes for `QcConcatenation` and `QcRepairQueue`
use the same uppercase package directory.
[38 earlier aliases and their registered destinations](checkpoints/pr808-aliases.tsv) · [Registration at the checked revision](https://github.com/dbccpage/omega_codex/blob/dd26a6ffd783d9a2edf093575314c440c8d3ef66/dag/derivations/lean_receipt_relocations.json)

Applying those registrations, 1,467 distinct proposed FM file destinations
and 103 directory prefixes have consistent spelling under case folding.
The two identical `Core` sources reuse one existing implementation. Two
mixed engine files propose one extraction into `FiniteTableDecision.lean`.
`EngineObstructionGate` supplies `Factor` and `lookupRow`, and
`EngineCertificateBoundary` supplies `RowsValid` and the conversions.
For 12 tensor sources and 20 projection-obstruction sources, the existing
FM versions contain the same declaration and proof bytes outside their
import directives. The 42 rewritten imports resolved across 45 module
pairs. A physical migration should keep those FM imports. Its acceptance
still requires package and caller builds under the selected pin.
[Tensor decisions](reviews/quantum-libraries.tsv) · [Projection decisions](reviews/projection-obstruction.tsv) · [Mixed engine decisions](reviews/witnessed-difference.tsv)
