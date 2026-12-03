# Slice 2 lean4 ownership audit

The input is the Git tree at `37ca8550acf142eed9ef6b0f68d6805dc4382019`.
The audit reads every tracked Lean source under `lean4` and checks its
checkout bytes against the Git blob before scanning. The catalogue includes
ordered imports, named declarations with line spans, the nearest tracked
toolchain pin, the stock parser result, and a separate elaboration status.
It also includes current Lake routes, possible importers, DAG index
references and byte-identical paths.

The latest checkpoint has **689 reviewed paths out of 3,702**, with
3,013 pending. Of the 48 files with exact copies under `fm/lean/math`,
47 have ownership decisions. The outstanding one is the FQCD area-law
module.
[Checkpoint counts and catalogue digest](checkpoints/summary.json)

## Run

Run the audit from a checkout containing these tools and the pinned input
bytes under `lean4` and `fm/lean`. If those sources have moved, copy this
audit directory to the same path in a worktree at the input revision.
The standalone `fm/lean/math` tree can stay outside the checkout. The audit
uses Git tree metadata to match copies there. Python 3.11 or later and the
Lean version pinned by the input revision are sufficient.

```sh
python3 -B governance/lean/math_ownership/audit.py \
  --revision 37ca8550acf142eed9ef6b0f68d6805dc4382019 \
  --out ../omega-math-ownership-slice-2-report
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
[Reviewed decisions](reviews.tsv) · [MUB source map](../../../fm/lean/mub/source_map.tsv)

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

The remaining exact-copy case, `FQCD/StrongCouplingAreaLaw.lean`, contains
real bounds on geometric sums, gauge-theory hypotheses and Wilson–Dirac
matrix constructions across 2,864 lines. The extraction boundaries and
imports still need review.
[FQCD source](../../../lean4/FQCD/StrongCouplingAreaLaw.lean)

## Compare the checkpoint with file moves

Use a Git commit available in the checkout. The comparison verifies the
saved catalogue against its digest and baseline Git tree. It looks up
moved paths in the target's receipt relocation map and checks their Git
blobs. It also reports changed files, new `lean4` paths and unregistered
copies. The review status in each row belongs to the original checkpoint.

```sh
python3 -B governance/lean/math_ownership/compare_moves.py \
  --checkpoint ../omega-math-ownership-slice-2-report \
  --target 83d637b6cc0268af58fe5efe0b4fdd2f242f7ea4
```

At `1d25e0c54c2d` on `main`, all 3,702 original paths and blobs matched.
PR #808 at `83d637b6cc02` moved 103 of them. Each old path has a registered
destination with exactly one copy of its original blob in the target's Lean
tree. The other 3,599 still match at their original paths. The 38 previously
reviewed sources have new destinations. The other 65 comprise 53 computation
and 12 finite-to-continuum sources whose ownership review remains open.
[Verified move map](checkpoints/pr808-moves-83d637b6.json) · [Migration PR](https://github.com/dbccpage/omega_codex/pull/808)

The 17 Diţă sources appear under `fm/lean/math` as `DitaTorus.lean` and
`DitaTorus/` at the PR head. The six active `MUB.*` modules still live
under `fm/lean/mub`. The consolidation plan calls for `fm/lean/math/mub`.
Its folder taxonomy needs to account for the Diţă library's import path
and preserve one physical home for each module.
[MUB source map at the compared revision](https://github.com/dbccpage/omega_codex/blob/83d637b6cc0268af58fe5efe0b4fdd2f242f7ea4/fm/lean/mub/source_map.tsv)
