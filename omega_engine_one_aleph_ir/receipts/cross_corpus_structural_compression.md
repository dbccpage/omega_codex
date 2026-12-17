# Cross-corpus structural compression

AuthorityEffect: None. Revision under test:
`1cf5bafb2f8f5910885ec362880c7edfb8edf11e`. Pinned toolchain
`leanprover/lean4:v4.33.0`. Checked Lean binary:
`leanprover--lean4---v4.33.0`, commit `d8b18978322d`. No Mathlib fetch,
no default Lake target, and no edit of `fm/lean` mathematical sources.
The historical scan note is unchanged.

## A. Inventory

Before, the scanner flattened quoted dotted names and counted a unique
path suffix as a hit. Replaying stored `.lean` rows through that key:

| Tree | Files | Resolved edges | Other edges |
| --- | ---: | ---: | ---: |
| `fm/lean/Aleph` | 943 (881 Lean) | 84 | 1350 |
| `fm/lean/Math/AlgebraicTopology` | 637 | 6 | 2027 |

After, identity is the path components from `--module-root`. A quoted
dotted component stays one component. An import is resolved only when
that identity has one discovered path and the path is a `.lean` file.
A second path, including a non-`.lean` sibling, is ambiguous. External,
missing, and unsupported imports stay unresolved. A unique path suffix
is not a hit. `closure_certificate` is empty unless `closure_status`
is `complete`. Imports parsed from a non-`.lean` file are unsupported,
and that file cannot be certified.

| Tree | Root | Resolved | External | Missing | Ambiguous | Unsupported | Full |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Aleph | `fm/lean` | 1066 | 368 | 0 | 0 | 41 | 523 |
| AlgebraicTopology | `fm/lean/Math` | 1099 | 934 | 0 | 0 | 0 | 4 |

The Full column counts complete closure certificates.

Duplicate structured identities: 0 in both scans. The four complete
AlgebraicTopology files are `CoboundaryHolonomy.lean`,
`DegreeSeparation.lean`, `FiniteCochain.lean`, and `Proposal.lean`.
The Aleph-only certificate for `LastLiteralReportReadout` stays empty:
`InformationTheory.RelativeCompression` is owned by Lake `srcDir =
"Math"`, not by `fm/lean`.

Classification: MEASURED.

## B. Last-literal closure

The 23 mathlib-free files were copied to a temp tree and elaborated in
dependency order with the 4.33.0 binary. Every file exited 0. Oleans
were written only under that temp tree.

`lean --run omega_engine_one_aleph_ir/lean/ExportIR.lean` with the same binary read
those 23 oleans and exited 0. It emitted 1532 records: 606 definitions,
844 theorems, 38 constructors, 22 recursors, 22 inductives. Every
record has a `type_tree`. 606 have a `body_tree`. The `module` field
is the olean path stem. ExportIR's own header says it was checked
under 4.35.0; this run did not switch toolchains.

`aleph_ir.detect --mode all` exited 0. Counts: 315 candidate pairs, 0
omitted, `incomplete` false, 91 type buckets, 1651 subterm pairs, 77
law hits. Law hits: `reconstruction` 48, `certificate_validation` 14,
`classification` 12, `readout_preservation` 3. Confidence on every hit
is `syntactic-lead`.

`aleph_ir.verify` generated 315 `rfl` attempts and exited 1. The trial
log attributes definitional failure to 54 lines. The clean recompile
of the other 261 attempts aborted, so the verifier wrote no classified
receipt. Pairs that share a type bucket and are not definitionally
equal include `Aleph.FiniteReport.IR.agreeExceptTwo` with
`Compression.ind`, and `Aleph.BooleanDifference.S2` with `PrimDiff.S2`.

The reference word is `([1, 0, 1], [9, 7])`. `reference_sweep.py`
reported 7381 inputs, 1765 consistent, 5616 conflicting, 0 property
failures, and 7 mutations distinct from the reference. The exact
checker classifies all seven as distinct:

| Candidate | Failing properties |
| --- | --- |
| `([0, 1, 0], [7, 9])` | none; still distinct; decodes |
| `([1, 0, 1], [7, 9])` | decode |
| `([1, 0, 1], [9, 7, 42])` | slots |
| `([2, 0, 2], [9, 42, 7])` | slots |
| `([2, 0, 2], [9, 7])` | decode, bounds, slots |
| `([1, 0], [9, 7])` | length, decode |
| `([1, 0, 1, 0], [9, 7])` | length, decode |

Classification: elaboration and export MEASURED. Law hits and candidate
pairs are syntactic leads, MEASURED. Replay classification OPEN. The
seven words are FINITELY CHECKED.

## C. Finite triangle

`FiniteCochain.d0` sends `(v0, v1, v2)` to `(v1 - v0, v2 - v1, v0 -
v2)`. `d1` is the sum of the three edges. On this triangle,
`non_trivial_circulation_not_coboundary` says `⟨1, 1, 1⟩` is not a
coboundary, and `triangle_cocycle_is_coboundary` rebuilds a potential
from any cocycle. Elaborated with Lean 4.33.0. Those theorems depend
on `propext` and `Quot.sound`.

`omega_engine_one_aleph_ir/lean/FiniteLiftObstruction.lean` restates the same
integers without importing Mathlib. `edgeOf (localLift 1) = 1` depends
on no axioms. `¬ ∃ v0 v1 v2, reproduces v0 v1 v2 1 1 1` depends on
`propext` and `Quot.sound`. `reproduces 0 1 2 1 1 (-2)` has the same
axioms. The residuals `3` and `0` depend on no axioms.

`omega_engine_one_aleph_ir/bridge/finite_lift_obstruction.py` recomputes the same
integers. Each edge of `(1, 1, 1)` has a one-edge potential `(0, edge)`.
No one triple reproduces all three. The residual is 3. The cocycle
`(1, 1, -2)` lifts to `(0, 1, 2)`.

Classification: the Lean statements are PROVED for this triangle. The
Python integers are FINITELY CHECKED.

## D. What is shared

Sources:

- Last literal: `canonical` in `omega_engine_one_aleph_ir/llr/reference_sweep.py`.
- Triangle: `FiniteCochain` and `FiniteLiftObstruction.lean`.
- Cycle form: `Aleph.CyclePeriod.d0`, `period`, and `IsExact` in
  `fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean`.
- Anchored form: `Aleph.AnchoredCycle.anchored` for `n = 2`.
- Projection bridge: `ProjectionObstruction.AlephBridge`. It was read
  and not elaborated in this run.
- Fiber: `aleph_ir.lift_forget.fiber_of_report`.

Translation that was checked. Number the FiniteCochain edges
`(e01, e12, e20)`. `CyclePeriod.d0` on vertices `(v0, v1, v2)` is the
same triple, and `period` is `d1`. For a zero residual,
`anchored (e01, e12) = (-(e01 + e12), e01, e12)`. That tuple equals
`d0(0, e01, e01 + e12)` after one left rotation. The checker accepts
`(1, 1, -2)` under that rotation and rejects the unrotated identity:
the potential order is `(1, 1, -2)` and the anchored order is
`(-2, 1, 1)`.

Preserved on this triangle: a global integer potential exists exactly
when the three edges sum to zero.

Erased by the other presentations: a last-literal word does not store
the residual; `canonical([1, 1, 1])` is not `3`. A singleton fiber of
the identity at `1` is not a global potential. `lift_decision(None)`
does not perform a lift. `AlephBridge.l1_counterexamples_agree` is
about `l2`-squared not being a scalar multiple of `l1`.
`certifyGluing` sets `localGreen` to `true` for every cochain, so that
flag does not record a chosen local potential.

Classification: the integer translation is FINITELY CHECKED. No
equivalence of the three corpora is claimed. The bridge theorem was
not replayed.

## E. Names in the bounded files

Present in source, not re-elaborated here except where section C says
so: `occasion_obstruction`, `subsingleton_source_no_obstruction`,
`obstruction_under_irrefl`, `check_exact`, `llrCheck_exact`,
`boundLLRCheck_exact`, `localGreenGlobalRed_pair_obstruction`,
`fromSetoid_exact_descends`, `forget_reconstruct_zeroRel`.
`partition_append_obstruction` sits outside the 23-file closure.
`lift_forget` performs a lift only from a compelling witness and
permits a forget only when no distinguishing word is found. That
derivation was exercised on two calls in the checker.

On this one triangle, `isCocycle` and `isCoboundary` have the same
extension. The two definitions remain. The coincidence does not
transfer to another complex. Transport and gluing were not given a
checked elimination.

Classification: the triangle coincidence is PROVED for that carrier.
The name list is SOURCE-PRESENT. A general elimination is OPEN.

## Compression

Syntactic, MEASURED. Quoted module identity resolves 1066 Aleph import
edges and 1099 AlgebraicTopology import edges, with 0 duplicate
identities. The 23-file export has 1532 normalized declaration trees
and 315 type-bucket pairs.

Structural, not shown. 368 Aleph import edges and 934
AlgebraicTopology import edges stay outside the scanned tree. Detect's
pairs are syntactic leads. The replay that was attempted did not
promote any of them, and the logged `rfl` failures separate shared
type syntax from definitional equality. No Mathlib module was
rewritten as an Aleph module.

## Smallest checked obstruction

On the three-edge integer cycle, every edge of `(1, 1, 1)` has a local
potential and no single vertex potential reproduces all three edges.
The residual is 3.

Next experiment: elaborate one Lean file, still with 4.33.0 and no
Mathlib fetch, that imports only `FiniteCochain` and
`Aleph.«0.4.0.0.0.CyclePeriod»` and proves the left-rotation
translation. Separately, rerun `aleph_ir.verify` on batches small
enough that every `rfl` error is attributed, and keep the temp work
directory. Neither step is a corpus build.
