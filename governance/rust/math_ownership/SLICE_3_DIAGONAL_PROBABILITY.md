# Slice 3: exact probability reuse for diagonal quantum states

GS-003 implemented generic nonnegative/unit-sum checks and a half-L1 distance
inside quantum physics. The caller now constructs the existing
ProbabilitySimplex and calls its total_variation method. Both use the real
BigRational scalar. The math provider source is unchanged; no new probability
carrier or generic forwarding API is added.

The [pre-edit routine](slice3_diagonal_probability_routine.json) was committed
before implementation. The [source-bound receipt](slice3_diagonal_probability_receipt.json)
preserves the source checks and unrun publication state. It remains frozen.
The [local verification](diagonal_probability_local_verification.json) records
eight passing unit methods and five passing port integration methods on the
combined source. The finding is resolved; the physics file remains non_math.

The physics module retains equal-length diagonals of dimension at least two,
the qubit restriction, diagonal-state interpretation and equal-prior Helstrom
success formula. Mismatch/minimum-dimension/qubit refusals still precede scalar
work. Both constructor results are inspected so a negative entry in either
valid-denominator input still takes precedence over a nonunit sum in the other.
Nonunit masses are refused, never silently normalized into a state. Raw zero or
negative denominators now produce InvalidInput through the canonical validator.

Three other original function bodies and the physical formulas are byte-identical.
Five new local unit methods cover exact values, 200-bit denominators, refusal
order, malformed raw fractions and the triangle benchmark. Its closed-form
squared value is 2: the summed edge vector is (1,1) with unit minimum weight.
The local tests call the actual public physics function; their literal values
are bounded test expectations rather than another production distance kernel.

The actual module route is omega_codex_kernels. That package gains one normal
engine_finite_probability dependency and the matching lock entry. Locked offline
metadata resolves 369 packages / 92 workspace members and shows no normal/build
dependency path from the probability crate back to the kernel. GS-003 is not
currently included by the quantum library root; this batch adds no such route.
Folder and module-ownership restructuring remain later work.

CI retains every existing Rust command and selects five new caller unit methods,
three existing provider total-variation unit methods and five GS-003 port methods.
The port target is integration evidence despite its internal module named unit.
These 13 selected executions are all UNRUN at publication. Parsing and metadata
checks do not establish Rust compilation or successful tests.

Discovery and complete ownership artifacts are regenerated at the committed
source revision, with all five census artifacts and raw Git input bytes checked.
Historical receipts, pre-edit routines and mutation metadata remain frozen.
Main's separate scalar-power cleanup from PR #659 is retained. The declaration,
constructor and distance bodies were checked byte-identical before rebinding
the provider's whole-file hash and LF coordinates to that updated source.

Jeremy's 2026-11-28 instruction selects local Rust verification and ignores
exhausted CircleCI credits. All 13 selected methods passed locally, with no
failures or ignored methods, using offline locked Cargo, one job, the retained
shared cache, debug=0 and incremental output disabled. Earlier no-test stops
for build activity and low disk space are retained separately. Pruning removed
only disposable old workspace artifacts; sources and evidence remain intact.
Per-file 85% unit-only coverage, a workspace-wide result and a general
mathematical or physical theorem remain outside this execution evidence.
