# EPIC000 A4 — Freeze record (Step 0)

Written before any scored candidate generation. Anything that changes
after this record is a freeze amendment, recorded here with its reason,
before re-scoring.

**AuthorityEffect:** None.

## Base

- Repository: `dbccpage/omega_codex`
- Base (live `main` at start, re-pinned): `fe96de3bbd865d64431e8ad3a8d29ec6a3d49825`
  ("atlas consolidation 6 (#1739)"). A1 (#1716) and A2 (#1719) are
  ancestors. Open PRs at start: none.
- Branch: `arlo/epic000-a4-held-out`
- Toolchains: Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`),
  cargo/rustc 1.85.0, Python 3.12.3.

## Step 1 — A3 replay gate (run before candidate generation)

Command (from the repository root, after
`cargo build --locked --manifest-path src/alephir/Cargo.toml --bin aleph-ir`):

```sh
(cd omega_engine/alephir && python -m aleph_ir.entrypoints.wdp_reasoning --negative-control)
```

Result at the base above: **exit 0** — 5 receipts, 503 declarations
indexed, per-module exported = inserted (73 / 158 / 73 / 158 / 41),
8,228 dependency edges inserted, negative control
`verification_failed_as_required: true` (2 rows deleted), all steps
(lake_build, a1_controls, export) exit 0, wall 1m42.5s. The gate
passed, so A4 proceeded. Full summary: `A4-evidence.json` (`a3_gate`).

## Frozen input

- File: `A4-input.json` in this directory — one UTF-8 line, final LF,
  269 bytes.
- SHA-256 (verified in the run and re-verified for this record):
  `9de57b2dc5f5c6de17f3c0d37d59466276f90b96aa70b91f28902b0a10e8168c`
- The reviewer holds the frozen reference answers; their commitment is
  reference-file SHA-256
  `545f85065dc6df11fb5a2d0c77474e47af3b797514f20d13fa98b4b27557aad4`.
  The reference was never available to this implementation and is not
  used for construction or tuning. This PR does not claim agreement
  with it.

## Frozen encoding (Step 2)

Per case (A removes no edges; B removes the undirected edge [2,5]):

- Graph: vertices 0–14; undirected edges = the input edges minus the
  case's removals.
- Theory, in the actual `FiniteTheory` format of both
  `ExecutableReasoning` implementations: atoms `"v0"` … `"v14"` (atom
  *i* is vertex *i*), facts = seeds `[1, 6, 12]` in that order, and one
  Horn rule `[u, v] → w` per unordered pair `u < v` of distinct
  neighbours of `w` in the case graph. Rules sorted by `(w, u, v)`.
  Goal atom 13.
- Coverage: the generator mechanically checks that the rule set is
  exactly the set of neighbour pairs of the case graph — every pair
  yields exactly one rule and there are no others — and reports the
  counts per case (expected from the input alone: case A 26 edges /
  69 rules; case B 25 edges / 64 rules).
- Semantics: derivability of atom 13 in the finite Horn checker holds
  iff 13 belongs to every seed-containing, threshold-2-closed subset
  (least-closure argument; Horn derivation is well-founded, so cycles
  cannot justify themselves). Derivable ⇒ answer YES with a proof
  certificate. Not derivable ⇒ answer NO with a countermodel
  certificate whose values are true exactly on the least closure.
- The exact theory and goal stay fixed when each submitted certificate
  is checked; mutations change only the certificate's embedded fields.

## Frozen generation procedure (Step 3, discovery)

Mechanical, implemented in `generate_a4.py`:

1. Forward chaining: seed steps first (facts in order, rule `none`),
   then repeated passes over the rules in sorted order; a rule fires
   when both premises are already known and its conclusion is not,
   appending a step whose premise references are the positions of the
   premise atoms in the running known list at that moment.
2. If the goal is in the least closure, the certificate is the proof
   whose steps are exactly that derivation (the procedure must end
   with the goal as the last derived atom; if it did not, generation
   would be reported as failed rather than adjusted by hand).
3. If the goal is not in the least closure, the certificate is the
   countermodel with values true exactly on the least closure.
4. Cross-check (labelled recomputation, not the reference): exhaustive
   enumeration of all 32,768 vertex subsets per case confirms whether
   every seed-containing closed subset contains the goal; it must
   agree with the forward-chaining outcome or the run fails.

No hand-built or hand-adjusted witnesses are permitted. Any manual
step actually taken is disclosed in `A4-evidence.json` and the PR.

Disclosure, recorded at freeze time: before this record was written,
the implementer ran the same forward-chaining and enumeration in an
exploratory shell session to confirm the encoding is representable, so
the implementer had seen the expected outcomes (case A derivable,
case B not) before freezing. The encoding, budget and commands were
fixed by the commission and this record independently of those
outcomes; the scored certificates are produced only by the committed
generator, after this freeze. Also recorded: the first write of
`A4-input.json` used non-frozen spacing, failed the SHA-256 check, and
was rewritten byte-exact and re-verified before any scoring.

## Frozen budget

Per arm, per case: wall time ≤ 900 s, peak memory ≤ 4 GiB.
Generation (both cases together): wall ≤ 300 s, peak ≤ 4 GiB.
A run that exceeds its budget is scored a timeout for that arm/case
and stays in the denominator.

## Frozen commands (Step 4, checking)

Arm 1 — bare WDP (the WDP checker directly on the WDP certificates):

```sh
(cd fm/lean && lake build @Eschaton/AlephIR)          # builds AlephIR.A4Cases
(cd fm/lean && lake env lean ../../omega_engine/alephir/a4/work/arm1_wdp.lean)
```

`arm1_wdp.lean` is generated by `run_a4.py` into its work directory
from the committed certificates; it contains only WDP-checker verdicts
(`by decide` examples: both cases' certificates and the WDP side of
every mutation).

Arm 2 — integrated AlephIR (A1 bridge + Aleph checker + A3 path):

```sh
(cd fm/lean && lake env lean ../../omega_engine/alephir/a4/work/arm2_aleph.lean)
(cd omega_engine/alephir && python a4/run_a4.py)      # full scored run, incl. the A3 path below
```

`arm2_aleph.lean` likewise contains only Aleph-checker verdicts on the
translated certificates, the bridge side of every mutation, and the
two soundness applications. The A3 path inside `run_a4.py` exports the
five A3 modules plus `AlephIR.A4Cases` with
`ExportIR --pairs --include-proofs`, ingests into a fresh SQLite
database through the Rust `aleph-ir` binary, reconciles exported vs
inserted per module, and queries:

- the A3 bridge requirements (`AlephIR.WdpReasoning` REQUIRED_EDGES,
  reusing the merged A3 verifier), and
- the case edges required by construction:
  `AlephIR.A4Cases.caseA_derivable → AlephIR.WdpReasoning.proof_sound`
  and `AlephIR.A4Cases.caseB_not_derivable → AlephIR.WdpReasoning.countermodel_sound`.

A required declaration or edge that is absent, ambiguous, stale,
truncated or bound to a different compiler fails the run.
Negative control: copy the fresh database, delete the
`caseA_derivable → proof_sound` dependency rows from the copy, and
require the case-edge verification to refuse the copy.

Both arms together, plus the compiled case results:

```sh
(cd fm/lean && lake env lean ../../omega_engine/alephir/tests/A4CaseChecks.lean)
```

## Frozen mutation battery (Step 5)

Against the original requests (theory and goal fixed), per case,
rejected by both checkers and through the bridge:

- proof (case A): wrong embedded goal; changed embedded theory (seed
  fact 12 removed from the embedded theory's facts); corrupted step
  (premise references of the step deriving 7 swapped).
- countermodel (case B): wrong embedded goal; changed embedded theory
  (same seed change); value at closure vertex 2 flipped to false.

## Scoring (Step 6)

For each case in each arm: outcome (accepted proof / accepted
countermodel / refusal / timeout), wall time, peak memory, manual
steps — recorded in `A4-evidence.json`. Both cases stay in every
denominator. One graph, two cases is the whole sample; no parity or
generality claim is made.

## Freeze amendments

None at freeze time. Two implementation repairs during the run are
recorded here for completeness; neither changed the input, the
encoding, the budget, or the commands:

1. The generated module's first build failed because the
   `proof_sound` / `countermodel_sound` applications left the
   certificate implicit argument as a metavariable in the `by decide`
   goal. The generator now passes `(T := …) (goal := …) (p := …)` /
   `(m := …)` named arguments (the same form the A1 checks file
   uses), and the module was regenerated; regeneration is
   byte-identical from then on.
2. `run_a4.py` preserves a pre-existing `a3_gate` section when it
   rewrites `A4-evidence.json`, so the Step 1 gate summary recorded
   at the base stays attached to the evidence file.

## Review replay after the freeze

The original evidence above remains historical. Run the following from
the repository root after building the Rust binary. The replay writes
fresh evidence without copying an old A3 gate into a new run.

```sh
(cd omega_engine/alephir && python a4/run_a4.py --evidence /tmp/A4-replay.json)
```

The runner generates four files named `arm_{wdp,aleph}_case{A,B}.lean`.
Use a fresh `--work-dir` to retain them. Each elaborates identical generated
data. Bare WDP imports only its own executable checker. The integrated
arm imports the bridge. Neither imports compiled answers. The original
timings used a common import of the full case module and are not directly
comparable with these timings.

Checker timings include Lean startup, data elaboration and mutations.
The shared six-module export, ingestion and queries have a separate wall
time and are run once for both cases. Checker budgets use elapsed time
and peak child RSS, with memory scored after execution. Generation uses
elapsed time and peak Python allocations. These are not aggregate memory
measurements of the whole pipeline. The audit now requires all five
bridge results and all six case results, allowing only propext and Quot.sound.
