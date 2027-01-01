# Batch 002

AuthorityEffect: None.

Requested 2027-01-01 with the aim of seeing mathematical structure repeated
across files, in about 30 minutes per 100 files.

## What ran

| Step | Result |
|---|---|
| Select | 100 ready Aleph seeds, 158 files with dependencies (`batch_002_manifest.json`) |
| Build | 157 of 158; `Aleph.Sciences.HappyMincut` is `OVER_2GB` (kernel OOM kill) |
| Export and audit | 10,199 declarations, 972 candidate clusters |
| Replay | **refused**: the engine found 0 of 1,488 candidate pairs bound to the replay environment (`batch_002_receipt.json`) |

The refusal was correct. About 25 seeds and their dependencies (`HilbertWalk`,
`PrimitiveDifference`, `falsification_degenerate_carrier`) declare the same
names in different files, so one environment cannot hold them all, and 206
identities failed to bind. I did not bypass the refusal. The colliding families
and everything importing them (78 files) were set aside, named in
`batch_002b_manifest.json`, and the rest was rerun as **batch 002b**.

## Batch 002b (64 seeds, 80 files)

| Step | Result |
|---|---|
| Build | 80 of 80 |
| Export and audit | 6,576 declarations, 524 clusters, corpus whole |
| Replay bound by the engine | yes (environment bound, no mismatch) |
| Candidates | 965 |
| Checked by Lean | 960 |
| Not checked | 5: `PreGenOp.admit` is a Lean keyword, and the verifier refuses keyword names |
| Confirmed equal | 242 = 163 kernel-definitional + 79 exact-structural |
| Unresolved | 723 (`rfl` failed; not shown different) |
| Time | 1,593 s for build, audit and the engine's first 120 checks, plus the larger replay below |

The engine's replay stopped after 120 candidates (its recovery-call budget ran
out). `finish_replay.py` replayed the other 845 under the same 2 GB cap with a
budget of 400, in the environment the engine had bound; those rows are marked
`replay_mode: standalone`. Only the top 2,000 clusters are replayed; here that is all of them.

Nothing from batch 002b has been applied yet. The next step is the same as for
batch 001: turn confirmed repeated full proofs into references, keeping names.

## Training and test sets

None exists yet. Batches 001 and 002b together give about 180 files, which is
far below the prompt's gate of 5,000 proof records before any training run.
The test sets from PRs 1912 and 1918 are spent.

Proposed split, for the owner to accept or change before any training:

- The unit is a **family**: declarations joined by equal statement text or by a
  pair Lean confirmed equal (this is `F15`, twins leaking across the split).
  A family goes wholly to one side.
- About 10 percent of families go to Test and 10 percent to Dev, chosen by a
  hash of the family's statement with a private seed. Train gets the rest.
- Only declarations from batches with a complete receipt count; rows with an
  unresolved or invalid status are never labels.
- Test contents, family lists and the seed stay private; the repo holds only
  hashes and counts. Test is sealed before the first training run.
- Record types: proof text (the main data), statement-to-duplicate pairs, and
  the before-and-after of each applied edit.
