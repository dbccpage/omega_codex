# TFQM Lean source migration

The checkpoint pins the source commit and its `lean4` Git tree, and records the
Omega base commit. Each batch takes the next five paths in Git's bytewise
pathname order and appends their mappings to the checkpoint. A match requires
both the Git blob and mode. The runner prefers an exact match at the original
relative path under Omega's `lean4/`, then an exact match elsewhere in `lean4/`,
then any other exact match in Omega. It places the remaining files in
`lean4/tfqm/` at their source-relative paths. This preserves divergent Omega
versions of `ClassicalActionWave.lean`, `PrimitiveDifference.lean` and
`VarietyGraph.lean`. The existing pinned `PrimitiveDifference.lean` in the
TFQM evidence archive supplies that source path.

The mappings retain the original TFQM layout for reconstruction. The imported
sources use TFQM's pinned Lean 4.35.0 and Mathlib. Omega's default Lake package
uses its own pinned Lean 4.33.0. The checkpoint records source custody.
Registering ported theorems and replaying historical receipts remain separate
work. See the [migration guidance](../../atlas/tfqm_migration.md).

## Run or resume

Use an isolated, writable Omega checkout with `origin` pointing to Omega Codex.
Fetch `codex/tfqm-lean-migration` from `origin` and check it out in detached HEAD
to obtain this runner and its reviewer. Then run:

```sh
python3 operations/tfqm_lean_migration/run.py
```

The TFQM clone defaults to `/workspace/theory_of_finite_quantum_mechanics`. Use
`--source` if the pinned source Git objects are in a different checkout. The
runner reads them directly. The worker uses a private Git index for staging,
so interruption during staging leaves the regular index and worktree intact.
The checked-out files stay at the loaded runner revision during processing.
The migration ref and draft PR advance after each batch.

Before committing, the separate reviewer compares the staged tree with its
parent and the pinned source inventory. The worker commits the five mappings
and their additions as one tree, then pushes without force. On restart it
fetches the remote checkpoint, rechecks the last batch and reconciles a
reviewed local commit that may have been interrupted at the push boundary.
The supervising process restarts an interrupted worker or retries transient
remote failures. The first live run uses `--exercise-restart` to interrupt one
batch just before push and another just after push. A terminated cloud
environment requires a replacement task with the published branch and pinned
source available.

## Reconcile

The runner ends with a separate reconciliation against the completed commit.
It can also be invoked directly:

```sh
python3 operations/tfqm_lean_migration/review.py \
  --repo . --source /workspace/theory_of_finite_quantum_mechanics \
  --final "$(git rev-parse origin/codex/tfqm-lean-migration)"
```
