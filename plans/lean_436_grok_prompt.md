# Prompt for Grok — upgrade the Omega Codex Lean estate

You are working in `dbccpage/omega_codex`. Upgrade the maintained Lean estate
to the newest stable Lean release and compatible Mathlib, then reconcile the
DAG, build tooling, and documentation. Work autonomously until the result is
ready for review. Do not merge unless Jeremy explicitly asks.

## Starting terms

On December 5, 2026, the latest stable Lean release was 4.36.0. Refresh that
fact from the official Lean release page before choosing the target, and record
the exact Lean and Mathlib revisions. A release candidate is not the stable
release. At the inspected main revision
`1647e34a334e2b8673676ab123575928bb3f2095`, there were 116 tracked
`lean-toolchain` files and 197,326 tracked Lean files. The maintained
`fm/lean/lean-toolchain` said 4.33.0. Some existing packages already used
4.36.0, while two referenced 4.37.0-rc1. Refresh the inventory against the
actual starting revision before editing.

Read `AGENTS.md`, `CONTRIBUTING.md`, `fm/lean/SourceTaxonomy.md`, the
atlas guide and applicable nested instructions. Preserve unrelated work and
use a suitable isolated checkout. Paper ingestion is paused.

## The requested result

1. Inventory every tracked Lean source, toolchain file, Lake package and
   manifest, CI job, build script, toolchain pin, and DAG or Atlas reference
   to a Lean version or proof receipt. Record the current owner and role of
   every package and the dependency graph between packages. Distinguish active
   maintained sources, imported upstream snapshots, frozen evidence, generated
   files and experiments. Include files that already use a newer release.
2. Upgrade all maintained packages and their compatible dependencies to the
   selected stable release. Resolve actual elaboration failures without
   weakening statements, inserting `sorry`, adding axioms, or silently
   changing proof scope. Update manifests from their package managers and
   update build and CI entry points. Keep independent packages reproducible.
3. Preserve byte-pinned historical source editions and original receipts.
   Reconstruct maintained counterparts where those sources are needed, with
   explicit revision and file mappings. Do not rewrite an old receipt to
   claim that an old check ran under a new toolchain. Reconcile each historical
   version reference in a machine-readable register that identifies whether it
   is current, historical, an unresolved migration, or a stale active reference.
4. Update active DAG artifacts, evidence links, statement hashes where the
   exact statement genuinely changed, Atlas records and educational references.
   Keep claim IDs and historical meaning intact. Record changed theorem
   statements and their dependencies explicitly, with counterexamples and
   remaining obligations on the relevant claim cards. Never promote a result
   simply because it compiles.
5. Run focused builds and axiom audits for each changed package, followed by
   the relevant repository gates. Compare the old and new theorem statements,
   axioms and receipts. Report exact commands, commits, toolchains, failures,
   skips and build durations. Inventory every file so that completion is
   measurable. A package that cannot be built remains explicitly open.

## Build and disk discipline

Before Lake or Cargo, check for active builds across worktrees and reuse
matching results and caches. Run at most one heavy local build at a time.
Avoid cloning Mathlib or rebuilding a large imported project per package.
Select shared compatible caches and schedule dependency order. Report projected
disk use and retain enough free space for the machine to operate. Do not delete
active caches, other agents' work, pinned evidence or source files. Treat
frozen contest projects as preserved editions, and state their compatibility
status rather than changing their recorded proof history.

## Deliverables

Provide a versioned migration register with counts and exact paths, a
reviewable set of changes, verification receipts, and a concise report of
completed and open work. Commit and push only changes belonging to this
upgrade and open a PR if the environment permits. The report must identify
every exception and distinguish installed toolchains, source compilation,
theorem verification and DAG synchronization.
