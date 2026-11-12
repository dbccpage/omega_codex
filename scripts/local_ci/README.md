# Local CI

Runs the repository's checks on this machine in Linux containers. It uses no GitHub Actions
minutes and never talks to Actions.

By default only the checks a change reaches are run, and each one says why it was selected.
A full sweep happens only with `-All`.

```powershell
scripts/local_ci/run.ps1 -PlanOnly   # what would run and why; runs nothing
scripts/local_ci/run.ps1             # HEAD vs origin/main, affected checks only
scripts/local_ci/run.ps1 -Ref BRANCH # another branch, without checking it out
scripts/local_ci/run.ps1 -All        # every check
scripts/local_ci/run.ps1 -DiskReport # image and volume sizes
```

## Selection rule

A check is selected when its **watch set** meets the change's **reach**.

- **Reach** is the changed files plus every Lean file that transitively imports a changed Lean file.
- **Watch set** is the transitive closure, starting from the check file, of four kinds of dependency:
  - Python imports: absolute, relative, package `__init__` chains, and `from pkg import submodule`.
  - Repository paths the code builds from string literals or `ROOT / "a" / "b.py"` chains,
    including module-level names bound to such paths. This catches `importlib`, `runpy` and
    `subprocess` targets, and `research/` is included. A named subdirectory watches everything
    under it. Top-level and import-root directories are treated as bases for building paths,
    not as dependencies.
  - Lean imports of watched Lean files, read by `check_primitive_difference.lean_imported_modules`.
    That covers every import form (`public`, `meta`, `all`, several modules on one line).
  - Entries in `declared_deps.json`, for dependencies no static reading can recover.
- **DAG edge.** A node in `dag/derivation_dag.json` whose `lean_file`, `receipt_json` or
  `python_module` is reached selects that node's `python_checks`.
- A check is a Lean item only if its code actually reads `OMEGA_TEST_LEAN_MUTATIONS` or
  `OMEGA_REQUIRE_LEAN_ARTIFACTS`, or launches `lake` or `lean`. A mention inside a string literal
  does not count.
- `scripts/validate_derivation_dag.py` always runs. It takes under a second.

## Verdicts

`RESULT` is one of three verdicts:

| Verdict | Meaning | Exit code |
|---|---|---|
| `PASS` | Every planned check ran and passed, no test was skipped, and every changed code or data file is watched | 0 |
| `FAIL` | A check failed or timed out, or could not run because `lake build` failed | 1 |
| `INCOMPLETE` | Everything that ran passed, but something is missing: an unwatched change, a skipped test, or a planned check with no result | 2 |

`-Waive GLOB` accepts named unwatched paths, and `-AllowSkip CHECK` accepts skips for a named
check. Both are printed in the run output.

Lean items run with `OMEGA_REQUIRE_LEAN_ARTIFACTS=1`, the same strictness as the hosted Lean job.
Rust runs `cargo test` twice, once in debug and once with `--release`.

This is a selection rule only. A selected check passing is what the check itself states,
nothing more. An unselected check has not been run.

## Isolation and resources

- Only one run at a time. `run.ps1` holds an exclusive lock on a host file, and the container
  holds a lock on the work volume. A second run is refused, never interleaved.
- Each run writes its plan and results to its own directory, `%TEMP%\omega-ci-out\<run id>`.
  The plan, the results and the checkout must all name the same commit.
- `/src` is the repository's common git directory, so runs work from linked worktrees too.
- Each container is limited by `-Cpus` (default 4, applied with `--cpuset-cpus` so that `lake`
  starts only that many jobs) and by `-Memory` (default `3g`, no swap).
- A run refuses to start when C: has less than `-MinFreeGB` free (default 3).

## Images and disk

| Target | Contents | Measured size |
|---|---|---|
| `omega-ci:py` | `python:3.12-slim` (pinned by digest) plus git, the pinned pytest and numpy, and the selector | 448 MB |
| `omega-ci:lean` | `py` plus the pinned Lean 4.33.0 tarball, without `Lean`/`Std` libraries, static libs and `.ilean` files (this repo imports only `Init`) | not yet built; the untrimmed release gave 4.3 GB |
| `omega-ci:rust` | `py` plus Rust 1.99.0, minimal profile | not yet built |

Each image is built the first time a change needs it.

The Docker volume `omega-ci-work` holds a clean LF checkout plus the `.lake` and cargo
caches. It borrows git objects from your repository through `git clone --shared`.
The repository itself is mounted read-only.

The volume is needed partly because of line endings. On a Windows checkout with
`core.autocrlf=true`, the files are CRLF, so the SHA-256 receipt checks fail even though
the committed bytes match.
