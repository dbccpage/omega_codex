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
- **Watch set** is the check file itself, the repository paths it names, the script modules it
  imports, and the forward import closure of every Lean file it watches.
  Changing a theorem that a module imports therefore reaches that module's mutation suite.
- **DAG edge.** A node in `dag/derivation_dag.json` whose `lean_file`, `receipt_json` or
  `python_module` is reached selects that node's `python_checks`.
- `scripts/validate_derivation_dag.py` always runs. It takes under a second.
- **UNWATCHED.** Changed code or data files that no check watches are printed under this
  heading. They are not counted as passing.

This is a selection rule only. A selected check passing is what the check itself states,
nothing more. An unselected check has not been run.

## Images and disk

| Target | Contents | Approx. size over `python:3.12-slim` |
|---|---|---|
| `omega-ci:py` | git, pytest, numpy, the selector | ~60 MB |
| `omega-ci:lean` | `py` + the Lean 4.33.0 release tarball (no elan, no Mathlib) | ~1.2 GB |
| `omega-ci:rust` | `py` + Rust 1.99.0 minimal profile | ~0.6 GB |

Each image is built the first time a change needs it.

The Docker volume `omega-ci-work` holds a clean LF checkout plus the `.lake` and cargo
caches. It borrows git objects from your repository through `git clone --shared`.
The repository itself is mounted read-only.

The volume is needed partly because of line endings. On a Windows checkout with
`core.autocrlf=true`, the files are CRLF, so the SHA-256 receipt checks fail even though
the committed bytes match.
