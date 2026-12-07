# `tests/e2e_rust_architecture`

> **AuthorityEffect:** None. Executable verification lives in the Python modules and tests in this package.

Opaque-box 4-tier E2E verification suite for the `code/rust` 8-tier class-based inheritance architecture and MUB consolidation (`TEST_INFRA.md`).

## Package Contents

- `harness.py` — Pure Python 3.12 stdlib analyzers (`parse_workspace_cargo`, `classify_tier`, `validate_tier_dag`, fast lexical `mask_rust_source`, `scan_canonical_primitive_duplicates`, `scan_mub_containment`, `scan_n6_cover_guards`, `scan_twin_crates_and_misplaced_domains`, `scan_encoding_and_naming`, `parse_and_validate_directory_moves`, `verify_governance_records`, `verify_consumer_paths`, `compute_tree_manifest`, `verify_preservation_baseline`, `run_cargo_metadata`, `run_cargo_cmd`).
- `fixtures.py` — Offline-compilable zero-external-dep synthetic 8-tier workspace builder (`build_clean_target_repo`) and F01–F13 fault injectors (`inject_f01_*` .. `inject_f12_*`).
- `run_e2e.py` — Canonical CLI runner supporting `--mode {self-test,fixture,live}`, `--tier {1,2,3,4,all}`, `--feature F01..F13`, `--json-report PATH`, and `-v`.
- `test_harness_self_check.py` — 27 deterministic falsifying self-checks.

## Quick Commands

```bash
# Self-test mode (runs self-checks, landed fixture tiers, live fast preservation & diagnostic)
PYTHONDONTWRITEBYTECODE=1 /opt/pyenv/shims/python3 -B tests/e2e_rust_architecture/run_e2e.py --mode self-test -v

# Fixture mode
PYTHONDONTWRITEBYTECODE=1 /opt/pyenv/shims/python3 -B tests/e2e_rust_architecture/run_e2e.py --mode fixture --tier all -v

# Live mode (strict target checks against repo)
PYTHONDONTWRITEBYTECODE=1 /opt/pyenv/shims/python3 -B tests/e2e_rust_architecture/run_e2e.py --mode live --tier all -v

# Pytest (never emit repo-root .pytest_cache or __pycache__)
PYTHONDONTWRITEBYTECODE=1 /opt/pipx/bin/pytest -p no:cacheprovider -c tests/e2e_rust_architecture/pyproject.toml tests/e2e_rust_architecture/test_harness_self_check.py -v

# Unittest discovery
PYTHONDONTWRITEBYTECODE=1 /opt/pyenv/shims/python3 -B -m unittest discover -s tests/e2e_rust_architecture -v

# Ruff lint checks (configured and isolated, zero .ruff_cache creation; use --no-cache or RUFF_NO_CACHE=true)
/opt/pipx/bin/ruff check --no-cache --no-fix tests/e2e_rust_architecture
/opt/pipx/bin/ruff check --no-cache --isolated --no-fix tests/e2e_rust_architecture
```

*(Only direct script `run_e2e.py` is cache-free without `-B`; `-m tests.e2e_rust_architecture.run_e2e`, `unittest`, `pytest`, and external imports MUST pass `PYTHONDONTWRITEBYTECODE=1` + `-B` so CPython does not pre-compile `__init__.cpython-312.pyc`.)*

## Authoring Guide for Milestones `E2E-M2`..`E2E-M4`

1. Set `sys.dont_write_bytecode = True` before local imports (`if __package__: from . import fixtures, harness` / `else: import fixtures; import harness`) at module top so tests import cleanly under both `unittest` and `pytest` without writing submodule bytecode.
2. Use `with harness.target_repo_context() as repo_root:` in Tier 1, Tier 3, and Tier 4 tests so `--mode live` enforces strict target invariants on the real repository while `--mode fixture` validates against `fixtures.build_clean_target_repo()`.
3. In Tier 2 (`test_tier2_*.py`), build isolated `tempfile.TemporaryDirectory()` fixtures with `fixtures.build_clean_target_repo(tmp, generate_lockfile=...)` and apply `fixtures.inject_fNN_*` mutators; never mutate the real repository.
4. Follow the deterministic method prefixes: `test_t1_fNN_*`, `test_t2_fNN_*`, `test_t3_pairNN_*`, `test_t4_sNN_*`.
5. Use only Python 3.12 stdlib modules and keep files UTF-8 without BOM, LF endings, and Ruff-clean (`/opt/pipx/bin/ruff check --no-cache --no-fix tests/e2e_rust_architecture` and `/opt/pipx/bin/ruff check --no-cache --isolated --no-fix tests/e2e_rust_architecture`).
