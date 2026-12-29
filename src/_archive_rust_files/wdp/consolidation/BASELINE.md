# wdp consolidation — Slice 3 baseline build/test

`AuthorityEffect: None`. No push. Governance `build.rs` not edited.
Date: 2026-12-13 (America/New_York).

## Verdict

- **Full crate: does not build in the mirror, as expected.** `cargo check
  --offline` and `cargo test --offline` both exit **101** at manifest
  loading, before any compilation, before `build.rs`/governance runs, and
  before registry resolution. Cargo stops at the first missing sibling it
  tries (`engine_category_theory`); that is not the only missing one — all
  24 unique sibling paths are absent (table below).
- **Standalone subset: builds and passes.** `ddc/tape_rules.rs` (std-only by
  design) passes 8/8 tests via single-file `rustc --test`. A systematic
  std-only candidate scan found 151 further files (all in
  `tests/derivation_controls/`) that compile and pass single-file, 276 tests.
  Combined: **152 files, 284 tests passing standalone**. This is evidence
  about those files only, not about the `engine_wdp` crate as a whole.
- **Fetching siblings file-by-file via the GitHub API is not economical;
  a single sparse clone / tarball of `code/rust/` at the pinned commit is.**
  Even then, a purely offline build is impossible with the current cargo
  cache (4 direct registry crates missing, plus unknown transitives), so one
  online registry fetch or `cargo vendor` step is also required. Detail in
  "Feasibility" below.

## Setup

Mirror source: `~/workspace/wdp_consolidation/src/code/rust/wdp/`
(package `engine_wdp` v0.1.0, edition 2021, `[lib] path = "lib.rs"`,
pinned upstream commit `5e0eb8dc0bb26700af80554e3945a2ec8710c1ee` per
`INVENTORY.md`).

Copy made preserving repo layout so `../` sibling paths resolve to where
siblings would live:

```
mkdir -p ~/workspace/wdp_consolidation/build_baseline/code/rust
cp -a ~/workspace/wdp_consolidation/src/code/rust/wdp \
      ~/workspace/wdp_consolidation/build_baseline/code/rust/wdp
# cp exit 1: "failed to preserve ownership" per directory (root-owned mirror);
# content unaffected, verified:
diff -qr src/code/rust/wdp build_baseline/code/rust/wdp   # exit 0, identical
find build_baseline/code/rust/wdp -type f | wc -l         # 422
sha256sum build.rs  # 1de89c670397df868c84f607922b9c4767b66a376c48f251070f117eb862fd13
                    # identical in src/ and build_baseline/ (not edited)
sha256sum Cargo.toml # 53fe8afeda2aac1ddc9e74513bf73df43216bbac839d02fb476241951f6163a6
```

No `rust-toolchain`/`rust-toolchain.toml` and no `Cargo.lock` in the wdp
mirror. No `Cargo.lock` or `target/` was created by the attempts below.

## Toolchain (verbatim)

```
$ ~/.cargo/bin/cargo --version
cargo 1.85.0 (d73d2caf9 2024-12-31)          # exit 0
$ ~/.cargo/bin/rustc --version
rustc 1.85.0 (4d91de4e4 2025-02-17)          # exit 0
$ rustup toolchain list                      # rustup not on PATH: exit 127
$ ~/.cargo/bin/rustup toolchain list         # exit 0
1.85.0-x86_64-unknown-linux-gnu (active, default)
1.90.0-x86_64-unknown-linux-gnu
```

All builds below used the default 1.85.0 toolchain via `~/.cargo/bin/`.
(1.90.0 is also installed; not used — baseline is 1.85.0 as tasked.
Edition 2021 is fine for both.)

## Cargo attempts (verbatim summary)

Working directory for all three:
`~/workspace/wdp_consolidation/build_baseline/code/rust/wdp`

```
$ ~/.cargo/bin/cargo check --offline
error: failed to get `engine_category_theory` as a dependency of package `engine_wdp v0.1.0 (/home/hatch/workspace/wdp_consolidation/build_baseline/code/rust/wdp)`

Caused by:
  failed to load source for dependency `engine_category_theory`

Caused by:
  Unable to update /home/hatch/workspace/wdp_consolidation/build_baseline/code/rust/math/category_theory

Caused by:
  failed to read `/home/hatch/workspace/wdp_consolidation/build_baseline/code/rust/math/category_theory/Cargo.toml`

Caused by:
  No such file or directory (os error 2)
EXIT:101
```

```
$ ~/.cargo/bin/cargo test --offline        # identical error text
EXIT:101
$ ~/.cargo/bin/cargo test --offline --lib  # identical error text
EXIT:101
```

Fence: because manifest loading fails first, these runs establish nothing
about wdp source correctness, the governance hook, workspace lints, or
registry resolvability. They establish exactly one thing: the crate cannot
be checked/tested without its sibling tree.

## Missing sibling path dependencies (exactly)

From `wdp/Cargo.toml`: **22 normal path deps + 1 build-dep (`governance`)
+ dev-deps (`engine_homology` again, `engine_majorana`) = 25 entries,
24 unique paths, all absent** under `build_baseline/code/rust/`
(each verified `exists=False`).

| section | dependency name | package= | path (relative to `wdp/`) | repo path |
|---|---|---|---|---|
| dependencies | engine_wire_primitives | — | `../core/wire_primitives` | `code/rust/core/wire_primitives` |
| dependencies | engine_policy | — | `../core/policy` | `code/rust/core/policy` |
| dependencies | engine_types | — | `../core/types` | `code/rust/core/types` |
| dependencies | engine_certifiers | — | `../core/certifiers` | `code/rust/core/certifiers` |
| dependencies | engine_epk | `lggr_evaluation` | `../lggr/evaluation` | `code/rust/lggr/evaluation` |
| dependencies | lggr_derivations | — | `../lggr` | `code/rust/lggr` |
| dependencies | engine_measurement | — | `../core/measurement` | `code/rust/core/measurement` |
| dependencies | engine_homotopy_type_theory | — | `../math/homotopy_type_theory` | `code/rust/math/homotopy_type_theory` |
| dependencies | engine_functional | — | `../functional` | `code/rust/functional` |
| dependencies | engine_homology | — | `../math/homology` | `code/rust/math/homology` |
| dependencies | linear_algebra | — | `../math/linear_algebra` | `code/rust/math/linear_algebra` |
| dependencies | engine_holonomy | — | `../math/holonomy` | `code/rust/math/holonomy` |
| dependencies | engine_kernel | — | `../core/kernel` | `code/rust/core/kernel` |
| dependencies | engine_combinatorics | — | `../math/combinatorics` | `code/rust/math/combinatorics` |
| dependencies | engine_quantum_physics | — | `../sciences/physics/quantum_physics` | `code/rust/sciences/physics/quantum_physics` |
| dependencies | engine_finite_probability | — | `../math/finite_probability` | `code/rust/math/finite_probability` |
| dependencies | engine_number_theory | — | `../math/number_theory` | `code/rust/math/number_theory` |
| dependencies | engine_solvers | — | `../solvers` | `code/rust/solvers` |
| dependencies | engine_category_theory | — | `../math/category_theory` | `code/rust/math/category_theory` |
| dependencies | engine_general_relativity | `omega_general_relativity` | `../sciences/physics/relativity/general_relativity` | `code/rust/sciences/physics/relativity/general_relativity` |
| dependencies | engine_replay | — | `../core/replay` | `code/rust/core/replay` |
| dependencies | omega_ooutwire_primitives | — | `../core/ooutwire_primitives` | `code/rust/core/ooutwire_primitives` |
| build-dependencies | governance | — | `../governance` | `code/rust/governance` |
| dev-dependencies | engine_homology | — | `../math/homology` | (duplicate of above) |
| dev-dependencies | engine_majorana | — | `../sciences/physics/quantum_physics/majorana` | `code/rust/sciences/physics/quantum_physics/majorana` |

Nesting note: `../lggr` contains `../lggr/evaluation`, and
`../sciences/physics/quantum_physics` contains its `majorana` subdir, so a
recursive fetch of 7 top-level trees covers all 24 paths:
`core/` (8 crates), `math/` (8), `lggr/`, `functional/`, `sciences/`,
`solvers/`, `governance/`.

Other out-of-mirror references that a full build also needs (found by grep,
not by cargo, since cargo never got that far):

- `question_preserving_encoding.rs`: `include_bytes!("../math/category_theory/finite_report_query.rs")`,
  `include_bytes!("../functional/gamma2.rs")`, `include_bytes!("../Cargo.lock")`
  — i.e. the workspace `code/rust/Cargo.lock` is a compile-time input.
- `tests/reconstruction_certificate_guard.rs`:
  `#[path = "../../reconstruction_certificate.rs"]`
  (= `code/rust/reconstruction_certificate.rs`, not mirrored).
- `build.rs` calls `governance::verify_crate_contracts!()` and its comment
  says it is pinned by SHA-256 in `governance/policy.json` — the governance
  crate plus its policy files are required, unedited.
- Parent workspace `code/rust/Cargo.toml` (82 members, resolver 2, workspace
  lints; per `INVENTORY.md`) — building `wdp` standalone vs as a workspace
  member may differ (lints, feature unification, lockfile).

## Registry dependencies vs offline cache

Direct crates.io deps: `nalgebra 0.33`, `num-bigint 0.4` (serde),
`num-rational 0.4` (serde), `num-traits 0.2`, `serde 1.0` (derive),
`serde_json 1.0`, `thiserror 2`, `blake3 1.8`, `sha2 0.10`, `hex 0.4`;
dev: `serde_yaml 0.9`.

Present in `~/.cargo/registry/cache` (31 MB total): `num-bigint-0.4.8`,
`num-rational-0.4.2`, `num-traits-0.2.19`, `serde-1.0.229/1.0.230`,
`serde_json-1.0.151`, `sha2-0.10.9`, `hex-0.4.3` (+ some transitives).

**Missing from cache: `nalgebra`, `thiserror`, `blake3`, `serde_yaml`** —
and, necessarily, their transitive deps (e.g. nalgebra's and blake3's),
plus whatever registry deps the 24 siblings themselves declare (unknown,
not mirrored). With no `Cargo.lock`, offline resolution would also have to
succeed from cache/index metadata alone. Conclusion: **even with all
siblings present, `cargo check --offline` cannot succeed against the
current cache.** One online fetch (or `cargo vendor` on a connected
machine) is a prerequisite for any full-crate baseline.

## Standalone subset (single-file `rustc --test`, edition 2021)

### ddc/ — 1 of 15 files

Every `ddc/*.rs` was tried individually
(`~/.cargo/bin/rustc --edition 2021 --test ddc/<file>.rs`); results in
`build_baseline/standalone/ddc_results.json`.

```
$ ~/.cargo/bin/rustc --edition 2021 --test ddc/tape_rules.rs \
    -o build_baseline/standalone/tape_rules_test     # RUSTC_EXIT:0
$ build_baseline/standalone/tape_rules_test          # TEST_EXIT:0
running 8 tests
... (alias_tape_normalizes, after_refusal_only_c_lambda_t,
     cp_motif_is_rejected, empty_tape_is_refused,
     canonical_letters_are_eight_in_order,
     aliases_match_from_letter_not_l_or_p, nothing_after_terminal,
     valid_tape_passes — all ok)
test result: ok. 8 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out
```

`tape_rules.rs` declares itself std-only for exactly this check; it is the
only ddc file that passes standalone. The other 14 exit 1, first errors:
`crate::types`/`could not find ddc in the crate root` (agent_contract,
ddc_trace, episode, mod, non_authority, sprint_trajectory_gate,
transition_effects), undeclared `engine_types` (ddc_alphabet,
op_verification), `engine_functional` (degree_tower), unresolved `serde`
(motif, move_network), `num_bigint` (mub_cochain), `num_rational` (parser).
These are missing-extern/crate-context failures, not source defects.

### Whole-tree std-only candidate scan — 151 of 153 files, 276 tests

Candidate rule (static, heuristic): file has ≥1 `#[test]`, no `use` of
anything except `std`/`super`/`self`, and no `crate::` reference;
`ddc/tape_rules.rs` and `tests/derivation_controls/mod.rs` excluded
(handled separately). That yields 153 candidates: 152 in
`tests/derivation_controls/` + `examples/grade_one_quadratic_encoding.rs`.
Each was compiled with `rustc --edition 2021 --test <file>` and, on success,
run. Per-file results: `build_baseline/standalone/std_only_candidates.json`.

- **151 compile (exit 0) and pass (exit 0), 276 tests total, 0 failed.**
  All 151 are in `tests/derivation_controls/`.
- 2 failures, both context artifacts, not source defects:
  - `examples/grade_one_quadratic_encoding.rs` — exit 1,
    `use of undeclared crate or module engine_wdp` (inline `engine_wdp::`
    path the `use`-scan didn't catch).
  - `tests/derivation_controls/plan_wdp_review_closeout.rs` — exit 1,
    `there are too many leading super keywords` (resolves only inside the
    crate module tree).
- Aggregate `tests/derivation_controls/mod.rs` as a single crate root:
  exit 1, 49 errors (log: `build_baseline/standalone/derivation_mod.log`) —
  it pulls in `../test_finite_routing.rs` (`engine_wdp`, `linear_algebra`,
  `engine_category_theory`, `engine_functional`), `num_rational`/`num_traits`
  users, and types expected from crate-root scope. So the derivation
  controls pass file-by-file but not as one standalone crate.
- Process fence: a first scan run filled the 512 MB `/tmp` tmpfs with test
  binaries and produced spurious linker/IO failures; it was discarded and
  rerun reusing a single binary path. Numbers above are from the rerun.

Fence: single-file passes verify those files' internal tests under
rustc 1.85.0/edition 2021. They do not verify crate integration, feature
unification, workspace lints, or the other ~263 `.rs` files.

## Feasibility: vendoring / fetching the siblings

**Not economical:** repeating Slice 1's file-by-file GitHub API fetch.
That took 422 file bodies + 17 listings for `wdp/` alone (4.27 MB).
The direct closure is 24 more crates across 7 trees, their transitive
path deps are unknown until their manifests are read, the workspace has
82 members, and each file is a separate API call with rate-limit exposure
(a GitHub 429 has already hard-stopped earlier work in this estate).
Cost is unbounded until the closure is enumerated, and the result still
wouldn't build offline (registry gaps above).

**Economical, if a full baseline is wanted (one bounded step):**

1. One sparse/shallow clone or codeload tarball of `dbccpage/omega_codex`
   at pinned `5e0eb8dc0bb26700af80554e3945a2ec8710c1ee`, restricted to
   `code/rust/` — a single transfer that brings all 24 sibling paths,
   the workspace `Cargo.toml`/`Cargo.lock`, `governance/` (+ `policy.json`),
   and `reconstruction_certificate.rs` at the exact pinned revision.
2. One online `cargo fetch` (or `cargo vendor`) against that lockfile to
   fill the registry gaps (`nalgebra`, `thiserror`, `blake3`, `serde_yaml`,
   transitives, siblings' registry deps); thereafter `--offline` works.
3. Then `cargo check/test -p engine_wdp --offline` under 1.85.0 is a real
   baseline. Expect the governance hook and workspace lints to be part of
   that result; do not edit `build.rs` to make it pass.

Until step 1–2 are authorized, the honest baseline is: full crate
unbuildable in-mirror (exit 101, manifest stage), standalone subset
152 files / 284 tests green.

## Artifacts

- `build_baseline/code/rust/wdp/` — byte-identical copy of the mirror (422 files).
- `build_baseline/standalone/tape_rules_test` — compiled tape_rules test binary.
- `build_baseline/standalone/ddc_results.json` — per-file ddc rustc/test exits + first errors.
- `build_baseline/standalone/std_only_candidates.json` — per-file scan results (153 rows).
- `build_baseline/standalone/derivation_mod.log` — aggregate derivation_controls failure log.
- This file: `~/workspace/wdp_consolidation/BASELINE.md`.

No push, no upstream modification, `AuthorityEffect: None`.
