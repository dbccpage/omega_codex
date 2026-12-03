# Five-slice Lean and Rust acceptance checklist

The original roadmap calls for one source home for active Lean math, Rust translations of reviewed executable definitions, and subject crates for existing Rust math. The five slices divide that work among the clouds. Use this checklist to answer two questions about a particular Git commit. Which ownership decisions have been implemented? Which of those implementations have been tested on their stated domain? [Five-slice work orders](PARALLEL_SLICES.md)

## Status at the reviewed revision

Reviewed `main` at `04fe9b49989234943217f66f6bce4161f8a283e0` on December 3, 2026. This audit reran the Git inventory comparisons, exact fixture arithmetic and source digest checks. Compiler and native test results below cite their recorded revisions. A checked box records evidence for its stated scope. An unchecked box describes remaining implementation or verification. [Reviewed tree](https://github.com/dbccpage/omega_codex/tree/04fe9b49989234943217f66f6bce4161f8a283e0)

| Slice | What has landed | What remains |
| --- | --- | --- |
| 1 · Foundation | The five-library move, PascalCase `Math` layout, Fermat generation and MUB math crate are on `main`. | Carry their public interfaces, fixtures and receipts through the final compiler and placement changes. [Placement](https://github.com/dbccpage/omega_codex/pull/808) · [PascalCase](https://github.com/dbccpage/omega_codex/pull/837) · [Fermat](https://github.com/dbccpage/omega_codex/pull/814) · [MUB](https://github.com/dbccpage/omega_codex/pull/813) |
| 2 · Ownership review | All 3,702 original `lean4` files have a source-bound decision. Comparing every row to `main` found 3,599 unchanged at their original paths and 103 registered moves with identical bytes. | Preserve the audit. Review new or changed inputs as deltas and carry parser and elaboration gaps into the queues for the affected modules. [Audit](README.md) · [Checkpoint](checkpoints/complete-ownership-summary.json) |
| 3 · Lean placement and compiler, Cloud 1 | The CAQD compatibility receipt covers six modules and 15 theorem axiom reports on Lean 4.33.0 and 4.36.0. | Finish placing reviewed math and unify the active compiler. At review, open PR #857 would raise registered moves to 108. [Compatibility receipt](caqd/verification.json) · [Placement PR](https://github.com/dbccpage/omega_codex/pull/857) |
| 4 · Checked translation, Cloud 2 | `lean_math scan --path` indexes one Git blob. Two registered Fermat definitions generate Rust. The separate MUB comparison covers two exact moments for every six-entry histogram on the sixth roots. | Implement the planned directory scan and subject catalog, then add reviewed mappings and fixtures by subject. [CLI and test contract](../../../code/rust/checks/checks_g02/lean_math/README.md) · [Scanner PR](https://github.com/dbccpage/omega_codex/pull/854) · [MUB comparison](https://github.com/dbccpage/omega_codex/pull/817) |
| 5 · Existing Rust math, Cloud 3 | The MUB physics crate consumes `omega_mub_math`. The Stinespring verifier uses the shared rational dot product. Earlier subject batches also have receipts. | Reconcile the historical Rust census with current Git and Cargo, then resolve the remaining findings by provider and caller. [Rust ownership](../../rust/math_ownership/README.md) · [Stinespring successor](../../rust/math_ownership/stinespring_dot_successor.json) |

## Slice 1 · Keep the foundation reproducible

- [x] The five libraries moved 102 sources plus the Diţă entry point. The placement review recorded scoped builds and the axiom dependencies of 195 public checkpoint theorems. The public homes are `fm/lean/Math` for mathematical sources, `fm/lean/MUB` for the MUB program and `code/rust/math` for Rust providers. [Placement checks](https://github.com/dbccpage/omega_codex/pull/808) · [Work orders](PARALLEL_SLICES.md)
- [x] At the reviewed revision an independent integer calculation matched all 24 Fermat fixture values. The Lean source, generated Rust and fixture digests also matched their receipt. An independent enumeration matched both exact MUB moments for each of the 462 histograms, found three joint zeros, and reproduced the control `(3,0,0,3,0,0)` with moments `(0,0)` and `(6,0)`. The Lean module and oracle digests matched the Rust test. These are fixture checks. The compiler and native replay commands are below. [Fermat receipt](../../../code/rust/math/number_theory/fermat_translation_v2.json) · [MUB conformance test](../../../code/rust/math/mub/tests/cube_fibers_lean.rs)

## Slice 2 · Reconcile the ownership decisions

- [x] The audit at `37ca8550acf142eed9ef6b0f68d6805dc4382019` covers every tracked `lean4` source at that revision. The catalog SHA-256 is `96e32e9ed6eda1218945729c2d35fce904b03bc8e00f354ed44514df54da27fd`. The comparison with reviewed `main` found zero missing, changed or extra `lean4` sources after registered moves were resolved. [Saved summary](checkpoints/complete-ownership-summary.json) · [Comparison tool](compare_moves.py)

| Original decision | Reviewed files | Registered moves on reviewed `main` | Still at original path |
| --- | ---: | ---: | ---: |
| Move the whole mathematical source | 1,187 | 65 | 1,122 |
| Reuse an existing mathematical source | 64 | 38 | 26 |
| Extract specified math from mixed sources | 214 | 0 | 214 |
| Retain shared code, applications, fixtures or historical sources | 2,237 | 0 | 2,237 |

The last column measures paths. A mixed file can stay in place after successful extraction. Track each extracted declaration and its replacement owner separately. The 2,237 retained files have a positive decision to stay. The stock parser reported diagnostics on 639 files. Elaboration evidence matched 972 files (967 historical checks and five standalone runs), leaving 2,730 without a matching run. Those two diagnostic counts can overlap. [Decision ledger and audit replay](README.md#run)

## Slice 3 · Test Lean placement and one compiler

- [x] CAQD’s receipt reports five axiom-free theorem results and ten using `propext` and `Quot.sound` on each compiler. For example, `duhamel_observable_bound` bounds the absolute cumulative observable pairing by the observable norm times the sum of the residual trace norms on its trajectory and contractivity terms. Five historical theorem receipts and the audit fixture are recoverable. [CAQD review](https://github.com/dbccpage/omega_codex/pull/851) · [Theorem and axiom reports](caqd/verification.json)
- [x] The five CAQD proof modules and their axiom audit build from one canonical Math directory. At `d43b81f91093` the root package compiled the public modules, all five historical theorem receipts verified, and the three F2 suites ran 18 tests with zero skips. The five live DAG declarations point to their canonical sources. Comparing all 3,702 original Lean files found 3,593 at their original paths and 109 registered moves with identical blobs. [Module map](../../../fm/lean/Math/ProjectionObstruction/CAQD/README.md) · [F2 execution receipts](../../../dag/derivations/integration/verification/evidence/gated_execution_receipts/current/v17) · [Placement](https://github.com/dbccpage/omega_codex/pull/857) · [Audit and receipt repair](https://github.com/dbccpage/omega_codex/pull/863)
- [ ] Work through the remaining whole-file moves, reuse rows and mixed declarations by import closure. For each, resolve every public declaration and reverse importer to its intended owner, record replacement paths, check imports and declaration identity for identical blobs, and require checked equivalence before combining different implementations. Apply the same ownership review to active Lean math outside the original `lean4` inventory. Exercise `DitaTorus` and the active `MUB` roots as their packages change. [Subject ledgers](reviews) · [MUB source map](../../../fm/lean/MUB/source_map.tsv) · [Root Lake configuration](../../../lakefile.toml)
- [ ] Align every **active** Lake package, CI selector and replay with the roadmap target, Lean **4.36.0**. Root and FM pin 4.33.0 and standalone Math pins 4.34.1 at the reviewed revision. Inventory active dependency pins, align Mathlib, give verified Genesis modules explicit scoped targets, and record modules blocked on other dependencies. Keep the full Genesis `OAI` build deferred. Pass when the active targets and real consumers build on the chosen compiler and their theorem statements, axiom reports and source-bound receipts agree. Check the MUB fixture test’s explicit toolchain assertion during this cutover. [Root pin](../../../lean-toolchain) · [FM pin](../../../fm/lean/lean-toolchain) · [Math package](../../../fm/lean/Math/lakefile.lean) · [Math pin](../../../fm/lean/Math/lean-toolchain)

## Slice 4 · Test the translator and its coverage

- [x] The single-file scanner records Git identity, source spans, compiler, imports and parse status. On the registered Fermat file it indexed 103 named declarations, including 16 definitions. Two have Rust mappings, 13 definitions were rejected by the exporter, and `fact` has exportable equations with no registered mapping. The two translated `Nat → Nat` definitions have empty axiom lists. [Scanner verification](https://github.com/dbccpage/omega_codex/pull/854) · [Generator contract](../../../code/rust/checks/checks_g02/lean_math/README.md)
- [ ] Implement `scan --revision <sha> --root <path>` and deterministic JSON Lines output across subjects. The current public switch is `--path`. Reconcile the bulk catalog with every tracked `.lean` path under `fm/lean/Math` (189,505 at reviewed `main`, including `lakefile.lean`). Account explicitly for package files, sources with no rows, diagnostic files and unsupported declarations. Track qualified name, path and span, digest, imports, compiler, review status and owner. Pass when repeated scans agree byte for byte and changing a tracked input is detected. Keep the bulk output local and publish the digest, per-subject counts and reviewed mappings. [CLI entry point](../../../code/rust/checks/checks_g02/bin/lean_math.rs)
- [ ] For each subject, link eligible reviewed definitions to the Rust crate and symbol, elaborated equations, supported domain, refusal cases and receipt. Account separately for proofs, noncomputable definitions, pending reviews and unsupported executable definitions. Give blockers a source reference or executable fixture where available. Exercise unsupported forms, altered sources, ambiguous paths, partial parses and resource limits before expensive arithmetic. For Fermat, verify `fermat_product(0) = 1` at a sufficient bit limit, recurrence, the exact bit threshold and rejection of oversized inputs. An all-input Lean–Rust correspondence theorem remains open and requires its own proof receipt. [Fermat tests](../../../code/rust/math/number_theory/fermat_tests.rs) · [Scanner controls](../../../code/rust/checks/checks_g02/lean_math/test_scan.py)
- [x] The MUB conformance baseline compares two independently implemented moments on the full stated finite domain. `six_entry_histograms` characterizes the three joint-zero histograms for counts of size six and reports `propext`, `Classical.choice` and `Quot.sound`. `first_moment_alone` proves the control and reports no axioms. The Rust test rejects a changed moment, a missing histogram and a duplicate. [Lean statements](../../../fm/lean/MUB/CubeFibers.lean) · [Live comparison and negative controls](https://github.com/dbccpage/omega_codex/pull/817)

## Slice 5 · Test Rust ownership and its callers

- [x] The original six MUB module paths have public physics re-exports backed by a Cargo dependency. The Stinespring successor binds the shared `linear_algebra::exact_field::matrix::dot` and its physics caller. Both hashes matched reviewed `main`. Five caller tests and one provider test were recorded, covering signed rationals, cancellation, the Gram entries `(1,1,0)` and refusals. [MUB integration](https://github.com/dbccpage/omega_codex/pull/813) · [Stinespring test results](https://github.com/dbccpage/omega_codex/pull/853)
- [x] Reconcile the 4,728 historical Rust file IDs and 1,519 open findings against Git and locked Cargo metadata. At the checklist revision, 960 verified moves account for 960 of the 1,033 paths without a same-path census entry. Three tested successors close historical findings, leaving 1,516 open in the cohort. [Results and replay](../../rust/math_ownership/reconciliation/README.md) · [Historical progress](../../rust/math_ownership/review_progress.json)
- [ ] Inspect new files and new code in edited files before reporting an ownership total for the whole Rust tree. The two reviewed revisions have 74 and 78 files outside the historical cohort. [Pinned counts](../../rust/math_ownership/reconciliation/checkpoints.json)
- [ ] For each open finding, record the real provider and reverse callers, move pure modules or extract kernels from mixed crates, and retain application policy, Python and execution adapters with their callers. Verify Cargo dependency direction, public exports, signed and boundary values, shape errors, resource limits and refusal order as applicable. Compile the actual consumers, including the MUB CLI. Close each finding against its tested successor or record a justified ownership decision. Include the remaining pure MUB kernels and other Rust subjects. [Rust ledger](../../rust/math_ownership/ownership.jsonl) · [Provider catalog](../../rust/math_ownership/providers.jsonl)

## Replay commands

Run from a clean checkout of the commit being accepted, with its pinned tools, source history and cached dependencies. The blocks share shell variables. Run the relevant group for the changed inputs. Check active Lake and Cargo jobs and existing receipts first. Run one heavy job at a time. The first group reads the local Slice 2 catalog and the committed Rust ownership ledger. [Catalog generation instructions](README.md#run)

```sh
set -eu
rev=$(git rev-parse HEAD)
work=$(mktemp -d)
checkpoint=../omega-math-ownership-parallel-report
python3 -B governance/lean/math_ownership/compare_moves.py --checkpoint "$checkpoint" --target "$rev" --summary
python3 - "$rev" <<'PY'
import json
import subprocess
import sys

def git(*args):
    return subprocess.check_output(["git", *args])

def blobs(revision, root, suffix):
    result = {}
    for record in git("ls-tree", "-rz", revision, "--", root).split(b"\0"):
        if record.endswith(suffix):
            entry, path = record.split(b"\t", 1)
            result[path] = entry.split()[2]
    return result

rev = sys.argv[1]
ledger = f"{rev}:governance/rust/math_ownership/"
baseline = json.loads(git("show", ledger + "review_progress.json"))["source_revision"]
reviewed = {json.loads(line)["path"].encode() for line in git("show", ledger + "ownership.jsonl").splitlines()}
old = blobs(baseline, "code/rust", b".rs")
current = blobs(rev, "code/rust", b".rs")
shared = reviewed & current.keys()
same = sum(old[path] == current[path] for path in shared)
print("Math Lean paths", len(blobs(rev, "fm/lean/Math", b".lean")))
print("Rust paths in census / candidate", len(reviewed), len(current))
print("Same path and blob / changed blob", same, len(shared) - same)
print("Old paths absent / candidate paths outside ledger", len(reviewed - current.keys()), len(current.keys() - reviewed))
PY
```

For the Lean placement and MUB pilot, build the owning targets and compare the live oracle output to the committed bytes. For CAQD, set `LEAN_433` and `LEAN_436` to the two recorded Linux compiler executables. Replaying the scoped closure with those builds produces the committed JSON report. Run the strict Rust receipt checks with their required public Lean modules compiled. [CAQD replay](caqd/replay.py) · [Compiler identities](caqd/verification.json) · [Strict receipt commands](https://github.com/dbccpage/omega_codex/pull/857)

```sh
lake build NumberTheory.FermatPrimes DitaTorus MUB
lake build ProjectionObstruction
python3 -B governance/lean/math_ownership/caqd/replay.py --lean "$LEAN_433" --lean "$LEAN_436" > "$work/caqd.json"
cmp "$work/caqd.json" governance/lean/math_ownership/caqd/verification.json
lake env lean --run fm/lean/MUB/Tests/CubeFibersOracle.lean > "$work/cube.tsv"
cmp "$work/cube.tsv" code/rust/math/mub/tests/cube_fibers_lean.tsv
OMEGA_REQUIRE_LEAN_ARTIFACTS=1 cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test port_po
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --test test_lean_receipts
python3 -B -m operations.dag.v2_tools.rebuild_f2_replay_sources --check
```

For translation, use the public CLI from the checkout and the workspace’s configured target directory. Compare generated source and values at the candidate revision. The compiler tests separately reproduce receipts at their own Git revisions. [Generation and replay](../../../code/rust/checks/checks_g02/lean_math/README.md)

```sh
manifest=code/rust/Cargo.toml
cargo metadata --offline --locked --no-deps --format-version 1 --manifest-path "$manifest" > "$work/cargo.json"
target=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["target_directory"])' "$work/cargo.json")
cargo build --offline --locked --manifest-path "$manifest" -p checks_g02 --bin lean_math
cli="$target/debug/lean_math"
src=fm/lean/Math/NumberTheory/FermatPrimes.lean
"$cli" scan --revision "$rev" --path "$src" > "$work/index.json"
"$cli" scan --revision "$rev" --path "$src" --check "$work/index.json"
python3 code/rust/checks/checks_g02/lean_math/test_scan.py "$cli"
"$cli" generate --revision "$rev" --decl OmegaCodex.NumberTheory.FermatPrimes.fermatProd --out "$work/generated"
cmp "$work/generated/fermat.rs" code/rust/math/number_theory/fermat.rs
cmp "$work/generated/values.tsv" code/rust/math/number_theory/fermat_values.tsv
cargo test --offline --locked --manifest-path "$manifest" -p checks_g02 --bin lean_math -- --include-ignored
cargo test --offline --locked --manifest-path "$manifest" -p engine_number_theory --lib fermat_tests
```

For existing Rust providers and their consumers, run the finite MUB checks, the public consumer build, and the Stinespring caller and provider tests. Use the same `manifest` variable as above. [MUB crate](../../../code/rust/math/mub/Cargo.toml) · [Stinespring contracts and commands](../../rust/math_ownership/stinespring_dot_successor.json)

```sh
cargo test --offline --locked --manifest-path "$manifest" -p omega_mub_math --lib
cargo test --offline --locked --manifest-path "$manifest" -p omega_mub_math --test cube_fibers_lean
cargo test --offline --locked --manifest-path "$manifest" -p omega_mub --lib -- has_20_permutations canonical_frame_potential_matches_the_math_library
cargo build --offline --locked --manifest-path "$manifest" -p omega_mub --bin mub_invariant_systems
cargo test --offline --locked --manifest-path "$manifest" -p linear_algebra --lib dot_is_the_bilinear_sum_and_checks_lengths
cargo test --offline --locked --manifest-path "$manifest" -p engine_quantum_physics --lib campaigns::stinespring::
```

## Close the combined revision

- [ ] Record the candidate SHA and each slice’s source revision, owner, dependency closure, changed paths, commands, tool versions and result. Reuse a passing check when its sources, dependencies, compiler and flags match. Collect the required CI results selected from the actual diff, including the changed paths and reverse consumers. Record failed, skipped and deferred checks explicitly. [Local gate guide](../../../operations/cicd/local_ci/README.md)
- [ ] Reconcile the counts on that one candidate. Publish Lean moves and reuse decisions completed, mixed declarations extracted, retained sources, active compiler exceptions, cataloged sources and declarations, generated symbols, fixture domains, unresolved elaborations and Rust findings by status. A change in file count alone cannot close an extraction or translation. Keep unfinished rows traceable to their sources.
- [ ] Check live DAG locators, replacement routes and receipt digests against Git. Preserve historical receipts at their original revisions. After a DAG-changing commit, run `python3 apps/codex_search/atlas/omega_memory.py sync-dag --revision "$rev"` and verify that PostgreSQL serves that edition for the affected claims. Start any new derivation from its local atlas packet and record terms and open obligations. [Atlas commands](../../../apps/codex_search/atlas/README.md)

The raw digest comparison inspected 14,451 file bindings on reviewed `main` and on the reviewed #857 head. Both have the same 20 discrepancies across four Rust source paths. The comparison found zero new discrepancies on the placement branch. Carry these existing rows forward when assessing the combined DAG. [Earlier binding audit](https://github.com/dbccpage/omega_codex/pull/851) · [Placement evidence](https://github.com/dbccpage/omega_codex/pull/857)
