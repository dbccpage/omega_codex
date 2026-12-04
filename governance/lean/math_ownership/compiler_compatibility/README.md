# Lean 4.33 to 4.36 proof compatibility

The thirteen modules rejected by the first Lean 4.36 root build now compile individually on both compilers. Three additional registered consumers import those sources. The historical receipts for these sixteen modules name 1,304 theorems. The baseline and repaired runs on 4.33 reproduce all 1,304 axiom sets and printed theorem types. Fifteen private compatibility lemmas moved into their module's namespace. Every public name was preserved.

On the same repaired sources, 178 theorem proofs acquire `Classical.choice` on Lean 4.36. Six also acquire `Quot.sound`. Three printed kernel types change, including two that select a different `BEq Int` instance. The comparison records these type changes by SHA-256 and the private name changes in full. The compiler switch and its axiom limits remain open. The HaPPY source comes from Jeremy Carroll’s earlier local port at `6a035d8c7118522320e2481fd8010c80833bda14`. The recovered file and its 19 imported source hashes match the compiled 4.36 artifact. A fresh 4.33 build preserved all 308 reports from this module. They account for 126 of the 178 differences. The larger run and this one-module run covered disjoint sets of declarations. The aggregate audit can reproduce both sets in one invocation. [Historical inputs](inputs.json) · [Theorem differences](verification.json)

## Replay the active 4.33 receipts

The [module registry](../../../../dag/derivations/integration/verification/lean_receipt_modules.json) selects the sixteen successor receipts. Each binds the repaired source and its imports on Lean 4.33.0. The native checker reports 1,306 declarations, including the two new private HaPPY helpers. The historical comparison covers the original 1,304 entries. The 23 affected DAG nodes retain their historical theorem names. DER-15040 also owns the two new private lemmas used in its signed Pauli multiplication proof, `spMulFast_components` and `phase_mod_four`.

Run this from the repository root with Lean 4.33.0 on `PATH`.

```bash
set -eu
mapfile -t modules < <(python3 -c 'import json; print(*json.load(open("governance/lean/math_ownership/compiler_compatibility/inputs.json"))["receipts"], sep="\n")')
cargo build --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference
for module in "${modules[@]}"; do
  cargo run --quiet --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module "$module" --verify-receipt > /dev/null
done
```

## Mutation checks on Lean 4.33.0

The five native suites checked the repaired Word Rewriting, Cheap Phases, HaPPY Three Readings, Lorentz Sprinkling Obstruction and Residue Refinement sources at `91128d1b770a91b03fa6c8f3ecf936981ba6b78c`. All 13 tests passed with zero skips. The suites compiled the original sources and required Lean to reject 51 deliberate mutations. The [binding ledger](../../../../dag/v2/receipts/receipt_binding_updates_v14.json) identifies all 16 DAG artifact slots, their earlier receipts, and the five execution records with their commands, source hashes and test counts.

## Reproduce the comparison

Use clean worktrees for the `baseline` and `repair` revisions in `inputs.json`. Run the block below at the root of each with the indicated compiler's `bin` directory first on `PATH`. Set `AUDIT_DIR` to the absolute directory containing this README from the audit commit. Set `OUTPUT` to a different absolute JSON Lines path for each run. The three runs are baseline on 4.33.0, repair on 4.33.0, and repair on 4.36.0. Use separate build directories or worktrees for the two toolchains. Check `lean --version` against the compiler commits in the inputs before each run.

```bash
set -eu
mapfile -t modules < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["receipts"], sep="\n")' "$AUDIT_DIR/inputs.json")
lake build "${modules[@]}"
lake env lean "$AUDIT_DIR/Audit.lean" > "$OUTPUT"
```

Run the comparison from the checkout containing this file. It verifies the SHA-256 of each original receipt, rejects a missing or ambiguous theorem, and checks the repaired sources on the original compiler. The strict switch also fails on any recorded cross-compiler difference.

```bash
python3 -B "$AUDIT_DIR/compare.py" baseline-433.jsonl repair-433.jsonl repair-436.jsonl > observed.json
cmp "$AUDIT_DIR/verification.json" observed.json
python3 -B "$AUDIT_DIR/compare.py" --require-compatible baseline-433.jsonl repair-433.jsonl repair-436.jsonl > /dev/null
```

Each Lean row comes from the kernel environment and reports the owner module, declaration name, visibility, printed type and `collectAxioms` result. Generated theorems outside the historical named sets are excluded from the count. Printed types expose elaborated instances under the specified pretty-printer options. The default root build completed 2,140 jobs on Lean 4.36.0. The compiler cutover still requires agreement on the recorded proof dependencies and printed types, and a replay of the standalone Math package.
