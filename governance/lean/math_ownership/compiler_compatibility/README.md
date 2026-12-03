# Lean 4.33 to 4.36 proof compatibility

Twelve modules rejected by Lean 4.36 on the root build were repaired on both compilers. Three registered consumers import those sources. The historical receipts for these fifteen modules name 996 theorems. The baseline and repaired runs on 4.33 reproduce all 996 axiom sets and printed theorem types. Fifteen private compatibility lemmas moved into their module's namespace. Every public name was preserved.

On the same repaired sources, 52 theorem proofs acquire `Classical.choice` on Lean 4.36. One also acquires `Quot.sound`. Two printed kernel types select a different `BEq Int` instance. The comparison records these type changes by SHA-256 and the private name changes in full. The compiler switch and its axiom limits remain open. The full root run also encountered a kernel timeout in `BlackHoles.HappyThreeReadings.pop24_lt_2_20`. That module and its 308 recorded theorems are outside this scoped check. [Historical inputs](inputs.json) · [Theorem differences](verification.json)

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

Each Lean row comes from the kernel environment and reports the owner module, declaration name, visibility, printed type and `collectAxioms` result. Generated theorems outside the historical named sets are excluded from the count. Printed types expose elaborated instances under the specified pretty-printer options. The pending 4.36 gate also requires the repository's source-bound successor receipts and the full root build.
