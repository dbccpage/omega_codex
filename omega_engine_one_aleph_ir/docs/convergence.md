# Aleph IR V1 convergence

The convergence runner uses the Rust declaration store, expression DAG,
dependency index and structural signatures already in Aleph IR. It accepts
separate build environments in the same SQLite database. With multiple shards
in one invocation, it ingests the next shard while Lean checks proofs from the
previous shard. Checked constructions and declaration receipts remain
available to subsequent runs.

## Reproduce the two verticals

Build the existing engine from the repository root.

```sh
cargo build --locked --manifest-path src/aleph/ir/Cargo.toml
export PYTHONPATH="$PWD/omega_engine_one_aleph_ir"
```

A shard specification names the actual Lean executable, its pin, the source
and compiled module roots, the ordered `LEAN_PATH` entries for proof replay,
a source snapshot ID and the dependency snapshot. A package with external
dependencies should supply its resolved Lake manifest as `dependency_snapshot`.
Select the compiler and roots separately for each shard. A shipped Lean shard
can be reproduced with the matching release bundle.

```sh
mkdir -p work/aleph-v1
lean_bin="$(command -v lean)"
lean_prefix="$(lean --print-prefix)"
python3 - "$lean_bin" "$lean_prefix" > work/aleph-v1/core.json <<'PY'
import json
import sys

lean, prefix = sys.argv[1:]
print(json.dumps({
    "package": "lean-core",
    "lean_bin": lean,
    "toolchain": "leanprover/lean4:v4.33.0",
    "snapshot": "leanprover/lean4@v4.33.0",
    "source_root": prefix + "/src/lean",
    "artifact_root": prefix + "/lib/lean",
    "modules": [
        "Init.Data.Nat.Basic", "Init.Data.Nat.Lemmas",
        "Init.Data.Int.Basic", "Init.Data.Int.Lemmas",
        "Init.PropLemmas", "Init.Data.Function", "Init.Data.Bool",
        "Init.Data.List.Lemmas", "Init.Data.Option.Lemmas", "Init.Prelude",
        "Init.Core", "Init.Data.List.Basic"
    ],
}, indent=2))
PY

python3 -m aleph_ir.converge record-build \
  --spec work/aleph-v1/core.json --out work/aleph-v1/core-build.json \
  --evidence 'Official Lean 4.33.0 release bundle with matching source and artifacts'

python3 -m aleph_ir.converge ingest \
  --db work/aleph-v1/ir.sqlite --spec work/aleph-v1/core.json \
  --build work/aleph-v1/core-build.json --out work/aleph-v1/core-ingest.json \
  --include-proofs --max-body-nodes 2000

python3 -m aleph_ir.converge reconstruct \
  --db work/aleph-v1/ir.sqlite --spec work/aleph-v1/core.json \
  --build work/aleph-v1/core-build.json --out work/aleph-v1/core-reconstruction.json \
  --limit-per-construction 36

python3 -m aleph_ir.converge run \
  --db work/aleph-v1/ir.sqlite --spec work/aleph-v1/core.json \
  --build work/aleph-v1/core-build.json --out work/aleph-v1/core-run.json \
  --include-proofs --max-body-nodes 2000 --limit-per-construction 36
```

Use an actual compiler binary when an `elan` shim depends on the working
directory for toolchain selection. For a second shard, append its
`--spec` and `--build` to `run`. The runner persists a receipt for each
module, artifact digest and exporter policy after export and ingestion
reconcile. Re-running the same inputs resumes from those receipts, and the
Rust store deduplicates previously committed declarations after interruption.
An unsuccessful batch is retried one module at a time.

`record-build` seals matching source and split artifact bytes from the
identified build. The evidence that those bytes came from a current build
comes from the release bundle or the successful build command named in the
receipt. The ingest and replay commands check the recorded hashes again.
Source inventory uses Git blob identities and can run without materializing
the corpus.

```sh
python3 -m aleph_ir.converge inventory --repo . --revision origin/main \
  --out work/aleph-v1/omega-sources.jsonl
src/aleph/ir/target/debug/aleph-ir analyze-families \
  --db work/aleph-v1/ir.sqlite --min-cluster 2 --limit 20
src/aleph/ir/target/debug/aleph-ir backfill --db work/aleph-v1/ir.sqlite
```

## What the verifier checks

Rust reports exact type and body keys, shared body DAG roots, stripped type
families, dependency hubs and sample declaration IDs. Discovery proposes
further constructions from the indexed theorem telescopes. For example, the
algebraic exchange matcher finds the same ordered binary tree shape across
different operations, then looks for associativity and commutativity
certificates. Class projections can propose a weaker match. Lean still
checks that both certificates apply to the very operation in the original
statement.

The two exchange rules use associativity to move parentheses and
commutativity to exchange the relevant arguments. Their retained terms are a
binary operation and these two laws. Other checked constructions use
definitional reduction, an ordered closure's fields, equivalence
constructors or the quotient computation and soundness rules. The proof
recipes have explicit semantics in the reconstruction result. The original
type is the check target and remains in the store, including Lean-specific
encoding and parameters.

Lean elaborates a new theorem at the original declaration's full type and
checks that the imported declaration belongs to the recorded module and
artifact. The audit traverses the generated proof's support, rejects a path
back to the original, and checks the independently recompiled survivor
against the original's axiom set. Failed search stays unresolved. The machine
receipt identifies the theorem, selected construction, retained terms,
parameters, proof constants, axiom sets and clean replay digests.

The recorded reduction is proof reconstruction. Its costs include retained
rule text, parameters, checker size and the original type bytes still
needed for verification. The run reports independent construction count
and coverage among the theorem rows examined. It establishes neither a
minimum basis of all mathematics nor a whole-corpus size reduction.
