# Aleph IR — Python

AuthorityEffect: None.

The Python orchestration and oracle layer for Aleph IR. Lean 4
(`fm/lean/AlephIR/`, `fm/lean/Aleph/`) is the proof authority; the Rust
engine (`src/alephir/`) is the computational engine. This package drives
both, inventories Lean sources, detects candidate laws, and verifies
candidate pairs by Lean replay. It claims nothing beyond its receipts.
The mathematics and the claim ledger live in `atlas/ANA-000-ALEPH/`.

## Layout

One package, `aleph_ir/`, four layers, dependencies point inward only:

```text
entrypoints/     CLI composition roots (thin)
infrastructure/  adapters: files, SQLite, subprocess (Lean/Rust), Postgres
use_cases/       application orchestration (domain + ports only)
domain/          pure core: no I/O, no subprocess, no environment access
distinctions/    bounded context: finite quotients + marked reports (pure)
experiments/     research drivers (not production; run as modules)
tests/           the contract: python3 -m unittest tests.<name>
```

Bounded contexts: **Transport** (records, finite checking, declared
costs), **Detection** (records, alias/subterm pairs, law shapes),
**Evaluation** (methods, scoring, synthetic fixtures), **Inventory/Index**
(source and corpus repositories), **Verification** (Lean replay),
**Production** (archive format, discovery, run state, run), **LLR**
(last-literal oracle in `domain/llr_oracle.py`), **Distinctions**
(quotients and marked reports), **Substitution experiment**
(`experiments/substitution_compression/`, a recorded negative result).

## Run

From this directory (`omega_engine/alephir/`):

```bash
python3 -m aleph_ir.entrypoints.ball run --out <dir>       # production ball
python3 -m aleph_ir.entrypoints.detect_cli <ir.jsonl>      # law detection
python3 -m aleph_ir.entrypoints.evaluate_cli --ir <ir.jsonl>
python3 -m aleph_ir.entrypoints.llr_canonical_check        # LLR certificate check
PYTHONPATH=. python3 -m experiments.distinctions_counterexample
```

## Test

```bash
python3 -m unittest tests.test_transport_ir       # per file, small batches
python3 -m unittest tests.test_clean_architecture_ddd_rop
```

Environment-bound tests (Rust engine binary, Postgres, Lean fixture
compilation) fail or skip when the binary/service is absent; that is
their baseline behaviour, recorded in ARCHITECTURE.md.

## Rules

- Exact integers/rationals only in exact computations. Floats appear
  only in wall-clock budgets and heuristic similarity scores.
- Hashes are indexes, not proof. Declared costs are not measured costs.
- A record is verified only when a checker actually ran on the exact
  payload (see `infrastructure/verify_replay.py`). Shape completeness
  and caller-asserted fields authorize nothing.
- No generated outputs are committed. Experiment payloads regenerate;
  receipts stay.
