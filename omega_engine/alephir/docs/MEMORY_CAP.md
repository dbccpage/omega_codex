# AlephIR memory cap (`--max-memory`)

AuthorityEffect: None.

One setting bounds every `aleph-ir` subcommand and every Python AlephIR entry point,
like SQL Server's `max server memory`.

| Source | Example |
|---|---|
| flag (any position, any subcommand) | `aleph-ir ingest ... --max-memory 4G` |
| environment | `ALEPH_IR_MAX_MEMORY=8G` |
| default | `2G` |

`SIZE` needs a binary unit (`512M`, `2G`, `1.5G`, `1T`) or is `unlimited`. A bare number
is refused. Minimum 64M. `--memory-report` prints one `aleph_ir.memory-report/v1` line on
stderr (Rust).

## How a run is bounded (Rust)

| Share | Bound |
|---|---|
| Rust heap | counting allocator; soft line 80% of (cap - SQLite share), hard line = cap - SQLite share |
| SQLite | quarter of cap, max 1 GiB: `PRAGMA hard_heap_limit`, page cache half of that, temp files for sorts; `SQLITE_NOMEM` -> `memory-cap-exceeded` |
| resident set | soft checks also stop at 90% of cap RSS (Linux `/proc`, Windows working set); spills call `malloc_trim` |
| children (Lean exporter, replay verifier; not the `lake build` of a trim check) | sampled every 100 ms; parent heap + all children > cap kills the largest child (`exporter-memory-cap`); new children wait for 25% headroom |

Outcomes, never an abort:

| Command | Under pressure |
|---|---|
| `ingest` | spills (commit open batch, drop caches, return pages); admits each record at 40x its line length (measured); stops with resumable `budget_exhausted` `max_memory`, `counted_as: committed-unpublished` (readers see the rows once a resumed run completes) |
| `dag-stats` | `budget_exhausted` `max_memory` (whole-input DAG cannot spill) |
| `normal-forms`, `axiom-census`, `audit`, `mine-schemas`, `sync`, `detect`, `generalize` | refusal `memory-cap-exceeded`, exit 11 |
| whole-file reads (`account`, `archive-statements`, replay rows) | refused before reading if the file cannot fit |
| any allocation past the hard line (e.g. `verify-witness` on a huge witness) | one refusal envelope, exit 11 |

`account` now streams its `.lean` concatenation through the compressors (same lengths, see
unit test), and `audit` hashes inputs in 1 MiB blocks.

## Python

`aleph_ir.infrastructure.memory_cap.run_capped` wraps all 21 `__main__` blocks: an RSS
watchdog (50 ms) interrupts the main thread past the cap, and a `MemoryError` is caught too;
both give the same refusal envelope, exit 11. The cap is exported to `ALEPH_IR_MAX_MEMORY`
for child processes. One allocation larger than the room left can overshoot between samples.

## Measured 2026-12-30 (Lean 4.35 core export, 800 shards, 2.2 GB, 51,559 records)

| Run | Exit | Peak RSS | Rust heap peak | Result |
|---|---|---|---|---|
| `unlimited` | 0 | 3,543 MiB | 2,621 MiB | all 51,559 ingested, 630 s |
| `2G` default, before RSS/admission fix | 11 | 2,588 MiB | 1,611 MiB | clean refusal, but RSS past cap |
| `2G` default, final | 13 | 685 MiB | 416 MiB | 4,417 committed, stopped before a 47 MB record needing ~1.9 GB |

The largest record (72.6 MB) drives the uncapped peak (36x heap per input byte). Seven records
over 37 MB cannot be ingested under 2G; raise the cap and rerun on the same DB to resume.
Lowering the per-record factor needs a streaming record parser (not in this change).
