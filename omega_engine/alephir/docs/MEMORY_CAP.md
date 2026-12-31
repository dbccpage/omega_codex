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

## Phase 10.1A: what the cap governs, and what it does not

Four different numbers get called "memory". The cap enforces the first two only.

| Notion | Enforced by `--max-memory` | How |
|---|---|---|
| internal budget (Rust heap, SQLite heap) | yes | counting allocator and `hard_heap_limit` (table above) |
| children (exporter, replay verifier) | yes | parent heap + sum of child RSS sampled every 100 ms; largest child killed past the cap |
| parent RSS (mapped files, allocator slack, stacks) | partly | soft checks stop at 90% RSS; the child-kill sum uses parent **heap**, not parent RSS |
| whole process tree as the OS sees it | no | only an OS limit (cgroup, job object, `ulimit -v`) bounds it |

So a run under `--max-memory 2G` can show a process-tree peak above 2 GiB: the T06 run below
peaked at 2.56 GB summed RSS while its largest child stayed at 2.08 GB. Summed `VmRSS`
double-counts olean pages that several Lean processes map from the same file; the cgroup
counter does not, but it can also miss page cache already charged to another cgroup. Both
are reported; neither is a proof of a bound.

A run stopped by the cap is a typed refusal, never a smaller answer: `audit` refuses with
`memory-cap-exceeded` (exit 11) when any module export was killed by the cap
(`failed/exporter-memory-cap > 0`). Before 10.1A a 512M audit returned exit 0 with 52 of 124
modules and 148 clusters.

### Same workload at five caps (T100, 124 modules, `audit --verify-top 0`, 2026-12-31)

| Cap | Exit | Wall | Result |
|---|---|---|---|
| 256M | 11 | 13.9 s | all 124 exports killed by the cap: refusal |
| 512M | 11 | 31 s | 71 exports killed: refusal (was a silent partial answer) |
| 1G | 0 | 85 s | 701 clusters, report digest `d7f66d1d2c5e602b` |
| 2G | 0 | 82.6 s | same digest |
| 4G | 0 | 82.8 s | same digest |
| 2G cap inside a 2 GiB cgroup v1 limit | 0 | 84.6 s | same digest; cgroup `max_usage` 303 MB, `failcnt` 0, no OOM kill |

Accepted results do not change with the cap; caps that cannot hold the workload refuse.
With `--verify-top 50` (T06) at 2G: exit 0, 115.8 s, 57/57 pairs bound and promoted.
