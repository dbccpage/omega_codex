# Controlled economics results

Reviewed run v3, 2026-11-01 (current). [Protocol](protocols/economics_protocol.md) ·
[Raw rows](../../dag/derivations/publication_records/evidence/economics-v3-20261101/rows.jsonl) · [Artifacts](../../dag/derivations/publication_records/evidence/economics-v3-20261101/artifacts.jsonl) · [Summary](../../dag/derivations/publication_records/evidence/economics-v3-20261101/summary.json) · [Manifest](../../dag/derivations/publication_records/evidence/economics-v3-20261101/manifest.json)

121 states × 6 balanced repetitions × 3 workflows = 2,178 trials. Each method returns 606 supported/authorized-simulation and 120 refuted/denied outcomes. These are repeated exhaustive finite cases, not estimated probabilities. All methods acquire identical total and raw-B records within each paired trial. There are no monetary prices or composite scores.

## Exact counts and bytes

Totals over 726 trials per method:

| Account | Full information | Compressed with repair | Executable obligations |
|---|---:|---:|---:|
| correct | 726 | 726 | 726 |
| acquisition_reads | 1,452 | 1,452 | 1,452 |
| acquired_json_bytes | 384,792 | 384,792 | 384,792 |
| repair_requests | 0 | 726 | 726 |
| message_count | 726 | 2,178 | 2,178 |
| transmitted_json_bytes | 422,544 | 628,836 | 628,836 |
| review_material_json_bytes | 1,778,850 | 3,378,336 | 6,033,678 |
| retained_jsonl_bytes | 2,243,502 | 2,574,774 | 5,230,116 |

## Separate phase clocks

Each cell is total wall milliseconds / parent-process CPU milliseconds. Windows CPU-clock quantization can yield zeros for small phases. These disjoint accounts exclude harness, dispatch and export work; they are not complete campaign elapsed time.

| Phase (stipulated payer) | Full information | Compressed with repair | Executable obligations |
|---|---:|---:|---:|
| acquisition (collector) | 30.8024 / 0.0000 | 31.0448 / 46.8750 | 30.6334 / 31.2500 |
| final_decision (operator) | 300.4912 / 359.3750 | 275.3664 / 265.6250 | 581.0771 / 562.5000 |
| initial_decision (operator) | 0.0000 / 0.0000 | 280.2130 / 312.5000 | 654.2342 / 734.3750 |
| repair (operator) | 0.0000 / 0.0000 | 7.5919 / 15.6250 | 8.1153 / 15.6250 |
| representation (collector) | 18.4457 / 15.6250 | 27.0562 / 15.6250 | 27.3283 / 31.2500 |
| serialization (institution) | 139.2047 / 156.2500 | 444.0064 / 687.5000 | 621.5192 / 687.5000 |
| verification_common (reviewer) | 355.0150 / 296.8750 | 672.7543 / 625.0000 | 696.8698 / 484.3750 |
| verification_receipt (reviewer) | 0.0000 / 0.0000 | 0.0000 / 0.0000 | 868.8858 / 687.5000 |

Shared proof preparation: 4146.9898 ms wall / 234.3750 ms parent-process CPU. CPU excludes the Lean subprocess. Toolchain: `leanprover/lean4:v4.35.0`. This is a shared setup charge, not charged to a treatment; subsequent checks use the warm process proof cache.

Environment: `Windows-10-10.0.26200-SP0`, Python `3.10.9 | packaged by Anaconda, Inc. | (main, Mar  1 2023, 18:18:15) [MSC v.1916 64 bit (AMD64)]`, seed 731. Raw rows retain exact integer nanoseconds, phase call counts, per-trial bytes, verdicts, authorizations, source and artifact hashes, execution position and all byte/count accounts. Evidence-message senders and receivers are in each transcript. No network service or tariff is used; serialization belongs to the institution account.

## Correctness review

- V2 replay could accept an empty run with empty inventories. V3 requires exact source/output inventories and scheduled nonempty coverage.
- V2 did not reconcile all account fields or aggregate totals. V3 reconstructs public requests and source records, checks every message, evidence value, acquisition/transport/review/storage count, expected outcome, phase call count, and summary. Clock values must be exact nonnegative integers; unused phases must have zero time.
- V2 snapshot labels exposed state indices. V3 uses seeded opaque identifiers. This prevents direct state labels in decision inputs; it is not an adversarial information-security claim.
- V2 evaluated the repair Boolean before starting its representation timer. V3 measures that comparison inside the phase.
- Duplicate state selections and malformed/out-of-domain synthetic sources are refused. Negative controls cover summary changes, dropped rows, forged acquisition/bytes/positions, negative clocks, wrong scope, and rehashed transcript changes.

## Interpretation and remaining scope

Full information, compressed repair and obligations achieve equal verdict and simulated-authorization correctness. On this fixture full information resolves the task with fewer exchanges, fewer retained bytes and less accounted wall time (first reported for v2; the v3 totals above preserve that ordering); repair increases exchanges and protocol bytes; receipts add storage and checking work. A Boolean representation is smaller in semantic content, but the additional request, metadata and intermediate outputs increase total protocol bytes, and it yields no measured acquisition saving, because every collector acquires the same raw B before deriving the bit.

The three treatments share the primary claim, model, mandate, source records and independent target/authorization audit; representation and the resulting stages are the intended differences. Verification includes one common audit for full information and two for the repair methods; executable receipts incur two additional complete receipt replays. The frozen checklist already achieves equal task correctness; this study charges the additional protocol work and does not value custody, lifecycle enforcement, human work, prices, incentives, errors, or institutional welfare.

Independent replay checks answers and reconciles the retained accounts. It cannot remeasure historical clocks or authenticate a manifest rehashed by an adversary; hashes establish custody against the retained manifest, not source truth. The shared schema and Lean checker are trusted components. Synthetic in-memory observation constructions are not physical acquisition. No broad empirical or biological conclusion follows. Earlier economics-v1 receipts remain unchanged.

To replay current data, use the protocol’s v3 command.

## Superseded v2 run, 2026-10-31

[Raw rows](../../dag/derivations/publication_records/evidence/economics-v2-20261031/rows.jsonl) · [Replayable artifacts](../../dag/derivations/publication_records/evidence/economics-v2-20261031/artifacts.jsonl) · [Summary](../../dag/derivations/publication_records/evidence/economics-v2-20261031/summary.json) · [Source and output hashes](../../dag/derivations/publication_records/evidence/economics-v2-20261031/manifest.json) · [Exact source snapshot](../../dag/derivations/publication_records/evidence/economics-v2-source-20261101/witnessed_decisions/economics_benchmark.py)

The v2 report, data and verification receipts are retained without rewriting; v2 is superseded for current results by v3 and lacks the corrections above. Same design (2,178 trials, seed 731, same environment) and the same verdict/authorization outcomes (726/726 per workflow; 606 supported and 120 refuted). Its byte totals differ because of the v3 schema:

| Account (v2) | Full information | Compressed with repair | Executable obligations |
|---|---:|---:|---:|
| Acquired JSON bytes | 342,684 | 342,684 | 342,684 |
| Evidence transport bytes | 380,436 | 565,674 | 565,674 |
| Review-material bytes | 1,715,688 | 3,273,066 | 5,886,300 |
| Retained artifact JSONL bytes | 2,138,232 | 2,448,450 | 5,061,684 |

Acquisition reads (1,452), repair requests (0 / 726 / 726) and evidence messages (726 / 2,178 / 2,178) match v3. V2 phase clocks, wall / process CPU ms:

| Phase and stipulated payer | Full information | Compressed with repair | Executable obligations |
|---|---:|---:|---:|
| acquisition (collector) | 19.1368 / 31.2500 | 19.8346 / 31.2500 | 19.0731 / 15.6250 |
| final_decision (operator) | 199.3763 / 187.5000 | 178.2553 / 156.2500 | 395.2656 / 406.2500 |
| initial_decision (operator) | 0.0000 / 0.0000 | 186.9879 / 203.1250 | 445.5540 / 375.0000 |
| repair (operator) | 0.0000 / 0.0000 | 5.1850 / 15.6250 | 5.7407 / 15.6250 |
| representation (collector) | 12.8741 / 0.0000 | 18.5295 / 15.6250 | 18.1840 / 15.6250 |
| serialization (institution) | 93.5221 / 156.2500 | 307.1106 / 390.6250 | 432.0958 / 437.5000 |
| verification_common (reviewer) | 233.6463 / 203.1250 | 442.4689 / 484.3750 | 464.1903 / 562.5000 |
| verification_receipt (reviewer) | 0.0000 / 0.0000 | 0.0000 / 0.0000 | 580.7679 / 390.6250 |

V2 shared proof preparation: 3828.0370 ms wall and 0.0000 ms parent-process CPU (excluding the Lean subprocess). V2 timings are observations of that run and cannot be reproduced byte-for-byte by rerunning clocks.

To replay v2, run its archived module from `dag/derivations/publication_records/evidence/economics-v2-source-20261101` and pass the absolute original result-directory path to `--replay`. This replays under the original, weaker contract; historical replay success is not evidence that v2 accounts satisfy the v3 checks.
