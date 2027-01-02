# Woland binding

AuthorityEffect: None. Anomalon paths below are code spans, not links. A checker verdict is not a mandate. D-wo_008-1, option A. No rename.

| Cogwar object | Anomalon path | Role |
| --- | --- | --- |
| v2 action-set owner | `omega_engine/crates_rs/omega_wdp/src/action_observation.rs` | `solve`, `verify`, `digest` |
| focused host | `omega_engine/crates_rs/omega_wdp_action_host/src/main.rs` | host `check` action |
| Woland checker seam | `omega_woland/src/checker_ports.rs` | `CandidateCheckerPort` |
| action-set checker | `omega_woland/src/action_observation_checker.rs` | `ActionObservationChecker` |
| Woland status word | `omega_woland/src/authorization.rs` | `CHECK_PASSED` |

`omega_woland/src/council.rs` assembles the scene council. It is not a cogwar council. `omega_woland/src/ledger.rs` is a JSONL call ledger. It is not an institution ledger.

| Word | Meaning |
| --- | --- |
| Woland `CHECK_PASSED` | cogwar evaluated: reserve verdict `supported`, or a v2 certificate that `verify` accepts with status `certified_actionable` |
| cogwar `authorized` | `CHECK_PASSED` and a caller mandate |
| Woland mandate | never supplied. `AuthorityEffect: None` |

The reserve suite has no anomalon evaluator. A reserve receipt at Woland is `NotMeasured`.
