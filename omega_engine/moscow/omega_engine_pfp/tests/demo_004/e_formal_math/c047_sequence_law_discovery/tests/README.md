# C047 offline reference replay

Run the existing bounded replay from the repository root:

```powershell
py -3.12 -B -m pytest -q omega_engine_pfp/tests/demo_004/e_formal_math/c047_sequence_law_discovery/tests/test_c047_all_judge_cases_bounded_time.py
```

The test requires exactly 64 current judge cases, checks each reference answer
with both existing judges, and terminates its worker when a case exceeds the
existing 20-second limit. The large-integer root controls use the same limit.
This is an offline reference self-check, not a model trial or general proof.

The redundant import-time `judge_packet/test_cases_runner.py` was retired. Its
old pre-migration glob selected no current cases and its printed failures did
not set a failing exit status. Replay orchestration belongs in these tests;
the judges themselves do not import a reference solver. Historical source
manifests and snapshots are unchanged; the retired active script remains
recoverable from Git history before this repair.

No new CI route, acceptance predicate or timeout is introduced here.
