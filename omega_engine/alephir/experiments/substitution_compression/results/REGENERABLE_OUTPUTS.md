# Regenerable outputs — deleted 2026-12-26

AuthorityEffect: None. These four generated payloads were removed from git
under the no-trash rule. They are outputs of `../run_experiment.py`, not
evidence: the evidence is `RESULTS.md` (headline numbers) and `ledger.json`
(counts, hashes, base commit `5167740bbe1049fcd33866fd06650e0ba16cfd7f`,
corpus manifest sha256
`d98bca6bdd599656f8b41751aadf52e63702e70c6d02c6bcab0ccbdf4e6f8e18`).

| deleted file | bytes | sha256 |
|---|---|---|
| `reference_train.jsonl` | 1535403 | `9cc8b63f1cd705bf031f61102b1e4b1472011df4219be60a72519184e6b4f1a5` |
| `archive_train.json` | 1517289 | `7aa0c16f66f7b1fcaae8975b29515fb7385467f3d32acb5dc4e160f7d0c3749f` |
| `reference_pilot.jsonl` | 357056 | `416662c24a3e26c931c23b5898762c1a3b22319929e8866c3740429f8f02a673` |
| `archive_pilot.json` | 356952 | `09a8d33bf1e219ed5994cddf77c728ff6b6bb761e0a7e7170385da81f0aec7ac` |

Regenerate: run `python3 ../run_experiment.py` from this directory with the
frozen corpus in `../corpus/`; the run rewrites the whole `results/` folder.
