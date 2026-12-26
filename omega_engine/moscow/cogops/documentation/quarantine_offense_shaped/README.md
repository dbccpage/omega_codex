# Quarantine: offense-shaped corpus tables

AuthorityEffect: None.

These two files hold rows removed from `../basis_cognitive_exploits.jsonl` under decision D6 of the
governance and council plan (`reports/governance_councils_2026-11-06/plan.md`, section 8).

| File | Rows | Source table (uid prefix) | Why quarantined |
|---|---|---|---|
| `basis_cognitive_exploits_audience_targets.jsonl` | 180 | `cognitive_exploits:targets:` | Audience records carrying a `vulnerability_score` per population group (for example age and migration-status groups). Scores of this kind rank groups by how exploitable they are. They serve no defensive check in this repository. |
| `basis_cognitive_exploits_deployment_vectors.jsonl` | 600 | `cognitive_exploits:deployment_vectors:` | Delivery channels with reach, detection-risk and cost factors. Offense-shaped planning data with no defensive consumer. |

Properties of the move:

- The rows are byte-identical to their former lines, in their former order. Nothing was edited or deleted.
- No loader reads this directory. `corpus_paths.py` names `basis_cognitive_exploits.jsonl` only, and the
  corpus readers open named files, not directory globs. Do not add this directory to any default path.
- Restoring a row means appending it back to the main file. That is a decision for the repository owner.
- Rows in other tables that refer to these identifiers by number (for example the exploit-to-target and
  exploit-to-vector mapping tables) were not moved. They hold identifiers only.
