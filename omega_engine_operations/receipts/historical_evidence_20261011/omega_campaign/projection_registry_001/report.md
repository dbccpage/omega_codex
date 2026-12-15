# Reviewed projection checkpoint

AuthorityEffect: None.

Tested source: `c89c985b2b32490f8d09ff1e6ba387b8c9f63f92`; tree `c6b33dd180b3329dd8c9c73482658274e1871765`.

Windows-only, offline. This is a partial M1 checkpoint, not operational
contract acceptance or completion of M1-M5. PR 256 remains an explicit dependency.

## Observed results

Python: 95 collected, 95 executed, 95 passed;
0 failed, 0 errors, 0 skipped, 0 xfailed.
One batch of three explicit files used eight workers, importlib imports and an external basetemp.

| Native population | Executed | Passed | Failed |
| --- | ---: | ---: | ---: |
| core | 82 | 82 | 0 |
| projections | 11 | 11 | 0 |
| corpus | 1 | 1 | 0 |
| images | 4 | 4 | 0 |

Both affected crates passed all-target Clippy with warnings denied.
The projection review replays 57 decisions from the pinned pre-change Git objects.
Strict completion returns `PROJECTION_RECONCILIATION_INCOMPLETE` for 258 inputs.

## Isolated bypasses

Exact anchors, replacements, original/applied digests, producer output and
restoration records accompany each row. No setup failures are credited.

| Bypass | Intended failing test | Outcome |
| --- | --- | --- |
| source-pin | `source_pin_refuses_coordinated_source_projection_edits` | EXPECTED_BYPASS_REJECTED |
| population | `unaccounted_yaml_cannot_silently_escape_the_manifest` | EXPECTED_BYPASS_REJECTED |
| review-decision | `test_review_decision_replays_git_baseline_and_rejects_weakened_law` | EXPECTED_BYPASS_REJECTED |

After byte-identical restoration, 11 native and 48 Python projection tests passed.
Separately, a comment-only governance input change was refused by the actual Cargo
build with `PROJECTION_SOURCE_DIGEST_MISMATCH`; restoring the original bytes passed.
That build-ingress fixture is not counted as a test execution or mutant kill.

## Open coverage and nonclaims

The complete-input native audit accounted for 1414 Rust sources,
771 governance YAML files and 9 reviewed bindings.
Its result remains `STATIC_INCOMPLETE`, with 1,405 unbound sources. Other existing
schema, ownership, path and obligation failures remain explicit in the raw audit.
New reviewed file bindings have no static finding; that does not discharge all
operational obligations or validate the other files. Earlier whole-corpus red gates
are not relabelled by these focused tests. Live providers and Linux remain unverified.

## Reproduction and retained inputs

Use `checkpoint_driver.py`, `mutation_driver.py` and `build_consumer_probe.py`
with the exact source above in an owned clean Windows linked worktree, configured
Python and installed MSVC Rust toolchain. Use new external output/target paths.
Apply only a journaled named mutation, inspect the exact changed anchor, then restore
byte-identically before the next case. Do not mutate the primary checkout.

`checkpoint/`, `python/` and `mutations/` retain raw output, producer receipts and
binary/tool/lockfile identities. `index.json` hashes the retained files.
The approximately 52 MB native stdin and compiled binaries stay external; their
digests are in the receipts. Regenerate the native input from the pinned Git objects
with the shipped input generator; no ambient-checkout census is substituted.
