# Papers Rename Crosswalk

AuthorityEffect: None.

Rename, 2027-01-02: `omega_engine/omega_engine_research_papers` -> `omega_engine/papers`.
Base: `3e09b193f7f1eb48a5cf126aeb7f6f9c5bb477e1` (main, "del bundle (#2039)").
Branch: `arlo/oe-papers-rename`. Scope as commissioned: folder rename plus
path/text reference repair. Python import names and historical or
revision-pinned references were deliberately left frozen (see below).

## The move

| Old | New | Files | Form |
|---|---|---|---|
| `omega_engine/omega_engine_research_papers/` | `omega_engine/papers/` | 391 | one `git mv` commit, pure renames, 0 insertions / 0 deletions |

`omega_engine/papers/RESTORED_FROM.md` keeps its original provenance text
unchanged; a dated rename note was appended to it. Its claim of byte identity
with the 2026-12-09 source describes the package as restored, at the path it
then had.

## Repaired inside `papers/` (15 files)

Self-locators (path strings and `Path` segments naming the folder itself):

- `domain/models/republication_checklist.py` — `DEFAULT_SOURCE` and the
  `repo_root / "papers" / ...` candidate.
- `use_cases/gate_52/utils.py` — `SOURCE_REF`.
- `use_cases/workbench/catalog.py` — reference-sources root string.
- `infrastructure/workbench/repository_root.py` — root-probe segment.
- `tests/paper_iteration/test_ddc_engine_counterparts.py`,
  `tests/paper_iteration/test_gate_truth.py`,
  `tests/paper_review/test_checklist_yaml_catalog.py`,
  `use_cases/paper_review/stages/stages_0_to_3.py` — path segments.
- `use_cases/paper_review/fixtures/adversarial_loop/campaign.json` — 5 fixture paths.
- `use_cases/paper_review/README.md` — 4 command/manifest paths.
- `controllers/cli.py` — `prog="papers"`; `use_cases/paper_review_swarm.py` —
  package name in docstring and review banner.

`README.md`: title now (`papers`); the RFC 8785 module path was repointed to
`src/omega_engine_v0_runtime/crates/omega_symbol_game/src/jcs.rs` (verified
present; the `omega_symbol_game_runtime` crate is gone from
`omega_engine/crates_rs`), and the math-spine link now resolves to
`../../_kits/math_spine_specification.md` (verified in the index).

## `gate_truth.yaml` operations repairs (all targets verified present)

The gate table named every operations gate under a defunct prefix,
`omega_engine/omega_engine_operations/` — operations is a repo-root folder,
and the gates have since moved into its Clean Architecture subfolders:

| Was | Now |
|---|---|
| `omega_engine/omega_engine_operations/packet_gate.py` | `omega_engine_operations/domain/cicd/packet_gate.py` |
| `.../v1_contract_gate.ps1`, `.../v1_contract_gate.sh` | `omega_engine_operations/infrastructure/git_hooks/...` |
| `.../c2s2_pilot_contract_gate.ps1` | `omega_engine_operations/infrastructure/git_hooks/c2s2_pilot_contract_gate.ps1` |
| `.../install_git_hooks.ps1`, `.../install_git_hooks.sh` | `omega_engine_operations/infrastructure/git_hooks/...` |
| `.../receipt_truth_gate.py` | `omega_engine_operations/use_cases/cicd/receipt_truth_gate.py` |
| `.../test_receipt_truth_gate.py` | `omega_engine_operations/tests/cicd/test_receipt_truth_gate.py` |
| `.../rust_module_coverage.py` | `omega_engine_operations/use_cases/cicd/rust_module_coverage.py` |
| `.../rust_module_coverage_baseline.json` | `omega_engine_operations/infrastructure/baselines/rust_module_coverage_baseline.json` (the location the script's own `BASELINE` constant names) |
| `.../impacted_crates.py` | `omega_engine_operations/use_cases/cicd/impacted_crates.py` (canonical; `use_cases/impacted_crates.py` is its forwarding entrypoint) |
| `omega_engine_operations/use_cases/cicd/local_ci.py` (1 path, 2 `invoked_by`) | `omega_engine_operations/entrypoints/local_ci.py` |
| `.../lean_target_resolution_gate.py` | `omega_engine/papers/controllers/lean_target_resolution_gate.py` (the gate and its baseline live in papers, not operations) |
| discovery glob `omega_engine/omega_engine_operations/*_gate.*` | `omega_engine_operations/**/*_gate.*` |
| `.agents/skills/ooutwire/recommended_skills_to_build.md` | `omega_engine/moscow/operads/skills/ooutwire/recommended_skills_to_build.md` |

An amendment header in the YAML records this repointing; dated notes and
measurements inside the entries are unchanged.

## Repaired outside `papers/`

- `.agents/skills/woland/references/paper_build.md` and its `.claude` /
  `.codex` projections — `` `omega_engine_research_papers/` `` ->
  `` `omega_engine/papers/` ``; the three projections were byte-identical
  before the edit and remain byte-identical after it (md5 `8ac391604f34f684ccb6cdd63b0331c0`).
- `atlas/ANA-005-OPERADS/docs/epic_oe_oeatlas_001_*.md` and
  `epic_oe_oerpapers_001_*.md` — seam links repointed to
  `../../../../omega_engine/papers/...` (targets verified present in
  `papers/use_cases/`) and the proposed-test paths to `papers/tests/...`.

## Frozen, by class (left as written, deliberately)

- **Python import names inside papers** — 309 dotted occurrences of
  `omega_engine_research_papers.` in 103 files (imports, `importlib` strings,
  mock patch targets, `-m` invocations), plus the dotted references to
  `omega_engine_woland` (14 in 6 files), `omega_engine_operads` (3 in 2),
  `omega_engine_pfp` (6 in 6), `omega_engine_governance` (4 in 4),
  `omega_engine_operating_system` (1 in 1) and
  `omega_engine_operations` (24 in 24). Per the commissioned scope these are
  import machinery, not path/text references. The package did not start under
  its old name either (`RESTORED_FROM.md` records why); making it importable
  under a new name is a separate, larger decision.
- **Dated records inside papers** — `docs/republication_integration_2026-10-16.json`
  (the only file inside papers still carrying the slash form, 9 occurrences)
  and `docs/republication_gate_evidence_2026-10-16.json` (208 of the 210
  remaining `.agents/skills` occurrences inside papers).
- **Historical / snapshot trees outside** — of the slash-form references
  outside papers, the bulk sit in `omega_engine/moscow/operads/receipts/`
  and the mirrored `atlas/ANA-005-OPERADS/docs/` snapshots (171 files in
  each tree at census time). Receipts describe where files were at their
  revision; they are not locators.
- **Revision-pinned documents** — `omega_engine_operations/documentation/oeoperations/01, 02, 06, 07`
  link the package at `anomalon@911abc92053a...`; pinned URLs are historical
  constants, not locators (the #2038 AMBER class).
- **Named historical surfaces** — `omega_engine_operations/use_cases/cicd/pr_fast_gate.py`
  (`HISTORICAL_ROOTS`) and its test `tests/cicd/test_pr_fast_gate_historical_roots.py`;
  the wdp relocation provenance set (`omega_engine_applications/tests/test_wdp_reference_relocation.py`,
  `wdp_products/reference/source_provenance.json` and `README.md`), whose
  `destination` fields record where files were relocated *to* at that time.
- **Projections / rule texts** — `.agents/.claude/.codex` copies of
  `techne-documentation-manager/.../rl_python_runtime_and_environment_standards_01.md`
  and `AP_MD_022_axiom_lines_replace_failed_olean.md` (plus its
  `moscow/operads/encyclopedia` copy) name the package in quoted rule /
  remediation text, in module-invocation form.

## Severed (target gone from the repository; left as written)

- `.agents/skills/omega-paper-review-swarm/references/canonical_zenodo_republication_gate_prompt.md`
  — named by `papers/use_cases/paper_review/README.md` and by the dated
  evidence file. No file by that name exists anywhere in the tree.
- `.agents/skills/rip-oeags/SKILL.md:69` — the `invoked_by` of the c2s2 gate
  entry in `gate_truth.yaml`. The skill is gone.
- `omega_engine_operations/references/adversarial_receipt_audit.md` and
  `.../lean_target_repair_findings.md` — named in `gate_truth.yaml` notes
  (with the defunct prefix). No files by those names exist.
- `omega_engine_operations/tests/lean_application/test_baseline_compare.py`
  — named by `papers/use_cases/mechanization/injection_testing.md`. Gone.
- `omega_engine_operations/tests/fixtures/paper_repair/001_time_historical_lf.md`
  — named by `papers/use_cases/paper_iteration/paper_repair_tent_v1.py`. Gone.
- `gate_truth.yaml`'s `omega_engine/lean4/...` entries
  (`scripts/lean_gate_audit.py`, `scripts/lean_gate_policy.json`,
  `lakefile.lean`) — the whole `omega_engine/lean4` tree is gone and the
  audit script is not found under `fm/lean`. Left for a separate ruling;
  not silently remapped.

## Live-code residuals (not repaired; need a ruling)

- `omega_engine/moscow/woland/infrastructure/claim_hygiene_runtime.py` —
  `_PAPER_PREFLIGHT = "omega_engine_research_papers/use_cases/paper_iteration/paper_preflight.py"`
  is a cross-repo key: it is matched against a sibling Anomalon runtime
  root and against `codex_research_package()` (which resolves
  `atlas/research` in a sibling checkout and registers it under the
  historical import name). The preflight file it names is at
  `omega_engine/papers/use_cases/paper_iteration/paper_preflight.py` in
  this repo, but rewriting the key here alone would desynchronise the seam.
- `omega_engine_applications/omega_codex_apps/codex_papers/` — the
  maintained duplicate of this package carries the same stale
  self-references (its own `SOURCE_REF`, path segments, and a runtime-root
  probe for `omega_engine_research_papers/__main__.py` in the Woland
  runtime checkout it drives). It was not renamed or rewired by this pass;
  it needs its own decision, the same one papers needed.
- Coverage fence: the line-level census covered the sparse-materialised
  trees (`.agents`, `.claude`, `.codex`, `apps`, `atlas/ANA-005-OPERADS`,
  `omega_engine`, `omega_engine_applications`, `omega_engine_operations`,
  `src`). A `git grep` over the full tracked tree found 456 files outside
  papers still carrying the old name; every slash-form file among them
  outside the receipt/snapshot trees is classified above (17 files remain
  after this pass, all frozen or severed classes). Dotted-only occurrences
  in unmaterialised trees (atlas, dag, experiments, fm) are D-pass debt,
  as with the Side Quest pass.

## Verification

- Rename commit: 391 files, 0 insertions, 0 deletions (pure rename).
- Every repaired gate/self/skill target path exists in the tree (16 of 16
  checked, including the baseline JSON and the math-spine link target).
- `gate_truth.yaml` re-parsed with PyYAML after edits; `campaign.json`
  re-parsed as JSON; the 9 edited `.py` files pass `py_compile`.
- `tests/paper_iteration/test_gate_truth.py` — pytest is not installed in
  this VM, so its three assertions (file exists at the renamed path, YAML
  parses, non-empty) were replicated directly against the renamed tree and
  pass. The test's own path segment was updated, so it will exercise the
  new location where pytest exists.
- Post-pass grep inside papers: the old slash form survives in exactly one
  file (the dated integration record, frozen above); the defunct
  `omega_engine/omega_engine_operations` prefix survives only in the
  amendment header and the two severed `references/` notes.

## Merge order

After PR #2038 (Side Quest). This branch touches
`.agents/skills/woland/references/paper_build.md`, which #2038 does not,
and no file in `omega_engine_operations` — but main and the open OE
branches are moving quickly, so re-pin and re-check the changed-file list
before merging.

## Corrective pass, 2027-01-02 (AMBER review of PR #2040)

Main was merged into this branch at `defab361a` (includes the #2038 squash
`3519fd959` and #2041) with **zero conflicts** — the not-mergeable state
came from #2038's `omega_engine_applications` -> `apps/` move and
`.agents` deletions, neither of which overlaps this branch's files.
(Note: the `codex_papers` residual above now lives at
`apps/omega_codex_apps/codex_papers/`.)

The review's central caution was sustained: several first-pass repairs
used `papers/` where the consuming code resolves from the repository
root. Each consumer's root was inspected; corrections and confirmations:

| Consumer | Root evidence | Disposition |
|---|---|---|
| `use_cases/paper_review/stages/stages_0_to_3.py` preflight locator | `repo_root` is the `.git` ancestor (true repo root); its fallback branch is `repo_root / "omega_engine_operations"` | **Fixed:** `repo_root / "omega_engine" / "papers" / ...` |
| `fixtures/adversarial_loop/campaign.json` (5 paths) and `use_cases/paper_review/README.md` commands | README's own contract: "From the repository root", "Each source uses a canonical repository-relative path" | **Fixed:** `omega_engine/papers/...` throughout |
| ANA-005-OPERADS epic docs (proposed test file + pytest lines) | Documents address the tree repository-relatively (seam links are `../../../../omega_engine/...`) | **Fixed:** `omega_engine/papers/tests/...` |
| `republication_checklist.py` `DEFAULT_SOURCE`, `gate_52/utils.py` `SOURCE_REF` | Reference strings (catalog source metadata; audit `source` field), never opened as paths | **Set to canonical repository-relative:** `omega_engine/papers/domain/models/republication_checklist.yaml` |
| `republication_checklist.py` candidate path; `infrastructure/workbench/repository_root.py` probe; `use_cases/workbench/catalog.py` `REFERENCE_SOURCES` | Root is `omega_engine/` by construction: `this_dir.parents[2]`, and `locate_repository_root` returns the ancestor containing `papers/infrastructure/workbench/reference_sources` | `papers/...` form **correct as first written**, unchanged |
| Tests' `Path(__file__).resolve().parents[3]` (`test_gate_truth.py`, `test_ddc_engine_counterparts.py`, `test_checklist_yaml_catalog.py`) | Resolves to `omega_engine/` both before and after the rename (the folder depth did not change) | Segments **correct**, unchanged |

**Campaign snapshot digest (review P1, sustained and repaired).** The
digest contract was checked, not assumed: `ReviewBundle.snapshot_sha256`
hashes the canonical JSON of `{schema_version, root_paper_ids, papers,
sources, claims}` — path strings are digest inputs. Recomputing with the
model's own code over the pre-rename fixture reproduces its stored digest
`a0aedcf0...` exactly; over the first-pass `papers/` edit it does not
(`ae7e3109...`), so that edit had staled the fixture. After the
repository-relative correction the digest was recomputed
(`76e933ddf1fdc952335621d93a246a3c91d38dc97cc8305c234212164be8b5c5`) and
all six `snapshot_sha256` bindings in the fixture (evidence, challenge,
response, recheck, coverage records) were updated to it, following the
fixture's own documented repair procedure. The source content digests
are unchanged and re-verified (`paper.md` `51bee47e...`, `argument.md`
`47015b0d...`), and the corrected fixture re-validates through
`ReviewBundle.from_dict`. No test hardcodes the old digest.

**Gate targets re-verified against the merged tree:** 14 of 17 file
paths named in `gate_truth.yaml` exist; the 3 absent are the severed
`omega_engine/lean4` pair (listed above) and
`omega_engine_university/omega_research/programs/omega_engine_auto_allo_p.md`,
which appears only as a line-505 citation inside dated gate notes —
a provenance citation, not a locator, left as written.
