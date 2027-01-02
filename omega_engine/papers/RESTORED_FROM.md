# Restored from git history

AuthorityEffect: None. Restored 2026-12-30.

The 390 other files here are byte for byte those of `anomalon/omega_engine_research_papers` at commit `2e77d5539262f6c3f9330fbeb6355fbec0211a9f` (2026-12-09).

This is the historical package and it does not start on its own. `python -m omega_engine_research_papers` stops because `omega_engine_operads.domain`, which it imports, is no longer in the repository. It was not patched, so that it stays comparable with its source.

The maintained version is `omega_engine_applications/omega_codex_apps/codex_papers`. Use that one to build papers, through `/woland paper` or as described in the [paper build reference](../.claude/skills/woland/references/paper_build.md).

The fast gate (`pr_fast_gate.py`) leaves this folder out of its syntax check, lint and test selection, because the files are kept as sources and not as running code. One workflow, `.github/workflows/wdp-paper-contract.yml`, still names `tests/workbench` here directly. Those 23 tests pass.

## Rename, 2027-01-02

This folder was renamed `omega_engine/omega_engine_research_papers` ->
`omega_engine/papers` on 2027-01-02 (papers rename pass, base `3e09b193f`).
The rename commit is a pure `git mv` of all 391 files; the path/text rewire
that followed is a separate commit, listed in
`omega_engine/PAPERS_RENAME_CROSSWALK.md`. The provenance record above is
unchanged: it describes the package as restored, at the path it then had.
Python import names (`omega_engine_research_papers.*`) were deliberately
left as written in this pass, as were revision-pinned and historical
references; both are listed in the crosswalk.
