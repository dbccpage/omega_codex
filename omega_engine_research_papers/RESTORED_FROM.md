# Restored from git history

AuthorityEffect: None. Restored 2026-12-30.

The 390 other files here are byte for byte those of `anomalon/omega_engine_research_papers` at commit `2e77d5539262f6c3f9330fbeb6355fbec0211a9f` (2026-12-09).

This is the historical package and it does not start on its own. `python -m omega_engine_research_papers` stops because `omega_engine_operads.domain`, which it imports, is no longer in the repository. It was not patched, so that it stays comparable with its source.

The maintained version is `omega_engine_applications/omega_codex_apps/codex_papers`. Use that one to build papers, through `/woland paper` or as described in the [paper build reference](../.claude/skills/woland/references/paper_build.md).

The fast gate (`pr_fast_gate.py`) leaves this folder out of its syntax check, lint and test selection, because the files are kept as sources and not as running code. One workflow, `.github/workflows/wdp-paper-contract.yml`, still names `tests/workbench` here directly. Those 23 tests pass.
