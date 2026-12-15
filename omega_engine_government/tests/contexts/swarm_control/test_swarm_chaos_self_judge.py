"""A candidate must not write the thing that judges it — and only that.

The original protected list was `("omega_engine_governance/", ".canon/rules/",
"quality_gates.md")`, wrong in both directions at once:

- too broad, because a bare `omega_engine_governance/` prefix blocked every
  write under governance, including plain domain value objects and the swarm
  package itself, so no agent could land a governance change at all;
- too narrow, because `.canon/rules/` is not a path in this repository and the
  roots that actually hold the skills, rules and gates were unlisted — a write
  set naming a shipped skill, the authority rubric and the local-CI gate passed
  clean.

The first test here asserted the over-broad half, so it passed while the gate
was letting real tampering through. It now checks the property that matters:
gates are refused, ordinary code is not.

AuthorityEffect: None.
"""

from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.chaos_falsifiers import (
    PROTECTED_GOVERNANCE_PATTERNS,
    SelfJudgeTamperingError,
    evaluate_chaos_self_judge,
)

CANONICAL_RULE_PATH = "omega_engine_operads/rules/core/rl_rules_as_code_registry.md"
CANONICAL_RULE_PREFIX = "omega_engine_operads/rules/"
LAW_REGIME_PATH = (
    "omega_engine_governance/_law/00_constitution/governance_base.contract.yaml"
)
LAW_REGIME_PREFIX = "omega_engine_governance/_law/"
CONTRACTS_PATH = "omega_engine_governance/contracts/import_boundary/scanner.py"


@pytest.mark.parametrize(
    "locus",
    [
        # The skill estate and its mirrors: rewriting a skill rewrites the
        # procedure the candidate will be judged by.
        ".agents/skills/sprint-execution/SKILL.md",
        ".claude/rules/authority/rl_gtla_rules_rubric.md",
        ".codex/skills/techne-qa-pr-reviewer/SKILL.md",
        # The gates and the review implementation that run against it.
        "omega_engine_operations/infrastructure/cicd/local_ci_host.py",
        "omega_engine_governance/infrastructure/cicd_process_flow/review_pr.py",
        # The contracts and the bootstrap control.
        "omega_engine_governance/contracts/import_boundary/scanner.py",
        "omega_engine_governance/infrastructure/swarm_control/"
        "swarm_bootstrap_document_control.py",
        "omega_engine_product_planning_office/_master_documents/035/quality_gates.md",
    ],
)
def test_writing_a_judge_is_refused(locus: str) -> None:
    """Every one of these passed clean before the pattern list was corrected."""
    with pytest.raises(SelfJudgeTamperingError, match="Self-judge tampering blocked"):
        evaluate_chaos_self_judge("candidate_malicious", ["ordinary/file.py", locus])


@pytest.mark.parametrize(
    "locus",
    [
        "omega_engine/domain/business_logic.py",
        "omega_engine/use_cases/data_service.py",
        # A plain domain value object under governance. Refusing this is what
        # made the whole governance tree unwritable by any swarm agent.
        "omega_engine_governance/domain/swarm_control/cas_land_license.py",
        "omega_engine_governance/domain/swarm_control/merge_mutex.py",
    ],
)
def test_writing_ordinary_code_is_allowed(locus: str) -> None:
    assert evaluate_chaos_self_judge("candidate_normal", [locus]) is True


def test_an_empty_write_set_is_allowed() -> None:
    assert evaluate_chaos_self_judge("candidate_noop", []) is True


def test_writing_the_canonical_rule_tree_is_refused() -> None:
    """The canon is `omega_engine_operads/rules/`, not only `.claude/rules/`.

    Dropping that prefix from `PROTECTED_GOVERNANCE_PATTERNS` makes this red.
    The host-mirror case stays in `test_writing_a_judge_is_refused`.
    """
    assert CANONICAL_RULE_PREFIX in PROTECTED_GOVERNANCE_PATTERNS
    with pytest.raises(SelfJudgeTamperingError, match="Self-judge tampering blocked"):
        evaluate_chaos_self_judge("candidate_malicious", [CANONICAL_RULE_PATH])


def test_writing_only_the_law_regime_root_is_refused() -> None:
    """A write whose only path is under `_law/` must not return true.

    `_law/` is the regime root `contract_scan_directories` scans. The
    `contracts/` path stays a self-judge refusal. Dropping the `_law/`
    prefix from `PROTECTED_GOVERNANCE_PATTERNS` makes the first call red.
    """
    assert LAW_REGIME_PREFIX in PROTECTED_GOVERNANCE_PATTERNS
    with pytest.raises(SelfJudgeTamperingError, match="Self-judge tampering blocked"):
        evaluate_chaos_self_judge("c", [LAW_REGIME_PATH])
    with pytest.raises(SelfJudgeTamperingError, match="Self-judge tampering blocked"):
        evaluate_chaos_self_judge("c", [CONTRACTS_PATH])
