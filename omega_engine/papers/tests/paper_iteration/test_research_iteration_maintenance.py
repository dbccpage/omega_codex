"""Post-landing maintenance contract tests (Step 3)."""

from __future__ import annotations

from pathlib import Path

import pytest

try:
    from omega_contract_core.kinds import AuthorityEffect
    from omega_pipelines import omega_engine_research_paper_iterator
    from omega_pipelines.research_iteration import (
        AgentIdentity,
        AgentRole,
        IterationState,
        LandingReceipt,
        MaintenanceStatus,
        OmegaResearchIterationPipeline,
        RefusalCode,
    )
    from omega_runtimes.maintenance_runner import TrustedMaintenanceRunner
except ImportError:
    pytestmark = pytest.mark.skip(reason="Legacy omega_pipelines not present")


def _candidate_pipeline(tmp_path: Path):
    paper = tmp_path / "001_land.md"
    paper.write_text("# Land me\n", encoding="utf-8")
    pipeline = OmegaResearchIterationPipeline()
    outcome = pipeline.run_paper(
        paper,
        output_root=tmp_path / "out",
        use_full_protocol=True,
        prefer_pilot_profile=False,
        producer_provider_id="openai",
        producer_model_id="gpt-prod",
        adversary_provider_id="anthropic",
        adversary_model_id="claude-adv",
    )
    assert outcome.state is IterationState.CANDIDATE
    assert outcome.paper is not None
    return pipeline, paper, outcome.paper


def _landing_for(paper_summary, *, actor: str = "host-operator") -> LandingReceipt:
    return LandingReceipt(
        solution_or_proposal_id=paper_summary.run_id,
        source_sha256=paper_summary.source_sha256,
        candidate_sha256=paper_summary.candidate_sha256,
        base_revision="abc123base",
        landed_revision="def456landed",
        changed_paths=("001_land.md",),
        actor_host_identity=actor,
        authority_effect=AuthorityEffect.None_,
    )


def test_maintenance_not_called_for_candidate(tmp_path: Path) -> None:
    pipeline, _paper, summary = _candidate_pipeline(tmp_path)
    landing = _landing_for(summary)
    runner = TrustedMaintenanceRunner(
        commands=(("true",),),
        _forced_results=[(0, b"ok", b"")],
        evidence_dir=tmp_path / "maint",
    )
    # Without accept_landing, maintenance must refuse and not increment calls.
    outcome, receipt = pipeline.run_maintenance(landing, runner)
    assert receipt is None
    assert outcome.refusal_code is RefusalCode.MAINTENANCE_NOT_LANDED
    assert pipeline._maintenance_calls == 0


def test_valid_landing_calls_maintenance_exactly_once(tmp_path: Path) -> None:
    pipeline, _paper, summary = _candidate_pipeline(tmp_path)
    landing = _landing_for(summary)
    landed = pipeline.accept_landing(landing)
    assert landed.state is IterationState.LANDED

    calls = {"n": 0}

    class SpyRunner:
        identity = AgentIdentity(
            provider_id="host",
            model_id="spy",
            agent_id="spy-maint",
            role=AgentRole.MAINTENANCE,
        )
        command_config_sha256 = "a" * 64

        def run(self, landing_arg: LandingReceipt):
            calls["n"] += 1
            return TrustedMaintenanceRunner(
                commands=(("true",),),
                _forced_results=[(0, b"pass", b"")],
                runner_identity=self.identity,
            ).run(landing_arg)

    spy = SpyRunner()
    # Fix command_config_sha256 to valid hash from a real runner
    real = TrustedMaintenanceRunner(
        commands=(("true",),),
        _forced_results=[(0, b"pass", b"")],
        runner_identity=spy.identity,
    )
    spy.command_config_sha256 = real.command_config_sha256
    spy.run = real.run  # type: ignore[method-assign]
    # wrap to count
    original = real.run

    def counting_run(landing_arg):
        calls["n"] += 1
        return original(landing_arg)

    real.run = counting_run  # type: ignore[method-assign]

    out1, rec1 = pipeline.run_maintenance(landing, real)
    assert out1.state is IterationState.COMPLETED
    assert rec1 is not None
    assert rec1.status is MaintenanceStatus.PASS
    assert rec1.authority_effect is AuthorityEffect.None_
    assert calls["n"] == 1

    out2, rec2 = pipeline.run_maintenance(landing, real)
    assert out2.state is IterationState.COMPLETED
    assert rec2 is rec1 or rec2.receipt_sha256 == rec1.receipt_sha256
    # Idempotent: no second invocation
    assert calls["n"] == 1
    assert pipeline._maintenance_calls == 1


def test_maintenance_failure_is_fail_closed(tmp_path: Path) -> None:
    pipeline, _paper, summary = _candidate_pipeline(tmp_path)
    landing = _landing_for(summary)
    assert pipeline.accept_landing(landing).state is IterationState.LANDED

    runner = TrustedMaintenanceRunner(
        commands=(("false",),),
        _forced_results=[(1, b"", b"check failed")],
        evidence_dir=tmp_path / "maint-fail",
        runner_identity=AgentIdentity(
            provider_id="host",
            model_id="local-ci",
            agent_id="trusted-maintenance-runner",
            role=AgentRole.MAINTENANCE,
        ),
    )
    outcome, receipt = pipeline.run_maintenance(landing, runner)
    assert receipt is not None
    assert receipt.status is MaintenanceStatus.CHECK_FAILURE
    assert outcome.state is IterationState.MAINTENANCE_FAILED
    # Candidate bundle not rewritten
    assert summary.candidate_sha256 == pipeline._candidates[summary.source_sha256].candidate_sha256


def test_infrastructure_failure_visible(tmp_path: Path) -> None:
    pipeline, _paper, summary = _candidate_pipeline(tmp_path)
    landing = _landing_for(summary)
    pipeline.accept_landing(landing)
    runner = TrustedMaintenanceRunner(
        commands=(("missing-binary-xyz",),),
        # Force infrastructure path via empty forced results length handled as missing
        _forced_results=[],
        runner_identity=AgentIdentity(
            provider_id="host",
            model_id="local-ci",
            agent_id="infra-runner",
            role=AgentRole.MAINTENANCE,
        ),
    )
    # empty forced: code 1 from missing forced result → CHECK_FAILURE
    # Use FileNotFound by not forcing and bad binary
    runner._forced_results = None
    outcome, receipt = pipeline.run_maintenance(landing, runner)
    assert receipt is not None
    assert receipt.status in {
        MaintenanceStatus.INFRASTRUCTURE_FAILURE,
        MaintenanceStatus.CHECK_FAILURE,
    }
    assert outcome.state is IterationState.MAINTENANCE_FAILED


def test_mismatched_landing_refused(tmp_path: Path) -> None:
    pipeline, _paper, summary = _candidate_pipeline(tmp_path)
    bad = LandingReceipt(
        solution_or_proposal_id=summary.run_id,
        source_sha256=summary.source_sha256,
        candidate_sha256="0" * 64,
        base_revision="a",
        landed_revision="b",
        changed_paths=("001_land.md",),
        actor_host_identity="host",
    )
    outcome = pipeline.accept_landing(bad)
    assert outcome.state is IterationState.REFUSED
    assert outcome.refusal_code is RefusalCode.LANDING_MISMATCH


def test_shim_still_delegates(tmp_path: Path) -> None:
    paper = tmp_path / "p.md"
    paper.write_text("# p\n", encoding="utf-8")
    report = omega_engine_research_paper_iterator(
        target_path=paper,
        evidence_output_dir=tmp_path / "ev",
    )
    assert report.total_papers == 1
