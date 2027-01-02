"""Step 6 — prompt-bound iteration, durable resume, maintenance kinds."""

from __future__ import annotations

from pathlib import Path

import pytest

try:
    from omega_contract_core.kinds import AuthorityEffect
    from omega_pipelines.prompt_improvement import PromptImprovementPipeline
    from omega_pipelines.research_iteration import (
        AgentIdentity,
        AgentRole,
        IterationState,
        LandingReceipt,
        OmegaResearchIterationPipeline,
        OutcomeKind,
    )
    from omega_runtimes.durable_resume_store import DurableResumeStore
    from omega_runtimes.maintenance_runner import TrustedMaintenanceRunner
except ImportError:
    pytestmark = pytest.mark.skip(reason="Legacy omega_pipelines not present")


def test_prompt_receipt_bound_without_raw_text(tmp_path: Path) -> None:
    pipe = PromptImprovementPipeline()
    receipt = pipe.improve("Must A.\nBuild B.", include_text=False)
    pipeline = OmegaResearchIterationPipeline()
    pipeline.bind_prompt_receipt(
        job_id="a" * 64,
        prompt_receipt_sha256=receipt.receipt_sha256,
    )
    assert pipeline.prompt_receipt_for("a" * 64) == receipt.receipt_sha256
    # No raw text stored on pipeline
    assert "Must A" not in repr(pipeline._prompt_receipt_refs)


def test_durable_resume_survives_restart(tmp_path: Path) -> None:
    store = DurableResumeStore(tmp_path / "run")
    store.put("job1", "b" * 64, {"state": "candidate", "job_id": "job1"})
    store2 = DurableResumeStore(tmp_path / "run")
    assert store2.get("job1", "b" * 64)["state"] == "candidate"
    collided = store2.get("job1", "c" * 64)
    assert collided["refusal"] == "HASH_COLLISION"


def test_maintenance_outcome_kind_for_paper(tmp_path: Path) -> None:
    paper = tmp_path / "001_p.md"
    paper.write_text("# P\n", encoding="utf-8")
    pipeline = OmegaResearchIterationPipeline()
    outcome = pipeline.run_paper(
        paper,
        output_root=tmp_path / "out",
        use_full_protocol=True,
        prefer_pilot_profile=False,
        producer_provider_id="openai",
        producer_model_id="gpt-p",
        adversary_provider_id="anthropic",
        adversary_model_id="claude-a",
    )
    assert outcome.paper is not None
    landing = LandingReceipt(
        solution_or_proposal_id=outcome.paper.run_id,
        source_sha256=outcome.paper.source_sha256,
        candidate_sha256=outcome.paper.candidate_sha256,
        base_revision="base",
        landed_revision="land",
        changed_paths=("001_p.md",),
        actor_host_identity="host",
        authority_effect=AuthorityEffect.None_,
    )
    assert pipeline.accept_landing(landing).state is IterationState.LANDED
    runner = TrustedMaintenanceRunner(
        commands=(("true",),),
        _forced_results=[(0, b"ok", b"")],
        runner_identity=AgentIdentity(
            provider_id="host",
            model_id="ci",
            agent_id="maint",
            role=AgentRole.MAINTENANCE,
        ),
    )
    out1, rec1 = pipeline.run_maintenance(landing, runner)
    assert rec1 is not None
    assert out1.kind is OutcomeKind.PAPER
    assert pipeline._maintenance_calls == 1
    out2, rec2 = pipeline.run_maintenance(landing, runner)
    assert pipeline._maintenance_calls == 1
    assert rec2 is not None


def test_no_maintenance_before_landing(tmp_path: Path) -> None:
    pipeline = OmegaResearchIterationPipeline()
    landing = LandingReceipt(
        solution_or_proposal_id="x",
        source_sha256="a" * 64,
        candidate_sha256="b" * 64,
        base_revision="b",
        landed_revision="l",
        changed_paths=("f.md",),
        actor_host_identity="h",
    )
    runner = TrustedMaintenanceRunner(
        commands=(("true",),),
        _forced_results=[(0, b"", b"")],
        runner_identity=AgentIdentity(
            provider_id="host",
            model_id="ci",
            agent_id="maint",
            role=AgentRole.MAINTENANCE,
        ),
    )
    out, rec = pipeline.run_maintenance(landing, runner)
    assert rec is None
    assert out.refusal_code is not None
    assert pipeline._maintenance_calls == 0
