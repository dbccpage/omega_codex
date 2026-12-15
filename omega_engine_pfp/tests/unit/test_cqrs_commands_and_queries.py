"""test_cqrs_commands_and_queries.py — Unit Tests for CQRS Commands, Queries, DTOs, and DomainEventDispatcher.

AuthorityEffect: None.
Verifies:
1. DomainEventDispatcherPort contract and InMemoryEventDispatcher adapter.
2. Typed Command DTOs and Command Handlers (state mutation, event emission).
3. Typed Query DTOs and Query Handlers (read-only, projection, zero event emission).
4. DTO immutability (frozen dataclass enforcement).
"""

from __future__ import annotations

import dataclasses
import pytest

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_pfp.domain.events import (
    CorpusFrozenEvent,
    DomainEvent,
    ObstructionEliminatedEvent,
    RunRootCreatedEvent,
    TurnExecutedEvent,
)
from omega_engine_pfp.domain.ports.event_dispatcher import DomainEventDispatcherPort
from omega_engine_pfp.infrastructure.adapters.event_dispatcher import InMemoryEventDispatcher
from omega_engine_pfp.use_cases.commands import (
    CommandDTO,
    CreateCodeChangeProposalCommand,
    CreateCodeChangeProposalCommandHandler,
    CreateCodeChangeProposalResult,
    CreateTurnCommand,
    CreateTurnCommandHandler,
    CreateTurnResult,
    DriveTurnCommand,
    DriveTurnCommandHandler,
    DriveTurnResult,
    EliminateObstructionCommand,
    EliminateObstructionCommandHandler,
    ExecuteStagePipelineCommand,
    ExecuteStagePipelineCommandHandler,
    FinalizeCodeChangeRunCommand,
    FinalizeCodeChangeRunCommandHandler,
    FinalizeCodeChangeRunResult,
    FreezeCorpusCommand,
    FreezeCorpusCommandHandler,
    IntakeResearchSourcesCommand,
    IntakeResearchSourcesCommandHandler,
    SubmitCandidateCommand,
    SubmitCandidateCommandHandler,
    SubmitCandidateResult,
    SubmitPatchCandidateCommand,
    SubmitPatchCandidateCommandHandler,
    SubmitPatchCandidateResult,
)
from omega_engine_pfp.use_cases.queries import (
    CompilePromptQuery,
    CompilePromptQueryHandler,
    CompilePromptResult,
    EvaluateCandidateQuery,
    EvaluateCandidateQueryHandler,
    EvaluateCertifiedLadderQuery,
    EvaluateCertifiedLadderQueryHandler,
    EvaluateCoboundaryScoreQuery,
    EvaluateCoboundaryScoreQueryHandler,
    EvaluatePatchGatesQuery,
    EvaluatePatchGatesQueryHandler,
    ProblemRunnerQuery,
    ProblemRunnerQueryHandler,
    QueryDTO,
    VerifyContractsQuery,
    VerifyContractsQueryHandler,
    VerifyResearchClaimQuery,
    VerifyResearchClaimQueryHandler,
)


# ==============================================================================
# 1. Event Dispatcher Port & Adapter Tests
# ==============================================================================


def test_in_memory_event_dispatcher_contract():
    dispatcher = InMemoryEventDispatcher()
    assert isinstance(dispatcher, DomainEventDispatcherPort)

    received_turn_events: list[TurnExecutedEvent] = []
    received_all_events: list[DomainEvent] = []

    dispatcher.register_handler(
        TurnExecutedEvent, lambda e: received_turn_events.append(e)  # type: ignore[arg-type]
    )
    dispatcher.register_handler(
        DomainEvent, lambda e: received_all_events.append(e)
    )

    ev1 = TurnExecutedEvent(task_id="t1", step_id="s1", purity=0.9, verdict="Accepted")
    ev2 = CorpusFrozenEvent(corpus_id="c1", digest="abc123")

    dispatcher.dispatch(ev1)
    dispatcher.dispatch(ev2)

    assert len(dispatcher.dispatched_events) == 2
    assert len(received_turn_events) == 1
    assert received_turn_events[0].task_id == "t1"
    assert len(received_all_events) == 2

    # Test clear
    dispatcher.clear()
    assert len(dispatcher.dispatched_events) == 0


def test_event_dispatcher_validation_errors():
    dispatcher = InMemoryEventDispatcher()
    with pytest.raises(TypeError, match="Expected DomainEvent"):
        dispatcher.dispatch("not_an_event")  # type: ignore[arg-type]

    with pytest.raises(TypeError, match="event_type must be a subclass of DomainEvent"):
        dispatcher.register_handler(str, lambda e: None)  # type: ignore[arg-type]

    with pytest.raises(TypeError, match="handler must be callable"):
        dispatcher.register_handler(TurnExecutedEvent, "not_callable")  # type: ignore[arg-type]


# ==============================================================================
# 2. Command DTOs and Handlers Tests
# ==============================================================================


def test_command_dto_immutability():
    cmd = CreateTurnCommand(task_id="t1", prompt="solve this")
    assert isinstance(cmd, CommandDTO)
    with pytest.raises(dataclasses.FrozenInstanceError):
        cmd.task_id = "t2"  # type: ignore[misc]


def test_drive_turn_command_handler_success():
    class MockUseCase:
        def execute_step(self, **kwargs):
            from types import SimpleNamespace
            state = SimpleNamespace(task_id="task_pfp_1", step_id="step_1", current_phi1=0.85)
            return Ok((state, "digest_hex_123"))

    dispatcher = InMemoryEventDispatcher()
    handler = DriveTurnCommandHandler(use_case=MockUseCase(), event_dispatcher=dispatcher)  # type: ignore[arg-type]
    cmd = DriveTurnCommand()
    res = handler.handle(cmd)

    assert res.is_ok
    result: DriveTurnResult = res.unwrap()
    assert result.status == "Accepted"
    assert result.receipt_digest == "digest_hex_123"
    assert not result.quarantined

    # Event dispatched
    assert len(dispatcher.dispatched_events) == 1
    ev = dispatcher.dispatched_events[0]
    assert isinstance(ev, TurnExecutedEvent)
    assert ev.task_id == "task_pfp_1"
    assert ev.purity == 0.85


def test_drive_turn_command_handler_quarantine():
    class MockQuarantineUseCase:
        def execute_step(self, **kwargs):
            return Err(Refusal(code="QUARANTINED", message="Immune quarantine active"))

    dispatcher = InMemoryEventDispatcher()
    handler = DriveTurnCommandHandler(use_case=MockQuarantineUseCase(), event_dispatcher=dispatcher)  # type: ignore[arg-type]
    cmd = DriveTurnCommand()
    res = handler.handle(cmd)

    assert res.is_ok
    result: DriveTurnResult = res.unwrap()
    assert result.status == "Quarantined"
    assert result.quarantined is True
    assert result.refusal is not None
    assert result.refusal.code == "QUARANTINED"
    # No TurnExecutedEvent dispatched on refusal
    assert len(dispatcher.dispatched_events) == 0


def test_create_turn_command_handler():
    dispatcher = InMemoryEventDispatcher()
    handler = CreateTurnCommandHandler(event_dispatcher=dispatcher)
    cmd = CreateTurnCommand(task_id="t_100", prompt="Prove holonomy vanishing", candidate_budget=6)
    result = handler.handle(cmd)

    assert isinstance(result, CreateTurnResult)
    assert result.task_id == "t_100"
    assert result.prompt == "Prove holonomy vanishing"
    assert result.run_root_id

    # Verify event
    assert len(dispatcher.dispatched_events) == 1
    ev = dispatcher.dispatched_events[0]
    assert isinstance(ev, RunRootCreatedEvent)
    assert ev.task_id == "t_100"
    assert ev.candidate_budget == 6


def test_submit_candidate_command_handler():
    handler = SubmitCandidateCommandHandler()
    cmd = SubmitCandidateCommand(run_root_id="root_1", candidate_id="cand_1", content="verdict: PASS")
    result = handler.handle(cmd)

    assert isinstance(result, SubmitCandidateResult)
    assert result.success is True
    assert result.candidate_id == "cand_1"

    # Missing fields validation
    with pytest.raises(ValueError, match="run_root_id and candidate_id are required"):
        handler.handle(SubmitCandidateCommand(run_root_id="", candidate_id="cand_1"))


def test_code_change_commands():
    # 1. Create Proposal
    prop_handler = CreateCodeChangeProposalCommandHandler()
    prop_cmd = CreateCodeChangeProposalCommand(
        proposal_id="p1", target_file="foo.py", diff_content="+def hello(): pass\n"
    )
    prop_res = prop_handler.handle(prop_cmd)
    assert isinstance(prop_res, CreateCodeChangeProposalResult)
    assert prop_res.proposal_id == "p1"
    assert prop_res.is_valid is True

    # 2. Submit Patch
    patch_handler = SubmitPatchCandidateCommandHandler()
    patch_cmd = SubmitPatchCandidateCommand(session_id="s1", patch_id="pt1", diff_content="+")
    patch_res = patch_handler.handle(patch_cmd)
    assert isinstance(patch_res, SubmitPatchCandidateResult)
    assert patch_res.status == "Submitted"

    # 3. Finalize Run
    fin_handler = FinalizeCodeChangeRunCommandHandler()
    fin_cmd = FinalizeCodeChangeRunCommand(session_id="s1", commit_message="feat: new feature")
    fin_res = fin_handler.handle(fin_cmd)
    assert isinstance(fin_res, FinalizeCodeChangeRunResult)
    assert fin_res.session_id == "s1"
    assert len(fin_res.receipt_digest) == 64


def test_eliminate_obstruction_and_freeze_corpus_commands():
    dispatcher = InMemoryEventDispatcher()

    # Obstruction Elimination
    obs_handler = EliminateObstructionCommandHandler(event_dispatcher=dispatcher)
    obs_cmd = EliminateObstructionCommand(artifact_id="art_1", obstruction_id="obs_99")
    obs_res = obs_handler.handle(obs_cmd)
    assert obs_res.eliminated is True
    assert obs_res.obstruction_id == "obs_99"
    assert any(isinstance(e, ObstructionEliminatedEvent) for e in dispatcher.dispatched_events)

    # Freeze Corpus
    corpus_handler = FreezeCorpusCommandHandler(event_dispatcher=dispatcher)
    corpus_cmd = FreezeCorpusCommand(corpus_id="corp_1", dataset_paths=("data/a.json", "data/b.json"))
    corpus_res = corpus_handler.handle(corpus_cmd)
    assert corpus_res.corpus_id == "corp_1"
    assert len(corpus_res.digest) == 64
    assert any(isinstance(e, CorpusFrozenEvent) for e in dispatcher.dispatched_events)


def test_intake_and_pipeline_commands():
    # Intake Research Sources
    intake_handler = IntakeResearchSourcesCommandHandler()
    intake_cmd = IntakeResearchSourcesCommand(
        source_queue=("https://arxiv.org/abs/1", "   ", "https://arxiv.org/abs/2"),
        objective="Analyze cohomological invariants",
    )
    intake_res = intake_handler.handle(intake_cmd)
    assert intake_res.admitted_count == 2
    assert intake_res.rejected_count == 1

    # Execute Stage Pipeline
    pipe_handler = ExecuteStagePipelineCommandHandler()
    pipe_cmd = ExecuteStagePipelineCommand(
        pipeline_name="c001_pipeline",
        stages=("syntax_check", "exact_solver", "pfp_eval"),
    )
    pipe_res = pipe_handler.handle(pipe_cmd)
    assert pipe_res.completed is True
    assert len(pipe_res.stage_receipts) == 3


# ==============================================================================
# 3. Query DTOs and Handlers Tests
# ==============================================================================


def test_query_dto_immutability():
    q = EvaluatePatchGatesQuery(patch_id="p100", diff_content="")
    assert isinstance(q, QueryDTO)
    with pytest.raises(dataclasses.FrozenInstanceError):
        q.patch_id = "p200"  # type: ignore[misc]


def test_compile_prompt_query():
    handler = CompilePromptQueryHandler()
    res = handler.handle(CompilePromptQuery())
    assert isinstance(res, CompilePromptResult)
    assert res.is_valid is True
    assert res.prompt_artifact == {"compiled": True}


def test_evaluate_candidate_query():
    handler = EvaluateCandidateQueryHandler()
    # Admissible descent
    res_pass = handler.handle(
        EvaluateCandidateQuery(candidate_id="c1", initial_mass=10.0, final_mass=4.0)
    )
    assert res_pass.is_admissible is True
    assert res_pass.efficiency == pytest.approx(0.6)
    assert res_pass.kill_reason == "None"

    # Non-descent kill
    res_kill = handler.handle(
        EvaluateCandidateQuery(candidate_id="c2", initial_mass=4.0, final_mass=8.0)
    )
    assert res_kill.is_admissible is False
    assert res_kill.efficiency < 0
    assert res_kill.kill_reason == "NON_DESCENT"


def test_evaluate_patch_gates_query():
    handler = EvaluatePatchGatesQueryHandler()
    res = handler.handle(EvaluatePatchGatesQuery(patch_id="p1", diff_content="+def ok(): pass\n"))
    assert res.passed is True
    assert len(res.gate_receipts) == 2


def test_certified_ladder_and_coboundary_queries():
    # Certified ladder
    lad_handler = EvaluateCertifiedLadderQueryHandler()
    lad_res = lad_handler.handle(EvaluateCertifiedLadderQuery(carrier_id="sn_carrier", level_range=(1, 5)))
    assert lad_res.certified_levels == 5
    assert lad_res.all_certified is True

    # Coboundary score
    cob_handler = EvaluateCoboundaryScoreQueryHandler()
    cob_res = cob_handler.handle(
        EvaluateCoboundaryScoreQuery(proposal_id="prop_1", claims={("A", "B"): 2, ("B", "C"): -3})
    )
    assert cob_res.coboundary_norm == 5.0
    assert cob_res.is_descent is True


def test_verification_and_problem_queries():
    # Research claim
    claim_handler = VerifyResearchClaimQueryHandler()
    claim_res = claim_handler.handle(
        VerifyResearchClaimQuery(
            claim_statement="Vanishing holonomy holds on exact cycles",
            supporting_evidence_ids=("ev_001", "ev_002"),
        )
    )
    assert claim_res.is_verified is True
    assert claim_res.audit_status == "AUDITED_EVIDENCE_ATTACHED"

    # Contracts
    contract_handler = VerifyContractsQueryHandler()
    contract_res = contract_handler.handle(VerifyContractsQuery(contract_suite="nomos_pfp"))
    assert contract_res.all_passed is True

    # Problem runner
    prob_handler = ProblemRunnerQueryHandler()
    prob_res = prob_handler.handle(ProblemRunnerQuery(problem_id="prob_k6"))
    assert prob_res.status == "SUCCESS"
    assert prob_res.solution == {"status": "SOLVED"}
