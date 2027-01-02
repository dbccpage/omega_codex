"""Unit tests for SQLite Repository Adapters.

AuthorityEffect: None.
"""

from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.sequence_number import SequenceNumber
from omega_engine_governance.domain.shared_kernel.value_objects.temporal import UtcTimestamp

from omega_engine_governance.domain.council_deliberation.deliberation_session import DeliberationSession
from omega_engine_governance.domain.council_deliberation.resolution_decree import ResolutionDecree
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import SqliteSessionStore

from omega_engine_governance.domain.agent_identity.agent_lineage import AgentLineage
from omega_engine_governance.domain.agent_identity.capability_token import CapabilityToken
from omega_engine_governance.infrastructure.agent_identity.sqlite_identity_registry import SqliteIdentityRegistry

from omega_engine_governance.domain.task_orchestration.task_dag import TaskDag
from omega_engine_governance.domain.task_orchestration.work_node import WorkNode
from omega_engine_governance.infrastructure.task_orchestration.sqlite_task_dag_store import SqliteTaskDagStore

from omega_engine_governance.domain.change_control.change_proposal import ChangeProposal
from omega_engine_governance.domain.change_control.change_status import ChangeStatus
from omega_engine_governance.domain.change_control.mutation_action import MutationAction
from omega_engine_governance.domain.change_control.mutation_item_v1 import MutationItemV1
from omega_engine_governance.domain.change_control.mutation_manifest_v1 import MutationManifestV1
from omega_engine_governance.infrastructure.change_control.sqlite_change_repository import SqliteChangeRepository

from omega_engine_governance.domain.evidence_custody.evidence_binding import EvidenceBinding
from omega_engine_governance.domain.evidence_custody.observation_record import ObservationRecord
from omega_engine_governance.infrastructure.evidence_custody.sqlite_evidence_vault import SqliteEvidenceVault

from omega_engine_governance.domain.policy_compliance.compensating_control import CompensatingControl
from omega_engine_governance.domain.policy_compliance.deviation_record import DeviationRecord
from omega_engine_governance.infrastructure.policy_compliance.sqlite_deviation_store import SqliteDeviationStore

from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import SqliteGovernanceUnitOfWork


def test_sqlite_council_session_store() -> None:
    uow = SqliteGovernanceUnitOfWork(db_path=":memory:")
    store = SqliteSessionStore(uow)

    session = DeliberationSession(
        id=Identifier("sess-100"),
        version=SequenceNumber(1),
        council_name="Techne",
        topic="Architecture Milestone",
    )
    session.cast_vote("member-1", True)
    session.cast_vote("member-2", False)
    decree = ResolutionDecree(
        council_name="Techne",
        decree_text="Approved with minor comments",
        evidence_digest=Digest("c"*64),
    )
    session.ratify_resolution(decree)

    with uow:
        store.save(session)

    loaded = store.get("sess-100")
    assert loaded is not None
    assert loaded.council_name == "Techne"
    assert loaded.votes == {"member-1": True, "member-2": False}
    assert loaded.decree is not None
    assert loaded.decree.decree_text == "Approved with minor comments"
    uow.close()


def test_sqlite_agent_identity_registry() -> None:
    uow = SqliteGovernanceUnitOfWork(db_path=":memory:")
    registry = SqliteIdentityRegistry(uow)

    agent = AgentLineage(
        id=Identifier("agent-koroviev"),
        version=SequenceNumber(1),
        agent_name="Koroviev",
        code_hash=Digest("a"*64),
    )
    cap = CapabilityToken(
        token_id="cap-pr-review",
        capability_name="PR_REVIEW",
        expires_at=UtcTimestamp.now(),
        authority_effect="None",
    )
    agent.grant_capability(cap)

    with uow:
        registry.register(agent)

    loaded = registry.get("agent-koroviev")
    assert loaded is not None
    assert loaded.agent_name == "Koroviev"
    assert len(loaded.capabilities) == 1
    assert loaded.capabilities[0].capability_name == "PR_REVIEW"
    uow.close()


def test_sqlite_task_dag_store() -> None:
    uow = SqliteGovernanceUnitOfWork(db_path=":memory:")
    store = SqliteTaskDagStore(uow)

    dag = TaskDag(id=Identifier("dag-01"), version=SequenceNumber(1))
    n1 = WorkNode(node_id="node-stage1", node_type="AUDIT")
    n2 = WorkNode(node_id="node-stage2", node_type="LANDING")
    dag.add_node(n1)
    dag.add_node(n2)
    dag.add_dependency(parent_id="node-stage1", child_id="node-stage2")

    with uow:
        store.save(dag)

    loaded = store.get("dag-01")
    assert loaded is not None
    assert len(loaded.nodes) == 2
    assert loaded.dependencies["node-stage2"] == {"node-stage1"}
    uow.close()


def test_sqlite_change_repository() -> None:
    uow = SqliteGovernanceUnitOfWork(db_path=":memory:")
    repo = SqliteChangeRepository(uow)

    prop = ChangeProposal(
        id=Identifier("prop-42"),
        version=SequenceNumber(1),
        title="Upgrade OEWAS Subsystem",
    )

    with uow:
        repo.save(prop)

    loaded = repo.get(Identifier("prop-42"))
    assert loaded is not None
    assert loaded.title == "Upgrade OEWAS Subsystem"
    uow.close()


def test_sqlite_evidence_vault() -> None:
    uow = SqliteGovernanceUnitOfWork(db_path=":memory:")
    vault = SqliteEvidenceVault(uow)

    binding = EvidenceBinding(
        id=Identifier("ev-bind-99"),
        version=SequenceNumber(1),
        subject_id=Identifier("claim-proof-01"),
    )
    obs = ObservationRecord(
        locator="claim-proof-01",
        digest=Digest("b"*64),
        recorded_at=UtcTimestamp.now(),
        obs_id="obs-1",
    )
    binding.attach_observation(obs)
    binding.verify()

    with uow:
        vault.deposit(binding)

    loaded = vault.retrieve("ev-bind-99")
    assert loaded is not None
    assert loaded.subject_id.value == "claim-proof-01"
    assert len(loaded.observations) == 1
    assert loaded.observations[0].digest.value == "b"*64
    uow.close()


def test_sqlite_deviation_store() -> None:
    uow = SqliteGovernanceUnitOfWork(db_path=":memory:")
    store = SqliteDeviationStore(uow)

    record = DeviationRecord(
        id=Identifier("dev-001"),
        version=SequenceNumber(1),
        rule_id=Identifier("RULE_04_AUTHORITY"),
        controls=(CompensatingControl(control_id="ctrl-01", description="Double witness isolation"),),
    )

    with uow:
        store.save(record)

    loaded = store.get("dev-001")
    assert loaded is not None
    assert loaded.rule_id.value == "RULE_04_AUTHORITY"
    assert len(loaded.controls) == 1
    assert loaded.controls[0].description == "Double witness isolation"
    uow.close()


def test_sqlite_repositories_preserve_authoritative_aggregate_state() -> None:
    uow = SqliteGovernanceUnitOfWork(db_path=":memory:")
    registry = SqliteIdentityRegistry(uow)
    dag_store = SqliteTaskDagStore(uow)
    change_repository = SqliteChangeRepository(uow)
    evidence_vault = SqliteEvidenceVault(uow)
    deviation_store = SqliteDeviationStore(uow)

    agent = AgentLineage(
        id=Identifier("agent-preserve"),
        version=SequenceNumber(7),
        agent_name="Preserve",
        code_hash=Digest("a" * 64),
    )
    dag = TaskDag(id=Identifier("dag-preserve"), version=SequenceNumber(5))
    dag.add_node(WorkNode(node_id="node-preserve", node_type="REVIEW"))
    manifest = MutationManifestV1(
        items=(
            MutationItemV1(
                path="governance/schema.sql",
                action=MutationAction.MODIFY,
                expected_old_blob_oid="b" * 40,
                new_blob_oid="c" * 40,
                content_sha256="d" * 64,
            ),
        )
    )
    proposal = ChangeProposal(
        id=Identifier("proposal-preserve"),
        version=SequenceNumber(4),
        title="Preserve the carrier",
        target_ref="release/governance",
        carrier_oid=Digest.git_oid("e" * 40),
        manifest=manifest,
        status=ChangeStatus.STAGED,
    )
    binding = EvidenceBinding(
        id=Identifier("binding-preserve"),
        version=SequenceNumber(6),
        subject_id=Identifier("subject-preserve"),
    )
    binding.attach_observation(
        ObservationRecord(
            locator="receipt-a.json",
            digest=Digest("f" * 64),
            recorded_at=UtcTimestamp("2026-08-18T12:00:00+00:00"),
            obs_id="observation-a",
        )
    )
    binding.attach_observation(
        ObservationRecord(
            locator="receipt-b.json",
            digest=Digest("1" * 64),
            recorded_at=UtcTimestamp("2026-08-18T12:05:00+00:00"),
            obs_id="observation-b",
        )
    )
    binding.verify()
    deviation = DeviationRecord(
        id=Identifier("deviation-preserve"),
        version=SequenceNumber(8),
        rule_id=Identifier("RULE_PRESERVE"),
        justification="Bounded exception for a migration window",
        adopter="council-chair",
        expires_at=UtcTimestamp("2026-12-31T23:59:59+00:00"),
        controls=(CompensatingControl("control-preserve", "Independent review"),),
    )

    with uow:
        registry.register(agent)
        dag_store.save(dag)
        change_repository.save(proposal)
        evidence_vault.deposit(binding)
        deviation_store.save(deviation)

    loaded_agent = registry.get("agent-preserve")
    assert loaded_agent is not None
    assert loaded_agent.code_hash == Digest("a" * 64)
    assert loaded_agent.version == SequenceNumber(7)

    loaded_dag = dag_store.get("dag-preserve")
    assert loaded_dag is not None
    assert loaded_dag.version == SequenceNumber(5)

    loaded_proposal = change_repository.get(Identifier("proposal-preserve"))
    assert loaded_proposal is not None
    assert loaded_proposal.version == SequenceNumber(4)
    assert loaded_proposal.target_ref == "release/governance"
    assert loaded_proposal.carrier_oid == Digest.git_oid("e" * 40)
    assert loaded_proposal.status == ChangeStatus.STAGED
    assert loaded_proposal.manifest == manifest

    loaded_binding = evidence_vault.retrieve("binding-preserve")
    assert loaded_binding is not None
    assert loaded_binding.version == SequenceNumber(6)
    assert [(obs.id.value, obs.locator, obs.digest.value, obs.recorded_at.value) for obs in loaded_binding.observations] == [
        ("observation-a", "receipt-a.json", "f" * 64, "2026-08-18T12:00:00+00:00"),
        ("observation-b", "receipt-b.json", "1" * 64, "2026-08-18T12:05:00+00:00"),
    ]

    loaded_deviation = deviation_store.get("deviation-preserve")
    assert loaded_deviation is not None
    assert loaded_deviation.version == SequenceNumber(8)
    assert loaded_deviation.justification == "Bounded exception for a migration window"
    assert loaded_deviation.adopter == "council-chair"
    assert loaded_deviation.expires_at == UtcTimestamp("2026-12-31T23:59:59+00:00")
    uow.close()
