"""Ratification with the decision defenses attached. AuthorityEffect: None."""

import pytest

from omega_engine_governance.domain.council_deliberation.decision_defenses import (
    DefensePolicy,
    EvidenceBasis,
    EvidenceItem,
    MemberTable,
)
from omega_engine_governance.domain.council_deliberation.session_status import SessionStatus
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.council_deliberation.configured_vote_authenticator import (
    ConfiguredVoteAuthenticator,
)
from omega_engine_governance.infrastructure.council_deliberation.in_memory_session_store import (
    InMemorySessionStore,
)
from omega_engine_governance.infrastructure.council_deliberation.rust_decision_defender import (
    RustDecisionDefender,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.tests.integration.test_council_deliberation_blackrod_workflow import (
    MOTION,
    NOW,
    SID,
    ballot,
    context_for,
    grants_for,
)
from omega_engine_governance.use_cases.council_deliberation.workflows.council_deliberation_workflow import (
    CouncilDeliberationWorkflow,
)
from omega_engine_operating_system.adapters.rust_host.ffi import locate_host_binary
from omega_engine_operations.domain.rop.result import Err

native = pytest.mark.skipif(
    isinstance(locate_host_binary(), Err), reason="native Symbol Game host is not built"
)

ITEM = EvidenceItem("obs-1", "a" * 64)


def evidence(*tables, target=None):
    return EvidenceBasis((0, 1), (0, 1), tuple(tables), (ITEM,), target)


def table(seat_id, values=(0, 1), cites=("obs-1",)):
    return MemberTable(seat_id, values, cites)


@pytest.fixture
def runtime(tmp_path):
    context = context_for()
    grants = grants_for(context)
    uow = SqliteGovernanceUnitOfWork(str(tmp_path / "governance.sqlite"))
    store = InMemorySessionStore()
    workflow = CouncilDeliberationWorkflow(
        store, uow, authenticator=ConfiguredVoteAuthenticator(grants, clock=lambda: NOW),
        decision_defender=RustDecisionDefender(),
    )
    workflow.convene_session("LogosTechne", "Bounded proposal", SID, context=context)
    workflow.record_votes(SID, tuple(ballot(grant, "AYE") for grant in grants[:3]))
    yield workflow, store
    uow.close()


@native
def test_defended_ratification_passes_when_floor_and_citations_hold(runtime):
    workflow, _ = runtime
    basis = evidence(table("A"), table("B"), table("C"))
    resolved = workflow.ratify_decree(SID, MOTION, defense=(basis, DefensePolicy("critical", 2)))
    assert resolved.status is SessionStatus.RESOLVED


@native
@pytest.mark.parametrize("basis,policy,code,detail", [
    (evidence(table("A"), table("B"), table("C")), DefensePolicy("critical", 3),
     "REDUNDANCY_BELOW_FLOOR", "pair 0,1: r=3 < 4"),
    (evidence(table("A"), table("B"), table("C", cites=())), DefensePolicy("critical", 0),
     "UNCITED_SUPPORT", "C"),
    (evidence(table("A"), table("B"), table("C"), target=(1, 1)), DefensePolicy("critical", 0),
     "TARGET_NOT_CORRESPONDENT", "q differs from t"),
])
def test_defended_ratification_refuses_by_name_and_leaves_the_session_open(
    runtime, basis, policy, code, detail
):
    workflow, store = runtime
    with pytest.raises(DomainInvariantError) as raised:
        workflow.ratify_decree(SID, MOTION, defense=(basis, policy))
    assert (raised.value.code, raised.value.detail) == (code, detail)
    assert store.get(SID).decree is None
    assert store.get(SID).status is not SessionStatus.RESOLVED


def test_a_defense_without_a_defender_is_refused_before_anything_is_read(tmp_path):
    uow = SqliteGovernanceUnitOfWork(str(tmp_path / "governance.sqlite"))
    try:
        workflow = CouncilDeliberationWorkflow(InMemorySessionStore(), uow)
        basis = evidence(table("A"))
        with pytest.raises(DomainInvariantError) as raised:
            workflow.ratify_decree(SID, MOTION, defense=(basis, DefensePolicy("critical", 0)))
        assert raised.value.code == "DECISION_DEFENDER_REQUIRED"
    finally:
        uow.close()
