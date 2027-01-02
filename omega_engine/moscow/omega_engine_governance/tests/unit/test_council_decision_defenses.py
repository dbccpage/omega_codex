"""Defenses D-a, D-b, D-c, D-e in the OEGOV003 decision path, by injection.

AuthorityEffect: None.

Each injection changes one thing in a decision that stands, and the defense must name it:
remove a member, extend the carrier, admit a false target ``t``. A pure F2 change must not
re-open the decision. Everything is exact integer arithmetic.
"""

from fractions import Fraction

import pytest

from omega_engine_governance.domain.council_deliberation.decision import (
    STANDARD_POLICY,
    CouncilDecision,
    CouncilSeat,
    DecisionContext,
    SignedBallot,
)
from omega_engine_governance.domain.council_deliberation.decision_defenses import (
    CONFIRMED_AFTER_RECHECK,
    CURRENT,
    NOT_SUPPORTED,
    REOPENED,
    SUPPORTED,
    DefensePolicy,
    EvidenceBasis,
    EvidenceItem,
    MemberTable,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.swarm_control.council_vote_choice import CouncilVoteChoice
from omega_engine_governance.infrastructure.council_deliberation.rust_decision_defender import (
    RustDecisionDefender,
)
from omega_engine_operating_system.adapters.rust_host.ffi import locate_host_binary
from omega_engine_operations.domain.rop.result import Err

pytestmark = pytest.mark.skipif(
    isinstance(locate_host_binary(), Err), reason="native Symbol Game host is not built"
)
DEFENDER = RustDecisionDefender()
defend_decision = DEFENDER.defend
reassess = DEFENDER.reassess
pivotal_seat_ids = DEFENDER.pivotal_seats


def staleness_forces(prior, current):
    """The forces between two bases, as the native re-check reports them."""
    decision = make_decision(POSITIONS)
    policy = DefensePolicy("critical", 0)
    return reassess(decision, policy, prior, current, defend_decision(decision, prior, policy)).forces

AYE, NAY = CouncilVoteChoice.AYE, CouncilVoteChoice.NAY
ITEM_A, ITEM_B = "obs-a", "obs-b"
ITEMS = (EvidenceItem(ITEM_A, "a" * 64), EvidenceItem(ITEM_B, "b" * 64))
SEATS = ("s1", "s2", "s3", "s4", "s5")


def make_decision(positions):
    seats = tuple(CouncilSeat(seat_id, Fraction(1)) for seat_id in SEATS)
    context = DecisionContext(
        "council", "roster-1", seats, "motion", 1,
        Digest("1" * 64), Digest("2" * 64), Digest("3" * 64), STANDARD_POLICY,
    )
    ballots = tuple(
        SignedBallot("session", context.digest, "principal", seat_id, "grant", choice, "0" * 64)
        for seat_id, choice in positions.items()
    )
    return CouncilDecision(context, ballots)


def basis(members, carrier=(0, 1, 2), question=(0, 1, 1), items=ITEMS, target=None):
    return EvidenceBasis(carrier, question, tuple(members), items, target)


def table(seat_id, values, cites=(ITEM_A,)):
    return MemberTable(seat_id, tuple(values), tuple(cites))


# Three supporters s1..s3 each separate 0 from {1, 2}: redundancy 3 on both question pairs.
POSITIONS = {"s1": AYE, "s2": AYE, "s3": AYE, "s4": NAY}
STANDING = (table("s1", (0, 1, 1)), table("s2", (0, 1, 1)), table("s3", (0, 1, 1)))


def standing():
    return make_decision(POSITIONS), basis(STANDING), DefensePolicy("critical", 2)


def test_floor_met_gives_supported_record_with_citations_and_pivotal_seats():
    decision, evidence, policy = standing()
    record = defend_decision(decision, evidence, policy)
    assert record.status == SUPPORTED and record.reasons == ()
    assert record.min_redundancy == 3 and record.required_redundancy == 3
    assert record.citations == (("s1", (ITEM_A,)), ("s2", (ITEM_A,)), ("s3", (ITEM_A,)))
    assert record.pivotal_seats == pivotal_seat_ids(decision)  # D-e reuses the shared rule
    assert record.to_payload()["authority_effect"] == "None"


def test_floor_above_redundancy_is_not_supported_with_a_typed_reason():
    decision, evidence, _ = standing()
    record = defend_decision(decision, evidence, DefensePolicy("critical", 3))
    assert record.status == NOT_SUPPORTED
    assert [r.code for r in record.reasons] == ["REDUNDANCY_BELOW_FLOOR"]
    assert record.reasons[0].detail == "pair 0,1: r=3 < 4"
    assert record.vote_outcome == "SUPPORTED_PROPOSAL"


def test_floor_zero_is_plain_determination():
    decision = make_decision(POSITIONS)
    weak = basis((table("s1", (0, 1, 1)), table("s2", (0, 0, 0)), table("s3", (0, 0, 0))))
    assert defend_decision(decision, weak, DefensePolicy("open", 0)).status == SUPPORTED
    undetermined = basis((table("s1", (0, 0, 0)), table("s2", (0, 0, 0)), table("s3", (0, 0, 0))))
    record = defend_decision(decision, undetermined, DefensePolicy("open", 0))
    assert record.status == NOT_SUPPORTED and record.min_redundancy == 0


def test_constant_question_has_no_pair_and_passes_vacuously():
    decision = make_decision(POSITIONS)
    record = defend_decision(
        decision, basis(STANDING, question=(7, 7, 7)), DefensePolicy("critical", 9)
    )
    assert record.status == SUPPORTED and record.min_redundancy is None


def test_unsupported_vote_skips_evidence_and_says_why():
    decision = make_decision({"s1": AYE, "s2": NAY, "s3": NAY})
    record = defend_decision(decision, basis(()), DefensePolicy("critical", 0))
    assert record.status == NOT_SUPPORTED
    assert record.reasons[0].code == "VOTE_NOT_SUPPORTED" and record.reasons[0].detail == "REJECTED"


def test_uncited_support_is_refused_by_seat_name():
    decision, _, policy = standing()
    no_cites = basis((table("s1", (0, 1, 1)), table("s2", (0, 1, 1), cites=()), table("s3", (0, 1, 1))))
    with pytest.raises(DomainInvariantError) as raised:
        defend_decision(decision, no_cites, policy)
    assert (raised.value.code, raised.value.detail) == ("UNCITED_SUPPORT", "s2")
    missing = basis((table("s1", (0, 1, 1)), table("s2", (0, 1, 1))))
    with pytest.raises(DomainInvariantError) as raised:
        defend_decision(decision, missing, policy)
    assert (raised.value.code, raised.value.detail) == ("UNCITED_SUPPORT", "s3")


def test_citation_of_an_undeclared_item_is_refused_by_seat_and_item():
    decision, _, policy = standing()
    ghost = basis((table("s1", (0, 1, 1), ("ghost",)), table("s2", (0, 1, 1)), table("s3", (0, 1, 1))))
    with pytest.raises(DomainInvariantError) as raised:
        defend_decision(decision, ghost, policy)
    assert (raised.value.code, raised.value.detail) == ("UNKNOWN_EVIDENCE_ITEM", "s1:ghost")


def test_table_for_a_seat_outside_the_roster_is_refused():
    decision, _, policy = standing()
    stranger = basis(STANDING + (table("zz", (0, 1, 1)),))
    with pytest.raises(DomainInvariantError) as raised:
        defend_decision(decision, stranger, policy)
    assert (raised.value.code, raised.value.detail) == ("EVIDENCE_SEAT_UNKNOWN", "zz")


@pytest.mark.parametrize("bad", [
    lambda: EvidenceBasis((1, 1), (0, 0), ()),
    lambda: EvidenceBasis((0, 1), (0,), ()),
    lambda: EvidenceBasis((0, 1), (0, 0), (table("a", (0,)),)),
    lambda: EvidenceBasis((0,), (0,), (table("a", (0,)), table("a", (1,)))),
    lambda: EvidenceBasis((0,), (0,), (), (ITEMS[0], ITEMS[0])),
    lambda: EvidenceBasis((0,), (1.0,), ()),
    lambda: MemberTable("a", (True,)),
    lambda: DefensePolicy("c", -1),
])
def test_inexact_or_misaligned_evidence_is_refused(bad):
    with pytest.raises(DomainInvariantError):
        bad()


# ---- D-c injections -----------------------------------------------------------------------


def verdict(current, current_decision=None, k=2):
    decision, prior, policy = standing()
    policy = DefensePolicy("critical", k)
    record = defend_decision(decision, prior, policy)
    assert record.status == SUPPORTED
    return reassess(decision, policy, prior, current, record, current_decision)


def test_unchanged_basis_is_current_without_recheck():
    result = verdict(basis(STANDING))
    assert (result.status, result.forces, result.rechecked) == (CURRENT, (), False)


def test_pure_f2_does_not_reopen_and_runs_no_recheck():
    extra = table("s5", (0, 0, 0))  # a new, useless member; s5 is a seat that cast no ballot
    result = verdict(basis(STANDING + (extra,)))
    assert result.forces == ("F2_MEMBER_ADDED:s5",)
    assert (result.status, result.triggers, result.rechecked) == (CURRENT, (), False)
    # New declared evidence item alone is also no trigger.
    more = basis(STANDING, items=ITEMS + (EvidenceItem("obs-c", "c" * 64),))
    assert verdict(more).status == CURRENT


def test_f2_with_a_trigger_is_rechecked_as_a_whole():
    changed = basis(STANDING + (table("s5", (0, 0, 0)),), question=(0, 1, 1), carrier=(0, 1, 3),
                    )
    result = verdict(changed)
    assert "F2_MEMBER_ADDED:s5" in result.forces and result.rechecked


def test_removing_a_supporting_member_with_ballot_unchanged_is_refused_by_name():
    result = verdict(basis(STANDING[:2]))
    assert result.forces == ("F1_MEMBER_REMOVED:s3",)
    assert result.status == REOPENED and result.rechecked
    assert (result.reasons[0].code, result.reasons[0].detail) == ("UNCITED_SUPPORT", "s3")


def test_removing_a_member_and_withdrawing_its_ballot_reopens_on_the_floor():
    withdrawn = make_decision({"s1": AYE, "s2": AYE, "s4": NAY})
    result = verdict(basis(STANDING[:2]), withdrawn)
    assert result.status == REOPENED
    assert [r.code for r in result.reasons] == ["REDUNDANCY_BELOW_FLOOR"]
    assert result.reasons[0].detail == "pair 0,1: r=2 < 3"


def test_removal_that_leaves_the_floor_met_is_confirmed_not_reopened():
    # Over-claim guard: a trigger is a re-check, and a redundant member's loss can be absorbed.
    withdrawn = make_decision({"s1": AYE, "s2": AYE, "s4": NAY})
    result = verdict(basis(STANDING[:2]), withdrawn, k=1)
    assert result.status == CONFIRMED_AFTER_RECHECK and result.rechecked
    assert result.triggers == ("F1_MEMBER_REMOVED:s3",) and result.reasons == ()


def test_replacing_a_member_with_an_adversarial_table_reopens_on_the_floor():
    flipped = (STANDING[0], STANDING[1], table("s3", (0, 0, 0)))
    result = verdict(basis(flipped))
    assert result.forces == ("F3_MEMBER_REPLACED:s3",)
    assert result.status == REOPENED and result.reasons[0].code == "REDUNDANCY_BELOW_FLOOR"


def test_extending_the_carrier_with_a_point_in_an_old_fiber_reopens():
    # New point 3 has q = 1 but every supporter reads it like point 0 (value 0, q = 0).
    extended = basis(
        (table("s1", (0, 1, 1, 0)), table("s2", (0, 1, 1, 0)), table("s3", (0, 1, 1, 0))),
        carrier=(0, 1, 2, 3), question=(0, 1, 1, 1),
    )
    result = verdict(extended)
    assert result.forces == ("F7_CARRIER_EXTENDED",)
    assert result.status == REOPENED
    assert result.reasons[0].code == "REDUNDANCY_BELOW_FLOOR"
    assert result.reasons[0].detail == "pair 0,3: r=0 < 3"


def test_extending_the_carrier_harmlessly_is_confirmed_after_recheck():
    extended = basis(
        (table("s1", (0, 1, 1, 1)), table("s2", (0, 1, 1, 1)), table("s3", (0, 1, 1, 1))),
        carrier=(0, 1, 2, 3), question=(0, 1, 1, 1),
    )
    result = verdict(extended)
    assert result.status == CONFIRMED_AFTER_RECHECK and result.triggers == ("F7_CARRIER_EXTENDED",)


def test_admitting_a_false_target_reopens_by_name():
    result = verdict(basis(STANDING, target=(0, 0, 1)))
    assert result.forces == ("TARGET_ADMITTED",)
    assert result.status == REOPENED
    assert [r.code for r in result.reasons] == ["TARGET_NOT_CORRESPONDENT"]


def test_admitting_a_true_target_is_confirmed_after_recheck():
    result = verdict(basis(STANDING, target=(0, 1, 1)))
    assert result.status == CONFIRMED_AFTER_RECHECK and result.record.target_checked


def test_a_false_evidence_item_that_a_support_cites_is_refused_when_it_leaves():
    gone = basis(STANDING, items=(ITEMS[1],))  # obs-a withdrawn, still cited
    result = verdict(gone)
    assert result.forces == ("ITEM_REMOVED:obs-a",)
    assert result.status == REOPENED
    assert (result.reasons[0].code, result.reasons[0].detail) == ("UNKNOWN_EVIDENCE_ITEM", "s1:obs-a")


def test_citation_change_alone_is_rechecked():
    recited = basis((table("s1", (0, 1, 1), (ITEM_B,)), STANDING[1], STANDING[2]))
    result = verdict(recited)
    assert result.forces == ("CITATION_CHANGED:s1",)
    assert result.status == CONFIRMED_AFTER_RECHECK


def test_other_carrier_revision_and_question_revision_are_triggers():
    shrunk = basis(tuple(table(m.seat_id, m.values[:2]) for m in STANDING),
                   carrier=(0, 1), question=(0, 1))
    assert staleness_forces(basis(STANDING), shrunk) == ("CARRIER_REVISED",)
    assert verdict(shrunk).rechecked
    revised = basis(STANDING, question=(0, 0, 1))
    assert "QUESTION_REVISED" in staleness_forces(basis(STANDING), revised)


def test_reassess_refuses_a_record_that_does_not_belong_to_the_stored_basis():
    decision, prior, policy = standing()
    record = defend_decision(decision, prior, policy)
    with pytest.raises(DomainInvariantError) as raised:
        reassess(decision, policy, basis(STANDING, target=(0, 1, 1)), prior, record)
    assert raised.value.code == "STALE_BASIS_MISMATCH"


def test_pivotal_seats_in_the_record_follow_the_ballots():
    five = make_decision({"s1": AYE, "s2": AYE, "s3": AYE, "s4": NAY, "s5": NAY})
    record = defend_decision(five, basis(STANDING), DefensePolicy("critical", 0))
    assert record.pivotal_seats == pivotal_seat_ids(five) != ()
