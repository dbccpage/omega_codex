"""Legacy council arithmetic is advisory and cannot verify a decision."""

from dataclasses import replace
from fractions import Fraction

import pytest

from omega_engine_governance.domain.swarm_control import council_bridge
from omega_engine_governance.domain.swarm_control.council_resolution_status import (
    CouncilResolutionStatus,
)
from omega_engine_governance.domain.swarm_control.council_vote_choice import CouncilVoteChoice
from omega_engine_governance.domain.swarm_control.council_vote_record import CouncilVoteRecord
from omega_engine_governance.domain.swarm_control.quorum_threshold import (
    InexactThresholdError,
    QuorumThreshold,
)


def _vote(member: str, choice: CouncilVoteChoice = CouncilVoteChoice.AYE) -> CouncilVoteRecord:
    return CouncilVoteRecord(member, choice)


def _tally(votes, threshold=None):
    return council_bridge.tally_council_votes(
        resolution_id="resolution-1",
        council_id="council-1",
        proposal_id="proposal-1",
        candidate_id="candidate-1",
        votes=votes,
        threshold=threshold,
        timestamp_utc="2026-10-11T00:00:00+00:00",
    )


@pytest.mark.parametrize("status", list(CouncilResolutionStatus))
@pytest.mark.parametrize("votes", [(), (_vote("one", CouncilVoteChoice.NAY),)])
def test_legacy_status_and_fabricated_counts_cannot_verify(status, votes) -> None:
    forged = replace(
        _tally(votes),
        status=status,
        yes_count=100,
        no_count=0,
        total_votes=100,
    )
    assert council_bridge.verify_council_resolution(forged) is False


def test_legacy_non_none_authority_is_rejected() -> None:
    forged = replace(_tally(()), authority_effect="StateTransition")
    with pytest.raises(ValueError, match="authority_effect"):
        council_bridge.verify_council_resolution(forged)


def test_primitive_verification_requires_explicit_advisory_migration() -> None:
    with pytest.raises(ValueError, match="assess_advisory_council_votes"):
        council_bridge.verify_council_resolution(
            "council-1",
            "resolution-1",
            "motion",
            votes=(_vote("one"), _vote("two")),
        )


def test_advisory_assessment_preserves_custom_threshold_and_ceiling() -> None:
    votes = (_vote("one"), _vote("two"), _vote("three"), _vote("four", CouncilVoteChoice.NAY))
    result = council_bridge.assess_advisory_council_votes(
        "council-1",
        "resolution-1",
        "motion",
        QuorumThreshold(5, 4, Fraction(3, 4)),
        votes,
    )
    assert result.status is CouncilResolutionStatus.RATIFIED
    assert (result.aye_count, result.nay_count, result.abstain_count, result.total_votes) == (
        3,
        1,
        0,
        4,
    )
    assert result.advisory_only is True
    assert result.authority_effect == "None"


@pytest.mark.parametrize(
    ("aye", "total", "fraction"),
    [(2, 3, Fraction(2, 3)), (4, 5, Fraction(4, 5)), (5, 7, Fraction(5, 7))],
)
def test_exact_fraction_threshold_equality(aye, total, fraction) -> None:
    votes = tuple(
        _vote(str(index), CouncilVoteChoice.AYE if index < aye else CouncilVoteChoice.NAY)
        for index in range(total)
    )
    threshold = QuorumThreshold(total, total, fraction)
    assessment = council_bridge.assess_advisory_council_votes(
        "council-1",
        votes=votes,
        threshold=threshold,
    )
    assert assessment.status is CouncilResolutionStatus.RATIFIED
    assert _tally(votes, threshold).status is CouncilResolutionStatus.APPROVED


@pytest.mark.parametrize(
    ("choices", "expected"),
    [
        ((CouncilVoteChoice.AYE,), CouncilResolutionStatus.QUORUM_NOT_MET),
        ((CouncilVoteChoice.AYE, CouncilVoteChoice.AYE), CouncilResolutionStatus.APPROVED),
        ((CouncilVoteChoice.AYE, CouncilVoteChoice.NAY), CouncilResolutionStatus.REJECTED),
        (
            (CouncilVoteChoice.AYE, CouncilVoteChoice.ABSTAIN, CouncilVoteChoice.ABSTAIN),
            CouncilResolutionStatus.REJECTED,
        ),
        ((CouncilVoteChoice.ABSTAIN, CouncilVoteChoice.ABSTAIN), CouncilResolutionStatus.REJECTED),
    ],
)
def test_tally_and_assessment_share_participation_denominator(choices, expected) -> None:
    votes = tuple(_vote(str(index), choice) for index, choice in enumerate(choices))
    tally = _tally(votes)
    assert tally.status is expected
    assessment = council_bridge.assess_advisory_council_votes("council-1", votes=votes)
    mapped = (
        CouncilResolutionStatus.APPROVED
        if assessment.status is CouncilResolutionStatus.RATIFIED
        else assessment.status
    )
    assert tally.status is mapped
    assert (tally.yes_count, tally.no_count, tally.abstain_count, tally.total_votes) == (
        assessment.aye_count,
        assessment.nay_count,
        assessment.abstain_count,
        assessment.total_votes,
    )


@pytest.mark.parametrize(
    "votes",
    [
        (_vote("same"), _vote("same")),
        (_vote(""),),
        (_vote(" padded "),),
        (CouncilVoteRecord("one", "AYE"),),
        (CouncilVoteRecord("one", None),),
        ({"member_id": "one", "vote": "AYE"},),
        tuple(_vote(str(index)) for index in range(4)),
    ],
)
def test_invalid_votes_refuse_on_both_advisory_paths(votes) -> None:
    with pytest.raises(ValueError):
        council_bridge.assess_advisory_council_votes("council-1", votes=votes)
    with pytest.raises(ValueError):
        _tally(votes)


@pytest.mark.parametrize(
    "threshold",
    [
        False,
        {},
        QuorumThreshold(True, 1, Fraction(33, 50)),
        QuorumThreshold(3.0, 2, Fraction(33, 50)),
        QuorumThreshold(3, True, Fraction(33, 50)),
        QuorumThreshold(3, 2.0, Fraction(33, 50)),
    ],
)
def test_invalid_thresholds_refuse_instead_of_defaulting(threshold) -> None:
    with pytest.raises(ValueError):
        council_bridge.assess_advisory_council_votes("council-1", threshold=threshold)
    with pytest.raises(ValueError):
        _tally((), threshold)


@pytest.mark.parametrize("eligible", [frozenset({"one"}), frozenset({"one", "two", "other"})])
def test_eligible_roster_size_and_membership_are_checked(eligible) -> None:
    with pytest.raises(ValueError):
        council_bridge.assess_advisory_council_votes(
            "council-1",
            votes=(_vote("one"), _vote("three")),
            eligible_members=eligible,
        )


def test_verifier_callback_cannot_mutate_the_assessed_vote_sequence() -> None:
    votes = [_vote("one"), _vote("two")]

    def verifier(*_args):
        votes.clear()
        return True

    result = council_bridge.assess_advisory_council_votes(
        "council-1",
        votes=votes,
        signature_verifier=verifier,
    )
    assert result.total_votes == result.aye_count == 2
    assert result.status is CouncilResolutionStatus.RATIFIED


def test_advisory_signature_callback_requires_true_not_a_truthy_claim() -> None:
    with pytest.raises(ValueError, match="unverified"):
        council_bridge.assess_advisory_council_votes(
            "council-1",
            votes=(_vote("one"),),
            signature_verifier=lambda *_args: "accepted",
        )


@pytest.mark.parametrize("value", [0.66, 0.75, 0.8, 5 / 7, 1.0, float("nan"), float("inf"), True, 1, "2/3", None])
def test_a_non_fraction_approval_share_is_refused_with_a_typed_error(value) -> None:
    with pytest.raises(InexactThresholdError) as raised:
        QuorumThreshold(3, 2, value)
    assert raised.value.code == "EXACT_THRESHOLD_REQUIRED"
    assert isinstance(raised.value, ValueError)


@pytest.mark.parametrize("value", [Fraction(1, 2), Fraction(0), Fraction(-1, 2), Fraction(3, 2)])
def test_a_fraction_outside_the_open_half_to_one_range_is_refused(value) -> None:
    with pytest.raises(ValueError, match="required_aye_fraction"):
        QuorumThreshold(3, 2, value)


def test_the_default_share_is_the_exact_rational_33_over_50() -> None:
    assert QuorumThreshold().required_aye_fraction == Fraction(33, 50)
    assert type(QuorumThreshold().required_aye_fraction) is Fraction


@pytest.mark.parametrize("value", [0.66, 1.0, True])
def test_a_float_smuggled_past_the_constructor_is_refused_by_the_bridge(value) -> None:
    threshold = QuorumThreshold(3, 2)
    object.__setattr__(threshold, "required_aye_fraction", value)
    with pytest.raises(InexactThresholdError):
        council_bridge.assess_advisory_council_votes("council-1", threshold=threshold)
    with pytest.raises(InexactThresholdError):
        council_bridge._meets_aye_threshold(2, 3, value)


def test_equality_at_the_threshold_is_decided_exactly() -> None:
    assert council_bridge._meets_aye_threshold(2, 3, Fraction(2, 3)) is True
    assert council_bridge._meets_aye_threshold(66, 100, Fraction(33, 50)) is True
    assert council_bridge._meets_aye_threshold(65, 100, Fraction(33, 50)) is False
