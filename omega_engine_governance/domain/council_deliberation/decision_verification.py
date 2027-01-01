"""Recheck canonical proposal evidence at its consumer boundary. AuthorityEffect: None."""

from omega_engine_governance.domain.council_deliberation.council_appeal import CouncilAppealLink
from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilDecision,
    content_digest,
    require_identifier,
)
from omega_engine_governance.domain.council_deliberation.ports import IVoteAuthenticator
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)


def verify_bound_council_decision(
    decision: CouncilDecision, *, session_id: str, expected_context_digest: Digest,
    motion_text: str, authenticator: IVoteAuthenticator | None,
    appeal_link: CouncilAppealLink | None = None,
) -> CouncilDecision:
    """Return recomputed proposal evidence; never confer action authority or native admission."""
    require_identifier(session_id)
    if type(decision) is not CouncilDecision:
        raise DomainInvariantError("INVALID_DECISION_STATE")
    if (type(expected_context_digest) is not Digest
            or expected_context_digest != decision.context.digest):
        raise DomainInvariantError("DECISION_CONTEXT_MISMATCH")
    # Reconstruct rather than trust a cached label or a caller's declared arithmetic.
    verified = CouncilDecision(decision.context, decision.ballots)
    _verify_appeal(verified, session_id, motion_text, appeal_link)
    try:
        matches = type(motion_text) is str and content_digest(motion_text.encode()) == verified.context.motion_digest
    except UnicodeError:
        matches = False
    if not matches:
        raise DomainInvariantError("MOTION_CONTENT_MISMATCH")
    if authenticator is None:
        raise DomainInvariantError("VOTE_AUTHENTICATOR_REQUIRED")
    for ballot in verified.ballots:
        if ballot.session_id != session_id:
            raise DomainInvariantError("BALLOT_SESSION_MISMATCH")
        authenticator.verify(ballot)
    return verified


def _verify_appeal(decision: CouncilDecision, session_id: str, motion_text: str,
                   link: CouncilAppealLink | None) -> None:
    if decision.context.appeal_binding is None and link is None:
        return
    if type(link) is not CouncilAppealLink:
        raise DomainInvariantError("APPEAL_LINK_REQUIRED")
    link.validate_for(session_id, decision, link.command.topic, motion_text)
