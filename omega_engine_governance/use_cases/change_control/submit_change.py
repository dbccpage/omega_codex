"""Application Service: Submit Change Proposal.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_governance.domain.shared_kernel.result import Err, Ok, Result
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.change_control.change_proposal import ChangeProposal


def submit_change_proposal(proposal_id: str, title: str, target_ref: str = "main") -> Result[ChangeProposal, DomainInvariantError]:
    """Create and validate a new Change Proposal returning Result[ChangeProposal, DomainInvariantError]."""
    try:
        ident = Identifier(proposal_id, Identifier.proposal("prop-001").kind)
        proposal = ChangeProposal(id=ident, title=title, target_ref=target_ref)
        return Ok(proposal)
    except DomainInvariantError as e:
        return Err(e)
