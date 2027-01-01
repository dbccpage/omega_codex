"""Evidence Binding Aggregate Root.

AuthorityEffect: None.
"""

from dataclasses import dataclass, field

from omega_engine_governance.domain.shared_kernel.entities.aggregate_root import AggregateRoot
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from .evidence_status import EvidenceStatus
from .observation_record import ObservationRecord


@dataclass(slots=True, eq=False)
class EvidenceBinding(AggregateRoot[Identifier]):
    """Aggregate root binding claims to immutable observation records."""

    subject_id: Identifier = Identifier("GENERIC_SUBJECT")
    status: EvidenceStatus = EvidenceStatus.RECORDED
    observations: list[ObservationRecord] = field(default_factory=list)

    def attach_observation(self, obs: ObservationRecord) -> None:
        if self.status == EvidenceStatus.TAMPERED or self.status == EvidenceStatus.EXPIRED:
            raise DomainInvariantError("EVIDENCE_INVALID", "Cannot attach observation to expired or tampered binding")
        self.observations.append(obs)

    def verify(self) -> None:
        if not self.observations:
            raise DomainInvariantError("NO_OBSERVATIONS", "Cannot verify binding with zero observations")
        self.status = EvidenceStatus.VERIFIED
