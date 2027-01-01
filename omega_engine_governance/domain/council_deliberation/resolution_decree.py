"""Resolution Decree Entity for Council Deliberation.

AuthorityEffect: None.
"""

from dataclasses import dataclass

from omega_engine_governance.domain.shared_kernel.entities.entity import Entity
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier


@dataclass(slots=True, eq=False)
class ResolutionDecree(Entity[Identifier]):
    """Entity capturing a ratified council decree."""

    council_name: str = ""
    decree_text: str = ""
    evidence_digest: Digest | None = None

    @property
    def authority_effect(self) -> str:
        """A supported proposal is never an execution or promotion license."""
        return "None"

    def __init__(self, council_name: str, decree_text: str, evidence_digest: Digest, decree_id: str | None = None) -> None:
        self.id = Identifier(decree_id or f"decree-{evidence_digest.value[:16]}")
        self.council_name = council_name
        self.decree_text = decree_text
        self.evidence_digest = evidence_digest
