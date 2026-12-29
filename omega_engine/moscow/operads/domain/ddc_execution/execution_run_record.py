from __future__ import annotations

from dataclasses import dataclass
from .artifact_output import ArtifactOutput


@dataclass(frozen=True)
class ExecutionRunRecord:
    """Immutable single execution run entry for evidence_trace.json."""

    timestamp: str
    skill_name: str
    source_colours: tuple[str, ...]
    target_colour: str
    inputs: tuple[str, ...]
    output: ArtifactOutput
    residual_before: float
    residual_after: float
    residual_delta: float
    contractive: bool
    findings_count: int

    def __post_init__(self) -> None:
        if not isinstance(self.source_colours, tuple):
            object.__setattr__(self, "source_colours", tuple(self.source_colours))
        if not isinstance(self.inputs, tuple):
            object.__setattr__(self, "inputs", tuple(self.inputs))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        assert isinstance(other, ExecutionRunRecord)
        return (
            self.timestamp == other.timestamp
            and self.skill_name == other.skill_name
            and (self.source_colours == other.source_colours)
            and (self.target_colour == other.target_colour)
            and (self.inputs == other.inputs)
            and (self.output == other.output)
            and (self.residual_before == other.residual_before)
            and (self.residual_after == other.residual_after)
            and (self.residual_delta == other.residual_delta)
            and (self.contractive == other.contractive)
            and (self.findings_count == other.findings_count)
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.timestamp,
                self.skill_name,
                self.source_colours,
                self.target_colour,
                self.inputs,
                self.output,
                self.residual_before,
                self.residual_after,
                self.residual_delta,
                self.contractive,
                self.findings_count,
            )
        )
