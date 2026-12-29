"""Research Paper Anti-Skill Definition.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class AntiSkillDefinition:
    """Definition of an active research paper anti-skill."""

    number: int
    id: str
    name: str
    severity: str  # "BLOCKER", "MAJOR", "MINOR"
    description: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")


__all__ = ["AntiSkillDefinition"]
