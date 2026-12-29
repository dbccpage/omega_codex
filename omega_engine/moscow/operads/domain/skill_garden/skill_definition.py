"""Skill definition domain entity with colour signature and deny patterns.

AuthorityEffect: None
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class SkillDefinition:
    """Imported skill specification with colour typing, deny patterns, and token cost."""

    name: str
    description: str = ""
    body: str = ""
    in_colour: str = "RawDraft"
    out_colour: str = "NormalizedWire"
    deny_patterns: tuple[str, ...] = ()
    is_idempotent: bool = False
    token_cost: int = 0
    path: str = ""
    prompt_digest: str = ""
    #: Frontmatter keys not interpreted by the importer, as (key, canonical-JSON value) pairs.
    metadata: tuple[tuple[str, str], ...] = ()
