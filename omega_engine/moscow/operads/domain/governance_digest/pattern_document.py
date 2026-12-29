"""PatternDocument record for governance digest and apply.

AuthorityEffect: None. Source observation or snapshot record.
Audits malformed patterns: missing frontmatter, unresolved duals, and empty
detection text remain representable as observations.
"""

from __future__ import annotations

from dataclasses import dataclass

from .constants import validate_sha256


@dataclass(frozen=True)
class PatternDocument:
    relative_path: str
    sha256: str
    pattern_id: str
    name: str
    category: str
    language: str
    dual_pattern: str
    frontmatter_keys: tuple[str, ...]
    detection_text: str
    applicability: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        # Defensively convert collection fields (Gap 2)
        object.__setattr__(self, "frontmatter_keys", tuple(str(x) for x in self.frontmatter_keys))
        object.__setattr__(self, "applicability", tuple(str(x) for x in self.applicability))

        if not isinstance(self.relative_path, str) or not self.relative_path:
            raise ValueError(f"relative_path must be a non-empty string, got {self.relative_path!r}")
        validate_sha256(self.sha256, "sha256")


# Compatibility alias
PatternDoc = PatternDocument
