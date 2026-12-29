"""TextDocument record for governance digest and apply.

AuthorityEffect: None. Source observation or snapshot record.
"""

from __future__ import annotations

from dataclasses import dataclass

from .constants import validate_sha256


@dataclass(frozen=True)
class TextDocument:
    corpus: str
    relative_path: str
    sha256: str
    text: str

    def __post_init__(self) -> None:
        if not isinstance(self.corpus, str) or not self.corpus:
            raise ValueError(f"corpus must be a non-empty string, got {self.corpus!r}")
        if not isinstance(self.relative_path, str) or not self.relative_path:
            raise ValueError(f"relative_path must be a non-empty string, got {self.relative_path!r}")
        if not isinstance(self.text, str):
            raise TypeError(f"text must be a string, got {type(self.text).__name__}")
        validate_sha256(self.sha256, "sha256")


# Compatibility alias
TextDoc = TextDocument
