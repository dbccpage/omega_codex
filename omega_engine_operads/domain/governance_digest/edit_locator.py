"""EditLocator record for governance digest and apply.

AuthorityEffect: None. Validated domain values expressing permitted edits.
"""

from __future__ import annotations

from dataclasses import dataclass

from .constants import KNOWN_LOCATOR_MODES


@dataclass(frozen=True)
class EditLocator:
    """How a proposal finds its edit site.

    ``replace`` uses ``old_text`` and requires one occurrence.
    ``insert_before`` and ``insert_after`` use ``anchor_text`` and require one occurrence.
    ``new_heading`` is set for a new invariant and must be absent in the pre-edit text.
    """

    mode: str
    old_text: str = ""
    anchor_text: str = ""
    new_heading: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.mode, str) or self.mode not in KNOWN_LOCATOR_MODES:
            raise ValueError(
                f"Invalid locator mode: {self.mode!r}. Must be one of {sorted(KNOWN_LOCATOR_MODES)}"
            )
        if self.mode == "replace":
            if not isinstance(self.old_text, str) or not self.old_text:
                raise ValueError("EditLocator with mode 'replace' requires non-empty old_text")
        elif self.mode in {"insert_before", "insert_after"}:
            if not isinstance(self.anchor_text, str) or not self.anchor_text:
                raise ValueError(
                    f"EditLocator with mode {self.mode!r} requires non-empty anchor_text"
                )
        if not isinstance(self.new_heading, str):
            raise TypeError(f"new_heading must be a string, got {type(self.new_heading).__name__}")
