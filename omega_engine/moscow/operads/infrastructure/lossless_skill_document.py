from __future__ import annotations
from dataclasses import dataclass
from pathlib import Path
from typing import Any
import yaml
from .lossless_skill_parser_support import FENCE, parse_bytes, parse_path, round_trips


@dataclass(frozen=True, slots=True)
class LosslessSkillDocument:
    """A skill document held as its parts, in order, unmodified.

    Every field is raw bytes taken from the source. Concatenating them in
    declaration order reproduces the input, and there is no other operation --
    so losslessness is a property of the shape rather than of the care taken.
    """

    open_fence: bytes
    frontmatter: bytes
    close_fence: bytes
    body: bytes

    def render(self) -> bytes:
        """Reassemble. Equal to the input bytes for any document this parsed."""
        return self.open_fence + self.frontmatter + self.close_fence + self.body

    @property
    def newline(self) -> bytes:
        """The line ending this document actually uses, recorded not normalised."""
        return b"\r\n" if b"\r\n" in self.open_fence else b"\n"

    @property
    def frontmatter_text(self) -> str:
        return self.frontmatter.decode("utf-8")

    def frontmatter_mapping(self) -> dict[str, Any]:
        """The lossy reading view, kept separate from the lossless bytes.

        Callers that want to *understand* the frontmatter use this. Callers that
        want to *write the file back* use `render` and never touch it, so a
        mapping round trip can never be mistaken for a document round trip.
        """
        from .lossless_parse_error import LosslessParseError

        try:
            data = yaml.safe_load(self.frontmatter_text)
        except yaml.YAMLError as exc:
            raise LosslessParseError(
                "MALFORMED_YAML", f"frontmatter is not valid YAML: {exc}"
            ) from exc
        return data if isinstance(data, dict) else {}

    @property
    def frontmatter_keys(self) -> tuple[str, ...]:
        """Declared keys in source order.

        `frontmatter_mapping()` loses order on some YAML loaders and gives no
        signal about duplicates. Reading the lines keeps both.
        """
        keys: list[str] = []
        for raw_line in self.frontmatter_text.splitlines():
            stripped = raw_line.strip()
            if not stripped or stripped.startswith("#"):
                continue
            if raw_line[:1] in {" ", "\t", "-"}:
                continue
            key, separator, _ = raw_line.partition(":")
            if separator:
                keys.append(key.strip())
        return tuple(keys)
