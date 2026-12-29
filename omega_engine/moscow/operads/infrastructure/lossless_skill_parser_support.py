from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any
import yaml

FENCE = b"---"


def parse_bytes(raw: bytes) -> LosslessSkillDocument:
    """Partition a skill document. Nothing is decoded, normalised or rewritten."""
    from .lossless_parse_error import LosslessParseError
    from .lossless_skill_document import LosslessSkillDocument

    if type(raw) is not bytes:
        raise LosslessParseError("NOT_BYTES", "a lossless parse needs the raw bytes")
    if not raw.startswith(FENCE):
        raise LosslessParseError(
            "NO_FRONTMATTER",
            "skill document has no frontmatter block; a skill that declares no signature must not be given a defaulted one",
        )
    first_break = raw.find(b"\n")
    if first_break == -1:
        raise LosslessParseError("UNTERMINATED_FENCE", "the opening fence has no line ending")
    open_fence = raw[: first_break + 1]
    remainder = raw[first_break + 1 :]
    index = 0
    while True:
        line_break = remainder.find(b"\n", index)
        line = remainder[index : line_break + 1 if line_break != -1 else len(remainder)]
        if line.rstrip(b"\r\n") == FENCE:
            close_start = index
            close_end = line_break + 1 if line_break != -1 else len(remainder)
            return LosslessSkillDocument(
                open_fence=open_fence,
                frontmatter=remainder[:close_start],
                close_fence=remainder[close_start:close_end],
                body=remainder[close_end:],
            )
        if line_break == -1:
            raise LosslessParseError(
                "UNTERMINATED_FENCE", "frontmatter block is never closed by a --- line"
            )
        index = line_break + 1


def parse_path(path: Path) -> LosslessSkillDocument:
    """Read a skill document in binary. Text mode would translate line endings."""
    from .lossless_parse_error import LosslessParseError

    target = Path(path)
    if not target.is_file():
        raise LosslessParseError("MISSING", f"skill document is missing: {target}")
    return parse_bytes(target.read_bytes())


def round_trips(path: Path) -> bool:
    """Whether parsing and rendering reproduces the file byte for byte."""
    target = Path(path)
    return parse_path(target).render() == target.read_bytes()


_EXPORTS = [
    "FENCE",
    "LosslessParseError",
    "LosslessSkillDocument",
    "SkillBytePartition",
    "parse_bytes",
    "parse_path",
    "round_trips",
]

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .lossless_skill_document import LosslessSkillDocument
