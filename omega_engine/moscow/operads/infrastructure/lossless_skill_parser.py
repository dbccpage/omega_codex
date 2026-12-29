from __future__ import annotations

'Split a skill document without transforming it.\n\n`EPIC-OE-OEWAS-002` names that split `SkillBytePartition`. The four spans are\nthe partition. `render` concatenates them. There is no `LosslessSkillParser`\nclass and no YAML AST.\n\n`parse_skill_frontmatter` in `fs_reader.py` is the reading parser and is\ndeliberately lossy: it returns a mapping, which discards key order, comments,\nindentation style, quoting, blank lines, the body, and the file\'s line endings.\nThat is correct for asking "what does this skill declare" and unusable for\nanything that writes a skill back.\n\nThis parser is lossless by *construction* rather than by care. It never\ntransforms; it only records where the boundaries are and keeps every byte on one\nside or the other. `render()` concatenates the parts in order, so\n`render(parse(x)) == x` holds because there is no step at which a byte could\nchange -- not because a round-trip was tested afterwards and happened to agree.\n\nThe distinction matters. A parser that reconstructs from a model is lossless\nonly for the cases someone thought to test; a parser that partitions is lossless\nfor every input it accepts, including the ones nobody anticipated. The test suite\nstill runs the whole estate through it, because "by construction" is a claim and\n110 real files are evidence.\n\nLine endings are recorded but never normalised. This repository is LF-only, and\na writer that silently converted CRLF would dirty a file it was asked to edit --\nthe defect sprint 005 found in the macro generator and sprint 002 found in the\ncognitive-warfare gate, twice over.\n\n`AuthorityEffect: None`.\n'
from dataclasses import dataclass
from pathlib import Path
from typing import Any
import yaml
from .lossless_skill_parser_support import FENCE
from .lossless_parse_error import LosslessParseError
from .lossless_skill_document import LosslessSkillDocument
from .lossless_skill_parser_support import parse_bytes
from .lossless_skill_parser_support import parse_path
from .skill_byte_partition import SkillBytePartition
from .lossless_skill_parser_support import round_trips
from .lossless_skill_parser_support import _EXPORTS as __all__
