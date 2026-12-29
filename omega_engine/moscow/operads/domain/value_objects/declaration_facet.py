from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Optional
from .content_digest import ContentDigest


class DeclarationFacet(str, Enum):
    DECLARED = "Declared"
    ABSTRACT = "Abstract"
    SYNTHESIZED = "Synthesized"
