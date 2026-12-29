from __future__ import annotations
import ast
import json
import re
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from .colour_vocabulary_ledger_support import (
    BULK_INGEST,
    CANONICAL_ORDER,
    CAPABILITY_SLICES,
    NUMBER_WORDS,
    OPERAD_COLOURS_MODULE,
    OPERAD_SIGNATURE,
    PLANAR_SUBSTITUTION,
    RUST_MODEL,
    _python_string_collection,
    _refuse_missing_rust_model,
    _string_constants,
    build_ledger,
    disagreements,
    find_consumers,
    find_declaration_sites,
    read_claimed_site_count,
    read_rust_colours,
    rust_model_status,
)
from .site_role import SiteRole


@dataclass(frozen=True, slots=True)
class VocabularySite:
    path: str
    symbol: str
    role: SiteRole
    colours: frozenset[str]

    def __post_init__(self) -> None:
        from .ledger_error import LedgerError
        from .site_role import SiteRole

        if not self.path or not self.symbol:
            raise LedgerError("BAD_SITE", "a site needs a path and a symbol")
        if self.role is SiteRole.DECLARATION and (not self.colours):
            raise LedgerError(
                "EMPTY_DECLARATION",
                f"{self.path}:{self.symbol} declares no colours; an empty vocabulary agrees with nothing and would read as consistent",
            )
