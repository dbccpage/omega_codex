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
from .vocabulary_site import VocabularySite


@dataclass(frozen=True, slots=True)
class OwnerLedger:
    declarations: tuple[VocabularySite, ...]
    consumers: tuple[VocabularySite, ...]
    claimed_site_count: int

    def drift(self) -> tuple[str, ...]:
        return disagreements(self.declarations)

    def undercount(self) -> int:
        """How many declaration sites exist beyond the number claimed."""
        return len(self.declarations) - self.claimed_site_count

    def render(self) -> str:
        lines = [
            "=== OPERAD COLOUR VOCABULARY OWNER LEDGER ===",
            f"declaration sites : {len(self.declarations)}",
            f"claimed in source : {self.claimed_site_count}",
            f"consumers         : {len(self.consumers)}",
            f"canonical owner   : none selected (epic section 4 open obligation)",
            "",
            "declarations:",
        ]
        for site in self.declarations:
            lines.append(f"  {len(site.colours):2d}  {site.path}:{site.symbol}")
        lines.append("")
        lines.append("consumers:")
        for site in self.consumers:
            lines.append(f"  {len(site.colours):2d}  {site.path}:{site.symbol}")
        drift = self.drift()
        lines.append("")
        lines.append(f"drift: {('none' if not drift else '')}")
        lines.extend((f"  {problem}" for problem in drift))
        return "\n".join(lines)
