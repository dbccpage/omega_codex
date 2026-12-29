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


@dataclass(frozen=True, slots=True)
class PathClaim:
    """Standing of one vocabulary path. Absence is data, not an empty vocabulary."""

    path: str
    standing: str
    claim: str
    detail: str
