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


class LedgerError(RuntimeError):
    """A typed refusal naming what the ledger would not do."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
