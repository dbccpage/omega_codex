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


class SiteRole(str, Enum):
    """Declares the vocabulary, or merely uses it.

    M0 asks for duplicates to be identified. A consumer is not a duplicate: it
    would not drift, because it holds no copy of the list. Conflating the two
    inflates the duplication count and hides which sites a future ADR actually
    has to reconcile.
    """

    DECLARATION = "DECLARATION"
    CONSUMER = "CONSUMER"
