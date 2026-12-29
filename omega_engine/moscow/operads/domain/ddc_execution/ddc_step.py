from __future__ import annotations

"""DEPRECATED: Operations math shim for DDC action records and runtime laws.

AuthorityEffect: None.

Milestone M1 Deprecation Notice (gemini_001.md §2.2 G1-OPS.4):
Direct DDC runtime law checking and tape verification in operations are deprecated
in favor of the DDC module omega_wdp::ddc (op_verification.rs, parser.rs)
and workflow operad parsers (DdcOperadParser).

Canonical Destinations:
- Rust Crate: omega_engine/crates_rs/omega_wdp/src/ddc/
  - src/op_verification.rs (The 8 candidate runtime laws verification)
  - src/dda_alphabet.rs (DdaOp and 8-rune alphabet)
  - src/dda_trace.rs (Merkle row hash chaining)
  - src/parser.rs (DdcTapeParser)
- Workflows Parser: omega_engine.moscow.operads.skill_operad.ddc_operad_parser.DdcOperadParser
- CLI Binary: omega_ddc_parse
"""
import hashlib
import json
import warnings
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Any, Sequence
from .errors import Refusal
from .ddc_step_support import DDC_SHIM_DEPRECATED_REFUSAL
from .ddc_step_support import emit_ddc_shim_deprecation_warning
from .ddc_rune import DdcRune
from .ddc_step_support import CANONICAL_RUNES
from .ddc_step_support import RUNE_SYNONYMS
from .ddc_step_support import normalize_rune
from .ddc_record import DdcRecord
from .ddc_step_support import (
    verify_merkle_chain,
    verify_ddc_candidate_laws,
    compute_transition_hash_v2,
    verify_transition_merkle_chain,
    LEGACY_PAYLOAD_MERKLE_PROFILE,
    TRANSITION_MERKLE_PROFILE_V2,
)

