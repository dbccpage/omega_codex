from __future__ import annotations

"DDC Tape to Colored Operad Morphism Parser.\n\nTranslates Discrete Deformation Calculus (DDC) 8-letter event tapes (ddc.jsonl)\ninto verified planar colored operad morphisms, enforces candidate runtime laws,\nand computes exact rational residual contraction receipts.\n\nAuthorityEffect: None.\n"
from datetime import datetime, timezone
import hashlib
import json
import sys
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, Mapping, Sequence
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

try:
    from .coloured_operad import Colour, ColouredOperad, Operation
    from .coloured_operad import EMPTY, ColoredOp, Residual
except (ImportError, ValueError):
    from coloured_operad import Colour, ColouredOperad, Operation
    from coloured_operad import EMPTY, ColoredOp, Residual
from .ddc_operad_parser_support import DDC_CANONICAL_LETTERS
from .ddc_operad_parser_support import LETTER_SYNONYMS
from .ddc_operad_parser_support import SORT_STATE
from .ddc_operad_parser_support import SORT_PROOF
from .ddc_operad_parser_support import SORT_RECEIPT
from .ddc_operad_parser_support import SORT_AUDIT
from .ddc_operad_parser_support import SORT_CONTRACT
from .ddc_operad_parser_support import SORT_LEDGER
from .ddc_operad_parser_support import SORT_CODE
from .ddc_operad_parser_support import SORT_PAPER
from .ddc_operad_parser_support import OPERAD_MAPPING_DEFAULTS
from .ddc_operad_parser_support import _canonical_fraction
from .ddc_operad_parser_support import _format_fraction
from .ddc_operad_parser_support import _normalize_letter
from .ddc_parsed_step import DdcParsedStep
from .ddc_morphism_mapping import DdcMorphismMapping
from .operad_composition_receipt import OperadCompositionReceipt
from .ddc_operad_parser_ddc_operad_parser import DdcOperadParser
from .ddc_operad_parser_support import _EXPORTS as __all__
