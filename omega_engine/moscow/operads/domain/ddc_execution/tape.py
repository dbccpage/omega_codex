from __future__ import annotations

"""DDC tape receipt and request DTOs independent of persistence."""
from dataclasses import asdict, dataclass
from typing import Any, Sequence
from .operad_composition_receipt import OperadCompositionReceipt
from .parse_ddc_tape_request import ParseDdcTapeRequest
from .parse_ddc_tape_response import ParseDdcTapeResponse
