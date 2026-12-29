from __future__ import annotations

from enum import Enum


class OperadColour(str, Enum):
    """Admitted finite colors in the colored operad fibration."""

    AUDIT = "Audit"
    CODE = "Code"
    CONTRACT = "Contract"
    DIAGRAM = "Diagram"
    LEDGER = "Ledger"
    PAPER = "Paper"
    POST = "Post"
    PROOF = "Proof"
    RECEIPT = "Receipt"
    STATE = "State"
