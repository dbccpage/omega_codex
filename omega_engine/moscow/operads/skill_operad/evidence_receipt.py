from __future__ import annotations

"""evidence_receipt.py

Structured EvidenceReceipt and CommandRecord carrier schemas for 1-ary colored
operad morphisms. Supports machine-readable residual obligations, contract
discovery tracking, ranked counterexample strength, and antibody reports.

AuthorityEffect: None.
"""
import ast
import hashlib
import json
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, List, Literal, Optional, Sequence, Tuple
from .evidence_receipt_support import OpenObligationKind
from .command_record import CommandRecord
from .evidence_receipt_evidence_receipt import EvidenceReceipt
from .evidence_receipt_support import compute_normalized_source_sha256
