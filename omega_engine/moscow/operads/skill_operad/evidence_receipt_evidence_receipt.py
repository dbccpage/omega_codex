from __future__ import annotations

import ast
import hashlib
import json
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, List, Literal, Optional, Sequence, Tuple
from .evidence_receipt_support import OpenObligationKind, compute_normalized_source_sha256
from .command_record import CommandRecord


@dataclass(frozen=True)
class EvidenceReceipt:
    """
    Evidence-bearing structured receipt produced by principal developer skills.
    Serves as the machine-readable residual carrier for operadic composition.
    """

    sys_executable: str
    python_version: str
    platform: str
    packaging_root: str
    layout: str
    git_head: Optional[str]
    git_status_dirty: bool
    changed_paths: Tuple[str, ...]
    change_sha256: str
    commands: Tuple[CommandRecord, ...]
    test_counts: Dict[str, int]
    coverage_delta: Optional[Dict[str, Any]] = None
    mutation_score: Optional[float] = None
    contract_discovery: str = "docstring_and_types"
    invariants: Tuple[str, ...] = ()
    counterexample_level: str = "concrete"
    antibodies_applied: Tuple[str, ...] = ()
    witnesses_found: Tuple[str, ...] = ()
    residual: Tuple[str, ...] = ()
    unverified_claims: Tuple[str, ...] = ()
    authority_effect: Literal["None"] = "None"

    def to_dict(self) -> Dict[str, Any]:
        """Serializes receipt into a dictionary."""
        data = asdict(self)
        return data

    def to_json(self, indent: int = 2) -> str:
        """Serializes receipt to JSON string."""
        return json.dumps(self.to_dict(), indent=indent)

    def is_clean(self) -> bool:
        """
        True if all gates passed, no open obligations remain, and no kill witnesses found.
        """
        return (
            len(self.residual) == 0
            and len(self.witnesses_found) == 0
            and (self.test_counts.get("failed", 0) == 0)
        )
