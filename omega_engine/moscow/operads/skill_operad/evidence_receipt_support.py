from __future__ import annotations

import ast
import hashlib
import json
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, List, Literal, Optional, Sequence, Tuple

OpenObligationKind = Literal[
    "unverified_claim",
    "unavailable_gate",
    "type_precision_loss",
    "ambiguous_import",
    "missing_oracle",
    "anti_pattern_detected",
    "dirty_worktree",
    "packaging_mismatch",
    "counterexample_not_property_based",
    "architectural_smell",
    "security_or_resource_boundary",
    "escalation_required",
    "invariant_not_reexecutable",
]


def compute_normalized_source_sha256(source: str) -> str:
    """Computes SHA256 over AST-normalized Python source code."""
    try:
        tree = ast.parse(source)
        normalized = ast.dump(tree, annotate_fields=True, include_attributes=False)
        return hashlib.sha256(normalized.encode("utf-8")).hexdigest()
    except SyntaxError:
        cleaned = "\n".join((line.rstrip() for line in source.strip().splitlines()))
        return hashlib.sha256(cleaned.encode("utf-8")).hexdigest()
