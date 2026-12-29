from __future__ import annotations

import ast
from dataclasses import dataclass
from typing import Any, List, Sequence, Tuple
from .ast_checkers_support import scan_candidate_ast_for_anti_skills


@dataclass(frozen=True, slots=True)
class AstAntiSkillFinding:
    """A deterministic AST violation identified during candidate prosecution."""

    kind: str
    description: str
    line_number: int
    column: int
    node_type: str
    severity: str = "BLOCKER"

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "description": self.description,
            "line_number": self.line_number,
            "column": self.column,
            "node_type": self.node_type,
            "severity": self.severity,
        }
