"""Cemetery DAG Mining and Epistemic Antibody Extraction.

Retrospective DAG mining of failed turns to extract typed antibodies without
smuggling unverified assumptions.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, Optional, Set, Tuple


@dataclass(frozen=True)
class CemeteryDAGNode:
    """A tombstone record of a failed proposal or refused turn in the Cemetery DAG."""

    node_id: str
    failed_rune: str
    obstruction_type: str
    parent_ids: Tuple[str, ...] = field(default_factory=tuple)
    raw_snippet: str = ""
    mined_antibody: Optional[str] = None
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")


class CemeteryDAGMiner:
    """Mines antibodies from failed execution branches in the Cemetery DAG."""

    def __init__(self) -> None:
        self._nodes: Dict[str, CemeteryDAGNode] = {}

    def add_failure(
        self,
        node_id: str,
        failed_rune: str,
        obstruction_type: str,
        parent_ids: Tuple[str, ...] = (),
        raw_snippet: str = "",
    ) -> CemeteryDAGNode:
        # Antibody format: typed antimorphism against the specific defect
        antibody = f"ANTIBODY::{obstruction_type.upper()}::FAIL_{failed_rune}"
        node = CemeteryDAGNode(
            node_id=node_id,
            failed_rune=failed_rune,
            obstruction_type=obstruction_type,
            parent_ids=parent_ids,
            raw_snippet=raw_snippet,
            mined_antibody=antibody,
            authority_effect="None",
        )
        self._nodes[node_id] = node
        return node

    def get_antibodies(self) -> Set[str]:
        return {n.mined_antibody for n in self._nodes.values() if n.mined_antibody}
