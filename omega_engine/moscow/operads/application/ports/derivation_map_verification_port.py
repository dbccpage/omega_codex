"""Port for sovereign native operadic derivation map verification.

AuthorityEffect: None.
"""

from __future__ import annotations

from abc import ABC, abstractmethod
from collections.abc import Sequence

from ...domain.prompt_hierarchy.derivation_map_operad_report import DerivationMapOperadReport
from ...domain.prompt_hierarchy.prompt_tree_node import PromptTreeNode


class DerivationMapVerificationPort(ABC):
    """Port for verifying derivation map operad composition against sovereign Rust."""

    @abstractmethod
    def verify_composition(
        self,
        nodes: Sequence[PromptTreeNode],
        diagnostic_report: DerivationMapOperadReport | None = None,
    ) -> DerivationMapOperadReport:
        """Verify the operadic composition of a prompt derivation map using compiled Rust.

        When verified via compiled Rust, the returned report has verification_scope='native_verified'.
        """
        ...


__all__ = ["DerivationMapVerificationPort"]
