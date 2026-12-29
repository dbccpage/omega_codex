"""Planar residual-coloured terms and partial substitution.

The terms are finite trees with ordered, explicitly retained free input slots.
They carry no execution or authority by themselves.
"""

from __future__ import annotations

from .free_multicategory import FreeMulticategory
from .multicategory_term import MulticategoryTerm

__all__ = ["FreeMulticategory", "MulticategoryTerm"]
