from __future__ import annotations

"""Homotopy Type Theory (HoTT) Path Groupoids, Fibrational Transport, and 2-Cell Homotopies.

AuthorityEffect: None.
"""
from dataclasses import dataclass, field
from typing import Any, Callable, Generic, List, Optional, Sequence, Tuple, TypeVar
from .antibodies import AntiMorphism
from .evidence import HallucinationWitness, PathObstructionWitness, Residual, Witness, EMPTY
from .hott_support import T
from .path import Path
from .hott_support import refl
from .hott_support import identity_path
from .hott_support import transport_along_path
from .hott_support import transport
from .homotopy2_cell import Homotopy2Cell
