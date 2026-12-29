from __future__ import annotations

"""
Planar Trees and Operadic Associativity Witnesses.
==================================================

AuthorityEffect: None.
"""
from dataclasses import dataclass
from .colours import ColourSignature
from .errors import OperadAssociativityError
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .operation import OperationSignature
from .planar_tree import PlanarTree
from .planar_support import compose_colour_signatures
from .planar_support import _left_bracketing
from .planar_support import _right_bracketing
from .tree_composition_witness import TreeCompositionWitness
