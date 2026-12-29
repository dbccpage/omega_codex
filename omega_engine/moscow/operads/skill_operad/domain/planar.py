from __future__ import annotations

"""Executable coloured planar multicategory (ordered operad fragment).

Strict colour matching, multi-ary substitution, residual absorption, free Term
trees. Not a symmetric operad — Sn action lives on the registry aggregate when
an operation is declared equivariant.

AuthorityEffect: None.
"""
from dataclasses import dataclass, field
from typing import Callable, List, Optional, Tuple
from .errors import DomainError
from .evidence import EMPTY, Residual
from .planar_support import Color
from .operad_error import OperadError
from .arity_mismatch import ArityMismatch
from .color_mismatch import ColorMismatch
from .argument_count_error import ArgumentCountError
from .colored_op import ColoredOp
from .planar_support import _is_pure_identity
from .planar_support import identity
from .planar_support import nullary
from .term import Term
from .planar_support import formal_compose
from .planar_support import receipt_to_residual
