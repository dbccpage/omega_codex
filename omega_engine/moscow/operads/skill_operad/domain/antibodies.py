from __future__ import annotations

"""Antibody Battery, AntiMorphisms, and Code Invariants.

Dual operator to forward operations:
  Antibody : (Code x EvidenceReceipt) -> Witness | StrengthenedResidual
AuthorityEffect: None.
"""
import ast
from dataclasses import dataclass
from typing import Any, Callable, List, Optional, Tuple
from .evidence import ConcreteWitness, Residual, Witness
from .anti_morphism import AntiMorphism
from .ast_pattern_visitor import ASTPatternVisitor
from .antibodies_support import scan_source_for_pitfalls
from .antibodies_support import make_ast_pattern_antibody
from .antibodies_support import pullback_antibody
