from __future__ import annotations

"""meta_operad.py
==============

Higher-Order Operadic Management Calculus (HOMC-v1).

Implements the candidate specification for Operadic Meta-Management (OMM):
  - OperadSpec (Level 2 operads O = (C, Sigma, circ, I))
  - OperadMorphism (Strict/weak morphisms preserving colours, arities, and ideals)
  - OperadicBimodule (Mediating heterogeneous cross-operad interactions)
  - ObstructionCohomology (H^0 invariant fences, H^1 first-order decoys, H^2 repair obstructions)
  - ReceiptMonad (Kleisli category of receipted operads with fail-closed composition)
  - OperadicEcology (The interacting multi-operad environment E = ({O_alpha}, {phi_ab}, {B_ab}))

AuthorityEffect: None.
"""
from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import yaml
from .cohomology_degree import CohomologyDegree
from .operad_management_error import OperadManagementError
from .morphism_violation_error import MorphismViolationError
from .bimodule_action_error import BimoduleActionError
from .obstruction_class import ObstructionClass
from .receipt import Receipt
from .operad_spec import OperadSpec
from .operad_morphism import OperadMorphism
from .operadic_bimodule import OperadicBimodule
from .operadic_ecology import OperadicEcology
from .meta_operad_operad_ecology_binding import OperadEcology
