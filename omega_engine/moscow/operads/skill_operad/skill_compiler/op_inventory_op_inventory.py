from __future__ import annotations

import argparse
import ast
import json
import sys
from collections import Counter
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Literal, Union
import yaml
from pydantic import BaseModel, ConfigDict, Field, ValidationError
from omega_engine.moscow.operads.domain.ddc_execution.constants import ADMITTED_FINITE_COLOURS
from omega_engine.moscow.operads.skill_operad.domain.planar import (
    ArityMismatch,
    ColoredOp,
    ColorMismatch,
    Term,
    formal_compose,
    nullary,
)
from .op_inventory_support import (
    INVENTORY_PATH,
    LEGACY_SIGNATURE_PATH,
    PRIMARY_SIGNATURE_PATH,
    SCHEMA_VERSION,
    SIGNATURE_PATH,
    _binding_error,
    _coarse_ops,
    _colored_op,
    _symbol_defined,
    check_inventory,
    load_inventory,
    main,
    skill_term,
    summary,
    wire_term,
)
from .skill_decomposition import SkillDecomposition
from ._model import _Model


class OpInventory(_Model):
    schema_version: Literal["omega.oewas.op_inventory.v2", "omega.oewas.op_inventory.v3"]
    subcolours: dict[str, tuple[str, ...]] = {}
    skills: tuple[SkillDecomposition, ...]
