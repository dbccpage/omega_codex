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
from ._model import _Model


class AntiOpSpec(_Model):
    op_id: str = Field(min_length=1)
    summary: str = Field(min_length=1)
    guards: str
    slot: int = Field(ge=0)
    inspects: str
    refusal: str = Field(min_length=1)
    binding: str | None = None
    typed_contract_id: str | None = None
