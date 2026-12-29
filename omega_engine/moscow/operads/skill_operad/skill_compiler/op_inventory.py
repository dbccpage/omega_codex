from __future__ import annotations

if __package__ in (None, ""):
    import sys as _entry_sys
    from pathlib import Path as _EntryPath

    _entry_sys.path.insert(0, str(_EntryPath(__file__).resolve().parents[5]))
    __package__ = "omega_engine.moscow.operads.skill_operad.skill_compiler"
"Operad v2 op inventory: skills refined into small typed ops and anti-ops, checked as a tree.\n\nThe v1 operad (``json/operad_signature.json``) registers each skill as one coarse operation.\n``yaml/op_inventory.yaml`` refines a skill into ops with one output each, wired as a planar\ntree, and anti-ops that guard one input slot of one op. This module loads the inventory with\ntyped models and checks it:\n\n- ``OI1_SCHEMA``: the file parses into the models below.\n- ``OI2_PORT``: every port is an admitted colour or a declared ``Colour.subcolour``.\n- ``OI3_DUPLICATE_OP``: op and anti-op ids are unique across the inventory.\n- ``OI4_WIRING``: the wiring names declared ops, and every wire matches arity and port exactly\n  (checked by building the tree with ``planar.formal_compose``).\n- ``OI5_REFINES``: the tree's leaves, read as base colours, are the coarse op's source colours\n  in order, and its root is the coarse op's target colour.\n- ``OI6_UNUSED_OP``: every declared op appears in the wiring.\n- ``OI7_ANTI_OP``: an anti-op guards a declared op, at a slot it has, with that slot's port.\n- ``OI8_BINDING``: a ``binding`` names a tracked file and a symbol defined in it.\n\n``skill_term`` returns the checked tree, so a caller can walk a skill as composable ops;\n``wire_term`` does the same for any wiring over a set of ops (the resolver's composites).\n\nUsage::\n\n    python -m omega_engine.moscow.operads.skill_operad.skill_compiler.op_inventory         --repo-root .\n\nAuthorityEffect: None. Reads the inventory, the v1 signature and bound source files.\n"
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
from .op_inventory_support import SCHEMA_VERSION
from .op_inventory_support import INVENTORY_PATH
from .op_inventory_support import PRIMARY_SIGNATURE_PATH
from .op_inventory_support import LEGACY_SIGNATURE_PATH
from .op_inventory_support import SIGNATURE_PATH
from ._model import _Model
from .host_binding import HostBinding
from .pfp_turn_binding import PfpTurnBinding
from .op_spec import OpSpec
from .anti_op_spec import AntiOpSpec
from .wire import Wire
from .skill_decomposition import SkillDecomposition
from .op_inventory_op_inventory import OpInventory
from .finding import Finding
from .op_inventory_support import load_inventory
from .op_inventory_support import _colored_op
from .op_inventory_support import wire_term
from .op_inventory_support import skill_term
from .op_inventory_support import _symbol_defined
from .op_inventory_support import _binding_error
from .op_inventory_support import _coarse_ops
from .op_inventory_support import check_inventory
from .op_inventory_support import summary
from .op_inventory_support import main

if __name__ == "__main__":
    sys.exit(main())
