from __future__ import annotations

import hashlib
import json
from typing import Annotated, Literal, Union
from pydantic import BaseModel, ConfigDict, Field, TypeAdapter, model_validator
from ..domain.anti_skills.anti_skill_v2 import PredicateAtomV1, PredicateExpressionV1
from ..domain.anti_skills.json_wire import loads_strict_json
from ..domain.capability_catalog_v1 import ResourceRefV1
from .typed_capabilities_v1_support import (
    Colour,
    Identifier,
    PROFILE,
    ROOT,
    SCHEMA,
    Text,
    WireType,
    canonical_bytes,
    contract_json_schema,
    digest_bytes,
    parse_typed_capability,
)
from .anti_pattern_wire_v1 import AntiPatternWireV1
from .anti_skill_wire_v1 import AntiSkillWireV1
from .antibody_wire_v1 import AntibodyWireV1
from .helpful_pattern_wire_v1 import HelpfulPatternWireV1
from .rule_wire_v1 import RuleWireV1
from .skill_wire_v1 import SkillWireV1

TypedCapabilityV1 = Annotated[
    Union[
        SkillWireV1,
        AntiSkillWireV1,
        RuleWireV1,
        HelpfulPatternWireV1,
        AntiPatternWireV1,
        AntibodyWireV1,
    ],
    Field(discriminator="kind"),
]
