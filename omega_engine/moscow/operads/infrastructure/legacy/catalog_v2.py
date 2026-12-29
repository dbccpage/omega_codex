from __future__ import annotations

"Versioned typed bindings for the derived WAS estate catalog.\n\nThe V2 catalog does not replace ``.agents``.  It binds selected legacy-current\nbytes to small immutable records that can be consumed by OEAS without granting\nexecution, admission, or transition authority.\n"
import hashlib
import json
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any
from .models import (
    DECLARATION_STRICT_EXPLICIT,
    CatalogAntiSkillRefV1,
    EstateCatalogSnapshotV1,
    SkillOperationV1,
)
from .catalog_v2_support import SCHEMA_ESTATE_CATALOG_V2
from .catalog_v2_support import LIFECYCLE_STATES
from .catalog_v2_support import SOURCE_ROLES
from .catalog_v2_support import _text
from .catalog_v2_support import _integer
from .catalog_v2_support import _tuple_text
from .catalog_v2_support import _sha256
from .catalog_v2_support import _authority_none
from .catalog_v2_support import canonical_json_bytes
from .source_span_v1 import SourceSpanV1
from .instruction_atom_binding_v1 import InstructionAtomBindingV1
from .skill_lifecycle_binding_v1 import SkillLifecycleBindingV1
from .skill_family_binding_v1 import SkillFamilyBindingV1
from .meta_skill_binding_v1 import MetaSkillBindingV1
from .node_assignment_v1 import NodeAssignmentV1
from .declared_substitution_binding_v1 import DeclaredSubstitutionBindingV1
from .estate_catalog_v2 import EstateCatalogV2
from .catalog_v2_support import _EXPORTS as __all__
