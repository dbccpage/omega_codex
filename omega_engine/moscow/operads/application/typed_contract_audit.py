from __future__ import annotations

"""Finite, freshly replayed typed-contract evidence; live activation stays held.

The compiler is injected by the composition root. Neither a catalog declaration
nor this receipt grants anti-skill admission or production activation.
AuthorityEffect: None.
"""
import json
import re
from collections.abc import Callable
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Literal
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from ..domain.anti_skills import (
    AntiSkillEvaluationReceiptV2,
    AntiSkillFixtureBankV1,
    AntiSkillHitV1,
    AntiSkillSpecV2,
    AntiSkillSubjectV1,
    canonical_id,
    canonical_json_bytes,
)
from ..domain.capability_catalog_v1 import (
    CapabilityCatalogV1,
    decode_capability_catalog,
    encode_capability_catalog,
)
from ..domain.entities.typed_contract_package import CompiledTypedPackageV1
from .anti_skill.anti_skill_v2 import evaluate_antiskill_fixture_bank
from .woland_candidate_plan import PlanNodeV01, PlanRefusal
from .woland_instruction_admission import (
    InstructionAdmissionRefusal,
    VerifiedInstructionAdmissionV01,
    verify_signed_instruction_admission,
)
from .woland_task_selection import (
    WolandCandidateRouteV01,
    WolandTaskShapeV01,
    select_candidate_plan,
)
from .typed_contract_audit_support import _LOCUS
from .typed_contract_audit_support import _DIGEST
from .typed_contract_audit_support import _CATALOG_DIGEST
from .typed_contract_audit_receipt_v1 import TypedContractAuditReceiptV1
from .typed_contract_audit_support import _refused
from .typed_contract_audit_support import _fresh_package
from .typed_contract_audit_support import _audit_package
from .typed_contract_audit_support import _fresh_audit
from .typed_contract_audit_support import audit_typed_contracts
from .typed_contract_instruction_admission_v1 import TypedContractInstructionAdmissionV1
from .typed_contract_audit_support import verify_typed_contract_admission
