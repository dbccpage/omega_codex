from __future__ import annotations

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
from .typed_contract_audit_support import (
    _CATALOG_DIGEST,
    _DIGEST,
    _LOCUS,
    _audit_package,
    _fresh_audit,
    _fresh_package,
    _refused,
    audit_typed_contracts,
    verify_typed_contract_admission,
)
from .typed_contract_audit_receipt_v1 import TypedContractAuditReceiptV1


@dataclass(frozen=True, slots=True)
class TypedContractInstructionAdmissionV1:
    """External signed instruction evidence; the detector remains unadmitted."""

    audit: TypedContractAuditReceiptV1
    instruction_admission: VerifiedInstructionAdmissionV01
    admission_scope: Literal["SIGNED_INSTRUCTION_ONLY"] = "SIGNED_INSTRUCTION_ONLY"

    def __post_init__(self) -> None:
        from .typed_contract_audit_receipt_v1 import TypedContractAuditReceiptV1

        if (
            type(self.audit) is not TypedContractAuditReceiptV1
            or type(self.instruction_admission) is not VerifiedInstructionAdmissionV01
            or self.admission_scope != "SIGNED_INSTRUCTION_ONLY"
            or self.audit.hits
            or (self.instruction_admission.request_digest != self.audit.subject_id)
            or (self.instruction_admission.authority_effect != "None")
        ):
            raise ValueError("instruction evidence requires the exact clean audit binding")

    def to_dict(self) -> dict:
        return json.loads(canonical_json_bytes(asdict(self)))
