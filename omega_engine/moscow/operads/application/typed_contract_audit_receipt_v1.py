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


@dataclass(frozen=True, slots=True)
class TypedContractAuditReceiptV1:
    contracts_digest: str
    catalog_digest: str
    subject_id: str
    spec_digest: str
    fixture_bank_id: str
    implementation_digest: str
    evaluation_receipt: AntiSkillEvaluationReceiptV2
    hits: tuple[()] | tuple[AntiSkillHitV1]
    disposition: Literal["CLEAN", "FINDING"]
    admission: Literal["Unadmitted"] = "Unadmitted"
    runtime_activation: Literal["HOLD"] = "HOLD"
    authority_effect: Literal["None"] = "None"
    receipt_id: str = ""

    def __post_init__(self) -> None:
        for value in (
            self.contracts_digest,
            self.subject_id,
            self.spec_digest,
            self.fixture_bank_id,
            self.implementation_digest,
        ):
            if type(value) is not str or _DIGEST.fullmatch(value) is None:
                raise ValueError("audit evidence requires canonical SHA-256 identifiers")
        if (
            type(self.catalog_digest) is not str
            or _CATALOG_DIGEST.fullmatch(self.catalog_digest) is None
        ):
            raise ValueError("audit catalog digest is invalid")
        self._validate_evidence_bindings()
        if (self.admission, self.runtime_activation, self.authority_effect) != (
            "Unadmitted",
            "HOLD",
            "None",
        ):
            raise ValueError("finite evidence cannot promote admission or activation")
        payload = asdict(self)
        payload.pop("receipt_id")
        expected = canonical_id("oewas.typed_contract.audit_receipt.v1", payload)
        if self.receipt_id and self.receipt_id != expected:
            raise ValueError("audit receipt identifier does not bind its content")
        object.__setattr__(self, "receipt_id", expected)

    def _validate_evidence_bindings(self) -> None:
        if type(self.evaluation_receipt) is not AntiSkillEvaluationReceiptV2:
            raise TypeError("audit requires an exact evaluation receipt")
        evaluation = self.evaluation_receipt
        if (
            evaluation.outcome != "COMPUTED_PASS"
            or evaluation.spec_digest != self.spec_digest
            or evaluation.fixture_bank_id != self.fixture_bank_id
            or (evaluation.implementation_digest != self.implementation_digest)
        ):
            raise ValueError("audit evaluation evidence is not a passing exact binding")
        if type(self.hits) is not tuple or any(
            (type(hit) is not AntiSkillHitV1 for hit in self.hits)
        ):
            raise TypeError("audit hits must be an exact typed tuple")
        if len(self.hits) > 1:
            raise ValueError("a single-detector receipt has at most one hit")
        if any((hit.subject_id != self.subject_id for hit in self.hits)):
            raise ValueError("audit hit belongs to a different subject")
        if self.disposition != ("FINDING" if self.hits else "CLEAN"):
            raise ValueError("audit disposition must follow actual hits")

    def to_dict(self) -> dict:
        """Emit exactly the dataclass fields, including typed evaluation and hits."""
        return json.loads(canonical_json_bytes(asdict(self)))
