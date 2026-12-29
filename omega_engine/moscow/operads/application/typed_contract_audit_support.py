from __future__ import annotations

import json
import re
from collections.abc import Callable
from dataclasses import asdict, dataclass
from pathlib import Path
from ..domain.signature_verifier_port import SignatureVerifierPort
from ..domain.implementation_source_port import ImplementationSourcePort
from .anti_skill.anti_skill_v2 import anti_skill_v2_implementation_digest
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

_LOCUS = "oewas.typed_contract_audit"
_DIGEST = re.compile("sha256:[0-9a-f]{64}\\Z")
_CATALOG_DIGEST = re.compile("[0-9a-f]{64}\\Z")


def _refused(code: str, message: str) -> Err[Refusal]:
    return Err(Refusal(code, message, _LOCUS))


def _fresh_package(
    compile_current: Callable[[], CompiledTypedPackageV1],
) -> Result[CompiledTypedPackageV1, Refusal]:
    if not callable(compile_current):
        return _refused("TYPED_CONTRACT_SOURCE_REFUSED", "fresh compiler callback is required")
    try:
        package = compile_current()
        if (
            type(package) is not CompiledTypedPackageV1
            or type(package.catalog) is not CapabilityCatalogV1
            or type(package.anti_spec) is not AntiSkillSpecV2
            or (type(package.fixture_bank) is not AntiSkillFixtureBankV1)
            or (type(package.contracts_digest) is not str)
            or (_DIGEST.fullmatch(package.contracts_digest) is None)
        ):
            return _refused(
                "TYPED_CONTRACT_PACKAGE_REFUSED", "compiler returned an invalid typed package"
            )
        decode_capability_catalog(encode_capability_catalog(package.catalog))
        return Ok(package)
    except (OSError, TypeError, ValueError, RecursionError) as exc:
        return _refused(
            "TYPED_CONTRACT_SOURCE_REFUSED", f"fresh compilation failed ({type(exc).__name__})"
        )


def _audit_package(
    subject: AntiSkillSubjectV1,
    package: CompiledTypedPackageV1,
    expected_contracts_digest: str | None,
    implementation_digest: str,
) -> Result[TypedContractAuditReceiptV1, Refusal]:
    from .typed_contract_audit_receipt_v1 import TypedContractAuditReceiptV1

    if expected_contracts_digest is not None and (
        type(expected_contracts_digest) is not str
        or _DIGEST.fullmatch(expected_contracts_digest) is None
        or expected_contracts_digest != package.contracts_digest
    ):
        return _refused(
            "TYPED_CONTRACT_BINDING_MISMATCH",
            "current contracts differ from the external digest binding",
        )
    replayed = evaluate_antiskill_fixture_bank(
        (package.anti_spec,), package.fixture_bank, implementation_digest=implementation_digest
    )
    if isinstance(replayed, Err):
        return replayed
    (evaluation,) = replayed.value
    if evaluation.outcome != "COMPUTED_PASS":
        return _refused("TYPED_CONTRACT_CONTROLS_FAILED", "fresh fixture evidence did not pass")
    spec = package.anti_spec
    hits = (
        (
            AntiSkillHitV1(
                spec_id=spec.spec_id,
                failure_code=spec.failure_code,
                disposition=spec.disposition,
                subject_id=subject.subject_id,
                protected_fields=spec.protected_fields,
            ),
        )
        if spec.predicate.matches(subject)
        else ()
    )
    return Ok(
        TypedContractAuditReceiptV1(
            contracts_digest=package.contracts_digest,
            catalog_digest=package.catalog.catalog_digest,
            subject_id=subject.subject_id,
            spec_digest=spec.spec_digest,
            fixture_bank_id=package.fixture_bank.bank_id,
            implementation_digest=evaluation.implementation_digest,
            evaluation_receipt=evaluation,
            hits=hits,
            disposition="FINDING" if hits else "CLEAN",
        )
    )


def _fresh_audit(
    subject: AntiSkillSubjectV1,
    compile_current: Callable[[], CompiledTypedPackageV1],
    expected_contracts_digest: str | None,
    sources: ImplementationSourcePort,
) -> Result[tuple[CompiledTypedPackageV1, TypedContractAuditReceiptV1], Refusal]:
    if type(subject) is not AntiSkillSubjectV1:
        return _refused(
            "TYPED_CONTRACT_SUBJECT_REFUSED", "an exact typed anti-skill subject is required"
        )
    try:
        AntiSkillSubjectV1.from_dict(subject.to_dict())
    except (TypeError, ValueError):
        return _refused(
            "TYPED_CONTRACT_SUBJECT_REFUSED", "subject content does not bind its identifier"
        )
    package = _fresh_package(compile_current)
    if isinstance(package, Err):
        return package
    binding = anti_skill_v2_implementation_digest(sources)
    if binding.is_err:
        return _refused(binding.error.code, binding.error.message)
    audited = _audit_package(subject, package.value, expected_contracts_digest, binding.value)
    if isinstance(audited, Err):
        return audited
    return Ok((package.value, audited.value))


def audit_typed_contracts(
    subject: AntiSkillSubjectV1,
    *,
    sources: ImplementationSourcePort,
    compile_current: Callable[[], CompiledTypedPackageV1],
    expected_contracts_digest: str | None = None,
) -> Result[TypedContractAuditReceiptV1, Refusal]:
    """Compile current bytes and replay finite controls before checking a subject.

    An expected digest is supplied by the caller when replay custody matters.
    No previous audit receipt or self-declared PASS is accepted as evidence.
    """
    fresh = _fresh_audit(subject, compile_current, expected_contracts_digest, sources)
    if isinstance(fresh, Err):
        return fresh
    return Ok(fresh.value[1])


def verify_typed_contract_admission(
    subject: AntiSkillSubjectV1,
    *,
    sources: ImplementationSourcePort,
    compile_current: Callable[[], CompiledTypedPackageV1],
    task: WolandTaskShapeV01,
    manifest_bytes: bytes,
    signature_path: Path,
    allowed_signers_path: Path,
    verifier: SignatureVerifierPort,
    expected_contracts_digest: str | None = None,
) -> Result[TypedContractInstructionAdmissionV1, Refusal]:
    """Replay and select current typed instructions before verifying a signature.

    The caller supplies an operator-controlled external signer trust root.
    The signed request must be the exact audited subject identifier. This
    verifies instruction custody only: no detector registry, live admission,
    guard-trio replacement or Woland dispatch is performed.
    """
    from .typed_contract_instruction_admission_v1 import TypedContractInstructionAdmissionV1

    fresh = _fresh_audit(subject, compile_current, expected_contracts_digest, sources)
    if isinstance(fresh, Err):
        return fresh
    package, audit = fresh.value
    if audit.hits:
        return _refused(
            "TYPED_CONTRACT_SUBJECT_FALSIFIED", "actual predicate found a scope overclaim"
        )
    if type(task) is not WolandTaskShapeV01 or task.request_digest != subject.subject_id:
        return _refused(
            "TYPED_CONTRACT_TASK_BINDING_MISMATCH",
            "task request must bind the exact audited subject",
        )
    try:
        root = PlanNodeV01("woland-claim-audit", ((0, PlanNodeV01("woland-scope-falsifier")),))
        route = WolandCandidateRouteV01(
            "route.typed-contract-audit",
            task.workload_profile_id,
            task.workload_profile_digest,
            task.domain_id,
            package.documents,
            root,
        )
        selection = select_candidate_plan(task, (route,))
        if selection.is_err:
            return _refused(selection.error.code, selection.error.message)
        selected = selection.value
        instruction = verify_signed_instruction_admission(
            manifest_bytes,
            signature_path=signature_path,
            allowed_signers_path=allowed_signers_path,
            selected=selected,
            task=task,
            request_digest=subject.subject_id,
            verifier=verifier,
        )
        if instruction.is_err:
            return _refused(instruction.error.code, str(instruction.error))
        return Ok(TypedContractInstructionAdmissionV1(audit, instruction.value))
    except (InstructionAdmissionRefusal, PlanRefusal) as exc:
        return _refused(exc.code, str(exc))
    except (OSError, TypeError, ValueError, RecursionError) as exc:
        return _refused(
            "TYPED_CONTRACT_ADMISSION_REFUSED",
            f"instruction verification failed ({type(exc).__name__})",
        )


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .typed_contract_audit_receipt_v1 import TypedContractAuditReceiptV1
    from .typed_contract_instruction_admission_v1 import TypedContractInstructionAdmissionV1
