from __future__ import annotations
import hashlib
import json
import re
from dataclasses import dataclass
from pathlib import Path
from .woland_task_selection import SelectedCandidatePlanV01, WolandTaskShapeV01, task_shape_digest
from .woland_instruction_admission_support import (
    SCHEMA,
    SIGNATURE_NAMESPACE,
    _DIGEST,
    _FIELDS,
    _IDENTITY,
    _MAX_MANIFEST_BYTES,
    _MAX_SIGNATURE_BYTES,
    _canonical,
    instruction_plan_transport,
    ordered_bodies_digest,
    source_snapshot_digest,
    verify_signed_instruction_admission,
)


@dataclass(frozen=True, slots=True)
class VerifiedInstructionAdmissionV01:
    manifest_digest: str
    reviewer_identity: str
    request_digest: str
    task_shape_digest: str
    selection_digest: str
    route_id: str
    plan_digest: str
    source_snapshot_digest: str
    ordered_operand_bodies: tuple[str, ...]
    source_digests: tuple[tuple[str, str], ...]
    operation_ids: tuple[str, ...]
    instruction_bytes: int
    ordered_bodies_digest: str
    authority_effect: str = "None"
