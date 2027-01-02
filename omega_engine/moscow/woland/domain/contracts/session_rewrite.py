"""Source references and bounded readback for the existing selected hint rule.

These wires retain no transcript copy and confer no authentication or authority.
The operator-selected host callback still owns the actual original-task check.
"""
from hashlib import sha256
import json
from typing import Annotated, Literal

from pydantic import BaseModel, ConfigDict, Field, StrictBool, StrictInt, StrictStr, model_validator

from ..checked_reuse import BoundReuseChecker, BoundReuseFile, BoundReuseTask, FreshReuseCheck

HINT_OPERATION_ID = "woland.session.insert-checked-hint.v1"
HINT_RULE_ID = "woland_session_hint_v1"
HINT_TEXT = "Check each protected constraint before proposing a certificate."
Digest = Annotated[StrictStr, Field(pattern=r"^[0-9a-f]{64}$")]


def _digest(value) -> str:
    """The existing sorted compact UTF-8 JSON profile, not RFC 8785."""
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":"),
        ensure_ascii=False, allow_nan=False).encode("utf-8")).hexdigest()


class _Wire(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True, strict=True, allow_inf_nan=False)
    authority_effect: Literal["None"] = "None"


class SessionHintRequest(_Wire):
    schema_version: Literal["omega.woland.session-hint-request.v1"] = "omega.woland.session-hint-request.v1"
    source: BoundReuseFile
    task: BoundReuseTask
    checker: BoundReuseChecker
    fuel: StrictInt = Field(default=1, ge=1, le=1024)

    def wire_digest(self) -> str:
        return _digest(self.model_dump(mode="json"))


class SessionHintResult(_Wire):
    schema_version: Literal["omega.woland.session-hint-result.v1"] = "omega.woland.session-hint-result.v1"
    request: SessionHintRequest
    request_sha256: Digest
    source: BoundReuseFile
    source_bytes: StrictInt = Field(ge=1, le=33554432)
    source_documents: StrictInt = Field(ge=1, le=2049)
    rule_id: Literal["woland_session_hint_v1"] = HINT_RULE_ID
    before_graph_sha256: Digest
    after_graph_sha256: Digest
    parts_before: StrictInt = Field(ge=1, le=127)
    parts_after: StrictInt = Field(ge=2, le=128)
    links_before: StrictInt = Field(ge=0, le=255)
    links_after: StrictInt = Field(ge=1, le=256)
    # Runtime DPO allocation supplies fresh occurrence names, not rule-local IDs.
    hint_part_id: StrictStr = Field(pattern=r"^[A-Za-z_][A-Za-z_0-9.-]{0,95}$")
    context_link_id: StrictStr = Field(pattern=r"^[A-Za-z_][A-Za-z_0-9.-]{0,95}$")
    guidance: tuple[StrictStr, ...] = Field(min_length=1, max_length=1)
    boundary_decision: Literal["Preserve"] = "Preserve"
    protected_source_unchanged: StrictBool
    authorized: StrictBool = False
    original_task_check: FreshReuseCheck

    @model_validator(mode="after")
    def bound_readback(self):
        request, check = self.request, self.original_task_check
        if (self.request_sha256 != request.wire_digest() or self.source != request.source
                or self.parts_after != self.parts_before + 1 or self.links_after != self.links_before + 1
                or self.guidance != (HINT_TEXT,) or not self.protected_source_unchanged or self.authorized):
            raise ValueError("SESSION_HINT_READBACK_MISMATCH")
        expected = {"checker_id": request.checker.checker_id, "candidate_sha256": request.source.sha256,
            "seed_sha256": sha256(request.task.seed.encode("utf-8")).hexdigest(),
            "premises_sha256": _digest(request.task.premises), "contract_sha256": request.task.contract.sha256,
            "checker_source_sha256": _digest(request.checker.model_dump(mode="json"))}
        if any(getattr(check, key) != value for key, value in expected.items()):
            raise ValueError("SESSION_HINT_CHECK_BINDING_MISMATCH")
        return self
