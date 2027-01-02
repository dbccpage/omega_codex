"""Origin claim: one small workflow for IDE host steps and Python callbacks. AuthorityEffect: None.

Observations are reports from the bound executor, not checker certificates.
There is no provider discovery, tool execution, scheduler or background worker here.
"""

from __future__ import annotations

import hashlib
import json
import uuid
from collections.abc import Callable
from dataclasses import dataclass
from functools import lru_cache
from typing import Any, Literal

from pydantic import (
    BaseModel,
    ConfigDict,
    Field,
    field_validator,
    model_serializer,
    model_validator,
)

from omega_engine_woland.domain.checked_reuse import BoundReuseFile, CheckedReuseResult
from omega_engine_woland.domain.ddc_program import DdcProgramBinding
from omega_engine_woland.domain.native_gate_check import (
    NativeGateCheck,
    decode_native_json,
    native_gate_summary,
    validate_native_gate_receipt,
)
from omega_engine_woland.use_cases.teamwork_schedule import RetinueSchedule, seat_decision
from omega_engine_woland.use_cases.teamwork.finding import TeamworkFinding, lift_legacy


CURRENT_TEAMWORK_VERSIONS = ("omega.woland.teamwork.v3", "omega.woland.teamwork.v4")

RETINUE_ROLE_ORDER = (
    "hella", "azazello", "natasha", "yaroslava", "begemot", "jeremy",
    "koroviev", "annushka", "polina", "bengalsky", "stravinsky", "liudmila",
    "levy_matvei", "aphranius", "pontius_pilate", "mark_ratslayer", "yeshua",
    "margarita", "abadonna", "master", "woland", "bezdomny",
)

PRESET_CONFIGURATIONS = {
    "all-anthropic": {
        "tier_frontier": "anthropic/claude-3.7-sonnet",
        "tier_reasoning": "anthropic/claude-3.7-sonnet:thinking",
        "tier_standard": "anthropic/claude-3.5-sonnet",
        "tier_fast": "anthropic/claude-3.5-haiku",
    },
    "cross-family": {
        "tier_frontier": "anthropic/claude-3.7-sonnet",
        "tier_reasoning": "openai/o3-mini",
        "tier_standard": "openai/gpt-4o",
        "tier_fast": "google/gemini-2.5-flash",
    },
    "cheap-falsifiers": {
        "tier_frontier": "anthropic/claude-3.5-sonnet",
        "tier_reasoning": "deepseek/deepseek-r1",
        "tier_standard": "openai/gpt-4o-mini",
        "tier_fast": "google/gemini-2.5-flash-lite",
    },
}


def load_retinue_preset(name: str) -> dict[str, str]:
    """Load preset tier-to-model mapping from retinue_presets.yaml or built-in dictionary."""
    try:
        from importlib.resources import files

        import yaml
        resource = files("omega_engine_woland").joinpath("the_master_and_margarita", "retinue_presets.yaml")
        raw = resource.read_bytes()
        data = yaml.safe_load(raw)
        if isinstance(data, dict) and "presets" in data and name in data["presets"]:
            return data["presets"][name]["tiers"]
    except Exception:
        pass
    if name in PRESET_CONFIGURATIONS:
        return PRESET_CONFIGURATIONS[name]
    raise ValueError(f"PRESET_UNKNOWN: {name}; declared: {sorted(PRESET_CONFIGURATIONS)}")


@dataclass
class FalsificationTicket:
    ticket_id: str
    seat_id: str = ""
    candidate_digest: str = ""
    claim_text: str = ""
    creator_role: str = ""
    defect_description: str = ""
    timestamp: float = 0.0
    status: str = "PENDING"  # PENDING, REPRODUCED, REFUTED_AS_FALSE_ALARM, STALE_PURGED

    def __post_init__(self) -> None:
        if not self.seat_id and self.creator_role:
            self.seat_id = self.creator_role
        elif not self.creator_role and self.seat_id:
            self.creator_role = self.seat_id
        if not self.claim_text and self.defect_description:
            self.claim_text = self.defect_description
        elif not self.defect_description and self.claim_text:
            self.defect_description = self.claim_text


class FalsificationQueue:
    """Digest-pinned falsification queue in the durable run ledger.

    Invariants:
    - Tickets referencing stale candidate digests are rejected with STALE_CANDIDATE_DIGEST.
    - Claims are admitted only on the active candidate digest.
    - Execution maintains FIFO ordering for active candidate evaluations.
    """

    def __init__(self, active_candidate_digest: str) -> None:
        self.active_candidate_digest = active_candidate_digest
        self.queue: list[FalsificationTicket] = []
        self.history: list[FalsificationTicket] = []

    def enqueue(self, ticket: FalsificationTicket) -> FalsificationTicket:
        if ticket.candidate_digest != self.active_candidate_digest:
            raise ValueError(
                f"STALE_CANDIDATE_DIGEST: claim references {ticket.candidate_digest}, active is {self.active_candidate_digest}"
            )
        self.queue.append(ticket)
        return ticket

    def submit(self, seat_id: str, candidate_digest: str, claim_text: str, timestamp: float = 0.0) -> FalsificationTicket:
        if candidate_digest != self.active_candidate_digest:
            raise ValueError(f"STALE_CANDIDATE_DIGEST: claim references {candidate_digest}, active is {self.active_candidate_digest}")
        for existing in self.queue:
            if existing.seat_id == seat_id and existing.candidate_digest == candidate_digest and existing.claim_text == claim_text:
                return existing
        ticket_id = hashlib.sha256(f"{seat_id}:{candidate_digest}:{claim_text}:{len(self.queue)}".encode("utf-8")).hexdigest()[:16]
        ticket = FalsificationTicket(
            ticket_id=ticket_id,
            seat_id=seat_id,
            candidate_digest=candidate_digest,
            claim_text=claim_text,
            timestamp=timestamp,
            status="PENDING",
        )
        self.queue.append(ticket)
        return ticket

    def pop_for_falsifier(self) -> FalsificationTicket | None:
        if not self.queue:
            return None
        return self.queue.pop(0)

    def size(self) -> int:
        return len(self.queue)

    def pending_tickets(self) -> list[str]:
        return [t.ticket_id for t in self.queue]

    def advance_candidate(self, new_candidate_digest: str) -> list[FalsificationTicket]:
        """Advance the active candidate digest; purges/stales remaining un-evaluated tickets."""
        self.active_candidate_digest = new_candidate_digest
        purged = list(self.queue)
        for ticket in self.queue:
            ticket.status = "STALE_PURGED"
            self.history.append(ticket)
        self.queue.clear()
        return purged

    def process_ticket(self, verifier_oracle: Callable[[str], bool]) -> FalsificationTicket | None:
        if not self.queue:
            return None
        ticket = self.queue.pop(0)
        is_reproduced = verifier_oracle(ticket.claim_text)
        ticket.status = "REPRODUCED" if is_reproduced else "REFUTED_AS_FALSE_ALARM"
        self.history.append(ticket)
        return ticket


class RetinueStep(BaseModel):
    """One required contribution; a role name never authenticates a worker."""

    model_config = ConfigDict(extra="forbid", frozen=True)
    role_id: str = Field(min_length=1)
    name: str = Field(min_length=1)
    role: str = Field(min_length=1)
    cognitive_operator: str = Field(min_length=1)
    pipeline_acts: tuple[str, ...] = Field(min_length=1)
    model_tiers: tuple[str, ...] = Field(min_length=1)
    default_tier: str = Field(min_length=1)
    phase: Literal["intake", "build", "review", "learning"]
    kind: Literal["build", "review", "learn"]
    communication: Literal["pfp", "deterministic"] = "pfp"
    operation_binding: dict[str, Any] | None = None
    model: str | None = None

    @model_serializer(mode="wrap")
    def versioned_wire(self, handler):
        result = handler(self)
        if self.operation_binding is None:
            result.pop('operation_binding', None)
        if self.model is None:
            result.pop('model', None)
        return result


class RetinuePlan(BaseModel):
    """Frozen governed roster and order carried by every new orchestrated run."""

    model_config = ConfigDict(extra="forbid", frozen=True)
    schema_version: Literal["omega.woland.retinue-plan.v1", "omega.woland.retinue-plan.v2"] = "omega.woland.retinue-plan.v1"
    source_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    source_version: str = Field(min_length=1)
    steps: tuple[RetinueStep, ...]
    # Optional declared schedule; absent means the full scene-by-scene Retinue.
    schedule: RetinueSchedule | None = None
    preset: str | None = None

    @model_serializer(mode="wrap")
    def versioned_wire(self, handler):
        result = handler(self)
        if self.schedule is None:
            result.pop("schedule", None)  # Plans without a schedule keep their original hash.
        if self.preset is None:
            result.pop("preset", None)  # Plans without a preset keep their original hash.
        return result

    @model_validator(mode="after")
    def validate_totality(self):
        _require_retinue_order(self)
        for index, step in enumerate(self.steps):
            _validate_retinue_step(self, index, step)
        return self

    @property
    def plan_sha256(self) -> str:
        return hashlib.sha256(json.dumps(self.model_dump(mode="json"), sort_keys=True,
            separators=(",", ":"), ensure_ascii=True).encode("utf-8")).hexdigest()


def _role_ids(steps) -> tuple:
    return tuple(step.role_id for step in steps)


def _seat_ids(schedule) -> tuple:
    return tuple(seat.role_id for seat in schedule.seats)


def _require_retinue_order(plan: RetinuePlan) -> None:
    if _role_ids(plan.steps) != RETINUE_ROLE_ORDER:
        raise ValueError("RETINUE_TOTALITY_REQUIRED: retain the versioned 22-role order")
    if plan.schedule is None:
        return
    if _seat_ids(plan.schedule) != RETINUE_ROLE_ORDER:
        raise ValueError("SCHEDULE_ROSTER_MISMATCH: a schedule names every role in roster order")


def _retinue_stage(index: int) -> tuple[str, str]:
    if index < 5:
        return ("intake", "review")
    if index == 5:
        return ("build", "build")
    if index == 21:
        return ("learning", "learn")
    return ("review", "review")


def _operation_lookup(inventory):
    found = {}
    for skill in inventory.skills:
        for op in skill.ops:
            found[op.op_id] = op
    return found


def _validate_bound_operation(step: RetinueStep) -> None:
    from omega_engine.moscow.operads.skill_operad.skill_compiler.op_inventory import (
        OpInventory,
        Wire,
        wire_term,
    )
    binding = step.operation_binding
    if binding.get("role_id") != step.role_id:
        raise ValueError("OPERATION_ROLE_MISMATCH")
    inventory = OpInventory.model_validate(binding["inventory"])
    term = wire_term(Wire.model_validate(binding["op_term"]), _operation_lookup(inventory))
    if term.op.target_color != "State":
        raise ValueError("OPERATION_STAGE_OUTPUT_MISMATCH")


def _validate_operation_binding(plan: RetinuePlan, step: RetinueStep) -> None:
    bound = step.operation_binding is not None
    if plan.schema_version.endswith(".v2") != bound:
        raise ValueError("RETINUE_OPERATION_BINDING_REQUIRED")
    if step.operation_binding is None:
        return
    _validate_bound_operation(step)


def _validate_retinue_communication(step: RetinueStep) -> None:
    if step.role_id == "hella":
        if step.communication != "deterministic" or step.model_tiers != ("no_llm",):
            raise ValueError("HELLA_MUST_BE_DETERMINISTIC")
        return
    if step.communication != "pfp" or "no_llm" in step.model_tiers:
        raise ValueError("RETINUE_PFP_REQUIRED")


def _validate_retinue_step(plan: RetinuePlan, index: int, step: RetinueStep) -> None:
    _validate_operation_binding(plan, step)
    if (step.phase, step.kind) != _retinue_stage(index):
        raise ValueError("RETINUE_STAGE_MISMATCH")
    if step.default_tier not in step.model_tiers:
        raise ValueError("RETINUE_TIER_MISMATCH")
    _validate_retinue_communication(step)


def _retinue_role_id(member: dict) -> str:
    sketch = member.get("sketch", "")
    if not isinstance(sketch, str) or not sketch.startswith("wolands_retinue/") or not sketch.endswith(".md"):
        raise ValueError("RETINUE_SKETCH_INVALID")
    return sketch.removeprefix("wolands_retinue/").removesuffix(".md")


def _retinue_members(roster: list[dict]) -> dict:
    members = {}
    for member in roster:
        role_id = _retinue_role_id(member)
        if role_id in members:
            raise ValueError("RETINUE_DUPLICATE_ROLE")
        members[role_id] = member
    if set(members) != set(RETINUE_ROLE_ORDER):
        raise ValueError("RETINUE_TOTALITY_REQUIRED: governed roster must contain exactly 22 members")
    return members


def _compiled_step(index: int, role_id: str, member: dict) -> RetinueStep:
    phase, kind = _retinue_stage(index)
    communication = "pfp"
    if role_id == "hella":
        communication = "deterministic"
    return RetinueStep(role_id=role_id, name=member["name"], role=member["role"],
        cognitive_operator=member["cognitive_operator"], pipeline_acts=member["pipeline_acts"],
        model_tiers=member["model_tiers"], default_tier=member["default_tier"],
        phase=phase, kind=kind, communication=communication)


def _compiled_steps(members: dict) -> tuple:
    steps = []
    for index, role_id in enumerate(RETINUE_ROLE_ORDER):
        steps.append(_compiled_step(index, role_id, members[role_id]))
    return tuple(steps)


def build_retinue_plan(roster: list[dict], *, source_sha256: str,
                      source_version: str) -> RetinuePlan:
    """Compile supplied governed YAML data; loading bytes belongs to the host."""
    return RetinuePlan(source_sha256=source_sha256, source_version=source_version,
        steps=_compiled_steps(_retinue_members(roster)))


class TeamworkObservation(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)
    action_id: str = Field(min_length=1)
    worker: str = Field(min_length=1)
    summary: str = Field(min_length=1)
    content: str = ""
    findings: tuple[str, ...] = ()
    # Typed, scoped records of ``findings`` (review F11). Empty when every reply
    # item was a plain string, so string-only observations keep their bytes.
    # When present there is one record per finding and ``findings`` is their claims.
    finding_records: tuple[TeamworkFinding, ...] = ()
    artifacts: dict[str, str] = Field(default_factory=dict)
    blocked: bool = False
    metadata: dict[str, Any] = Field(default_factory=dict)
    intelligence: IntelligenceRead | None = None
    check: TaskCheck | None = None
    ddc_program: TeamworkDdcProgram | None = None

    @model_serializer(mode="wrap")
    def retained_wire(self, handler):
        result = handler(self)
        if self.ddc_program is None:
            result.pop("ddc_program", None)
        if not self.finding_records:
            result.pop("finding_records", None)
        return result

    @model_validator(mode="after")
    def validate_finding_records(self):
        if self.finding_records and self.findings != tuple(
                record.claim for record in self.finding_records):
            raise ValueError("FINDING_RECORDS_MISMATCH: findings must be the records' claims, in order")
        return self

    @property
    def typed_findings(self) -> tuple[TeamworkFinding, ...]:
        """Every finding as a record; plain strings read as task-scoped claims."""
        return self.finding_records or tuple(lift_legacy(text) for text in self.findings)


class TeamworkHostObservation(BaseModel):
    """Captured pre-learning facts, not provider authorization or an invoice."""

    model_config = ConfigDict(extra="forbid", frozen=True)
    schema_version: Literal["omega.woland.host-observation.v1"] = "omega.woland.host-observation.v1"
    observations_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    observation_count: int = Field(ge=0)
    executor: Literal["ide", "openrouter", "anthropic"]
    provider_attempt_count: int = Field(ge=0)
    known_cost_attempt_count: int = Field(ge=0)
    unknown_cost_attempt_count: int = Field(ge=0)
    known_cost_usd: str = Field(pattern=r"^(0|[1-9][0-9]*)(\.[0-9]+)?$")
    billing_status: Literal["UNOBSERVED", "KNOWN_COST", "UNKNOWN_COST"]
    stopped_status: Literal["", "partial", "blocked"] = ""
    stopped_reason: str = ""


class TeamworkDdcProgram(BaseModel):
    """Host readback of the existing retained procedure, never task acceptance."""

    model_config = ConfigDict(extra="forbid", frozen=True)
    binding: DdcProgramBinding
    run_path: str = Field(min_length=1)
    source_id: str = Field(min_length=1)
    steps: tuple[dict[str, Any], ...] = Field(min_length=1)
    premises: dict[str, Any]
    fresh_checker_required: Literal[True] = True
    mathematical_acceptance: Literal["UNVERIFIED"] = "UNVERIFIED"
    authority_effect: Literal["None"] = "None"
    learning_reply_binding: dict[str, str] | None = None
    host_observation: TeamworkHostObservation | None = None

    @model_serializer(mode="wrap")
    def retained_wire(self, handler):
        result = handler(self)
        if self.learning_reply_binding is None:
            result.pop("learning_reply_binding", None)
        if self.host_observation is None:
            result.pop("host_observation", None)
        return result

    @model_validator(mode="after")
    def validate_learning_reply_binding(self):
        if self.learning_reply_binding is not None and self.learning_reply_binding != {
                "consumed_ddc_root": self.binding.semantic_ddc_root,
                "consumed_procedure_sha256": self.procedure_sha256}:
            raise ValueError("DDC_CONSUMPTION_BINDING_MISMATCH: supply the host-computed program identity")
        return self

    @field_validator("binding", mode="before")
    @classmethod
    def parse_binding(cls, value):
        return DdcProgramBinding.model_validate_json(json.dumps(value)) if type(value) is dict else value

    @property
    def procedure_sha256(self) -> str:
        return hashlib.sha256(json.dumps(self.binding.model_dump(mode="json"),
            sort_keys=True, separators=(",", ":"), ensure_ascii=False,
            allow_nan=False).encode("utf-8")).hexdigest()


class IntelligenceRead(BaseModel):
    """Host readback, not admission or a lifecycle certificate."""

    model_config = ConfigDict(extra="forbid", frozen=True)
    initial_task_id: str
    source_id: str
    source_locator: str
    parent_source_id: str | None = None
    findings: tuple[str, ...] = ()
    coverage_gaps: tuple[str, ...] = ()


class TaskCheck(BaseModel):
    """Host operation observation; command names the operation, not a subprocess.

    Hella runs in process. Original-task acceptance can run the bound command.
    Editable observations authenticate neither host execution nor operator trust.
    """

    model_config = ConfigDict(extra="forbid", frozen=True)
    initial_task_id: str
    source_id: str
    checker_id: str = Field(min_length=1)
    command: tuple[str, ...] = Field(min_length=1)
    exit_status: int = Field(strict=True)
    output_sha256: str
    artifacts: dict[str, str]


class HostAcceptanceRequirement(BaseModel):
    """Operator-bound independent acceptance, separate from model role review."""

    model_config = ConfigDict(extra="forbid", frozen=True)
    source_id: str = Field(pattern=r"^[0-9a-f]{64}$")
    checker_id: str = Field(min_length=1)
    operation: tuple[str, ...] = Field(min_length=1)
    check_source_paths: dict[str, str] = Field(default_factory=dict)

    @model_serializer(mode="wrap")
    def retained_wire(self, handler):
        result = handler(self)
        if not self.check_source_paths:
            result.pop("check_source_paths", None)
        return result


class TeamworkContinuation(BaseModel):
    """Explicit operator resumption; the old observations and limits remain."""

    model_config = ConfigDict(extra="forbid", frozen=True)
    after_observations: int = Field(ge=0, strict=True)
    reason: str = Field(min_length=1)
    parent_state_path: str = Field(min_length=1)
    parent_state_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    additional_repairs: int = Field(default=0, ge=0, le=3, strict=True)
    additional_actions: int = Field(default=0, ge=0, strict=True)
    acceptance_successor: HostAcceptanceRequirement | None = None

    @model_serializer(mode="wrap")
    def retained_wire(self, handler):
        result = handler(self)
        if self.acceptance_successor is None:
            result.pop("acceptance_successor", None)
        return result


class AttachedOperad(BaseModel):
    """Reviewed self-digestion guidance for named seats; text bound to its catalogue digest."""

    model_config = ConfigDict(extra="forbid", frozen=True)
    skill_id: str = Field(pattern=r"^[a-z][a-z0-9-]{0,63}$")
    seats: tuple[str, ...] = Field(min_length=1)
    instruction_sha256: str = Field(pattern=r"^[0-9a-f]{64}$")
    guidance: str = Field(min_length=1, max_length=4096)

    @model_validator(mode="after")
    def guidance_matches_digest(self):
        if hashlib.sha256(self.guidance.encode("utf-8")).hexdigest() != self.instruction_sha256:
            raise ValueError("ATTACHED_OPERAD_DIGEST_MISMATCH")
        return self


class TeamworkBrief(BaseModel):
    """Task guidance and preferred workers, never a substitute for required roles."""

    model_config = ConfigDict(extra="forbid", frozen=True)
    deliverable: str = ""
    constraints: tuple[str, ...] = ()
    acceptance: tuple[str, ...] = ()
    builder: str = "Azazello"
    reviewer: str = "Koroviev"
    repairer: str = "Margarita"
    scene: str = ""
    skills: tuple[str, ...] = ()
    anti_skills: tuple[str, ...] = ()
    response_profile: Literal["legacy-v1", "compact-v1", "compact-v2"] = "legacy-v1"
    context_profile: Literal["legacy-v1", "bounded-v1"] = "legacy-v1"
    clarification_policy: Literal["strict-query-v1"] | None = None
    artifact_schema: dict[str, Any] | None = None
    checked_reuse_registry: BoundReuseFile | None = None
    checked_reuse_result: CheckedReuseResult | None = None
    checked_reuse_candidate: str | None = None
    task_premises: dict[str, Any] | None = None
    density_dimension: int | None = Field(default=None, ge=28, le=1024, strict=True)
    forge_organization: bool | None = Field(default=None, strict=True)
    forge_preparation: dict[str, Any] | None = None
    operads: tuple[AttachedOperad, ...] = ()

    @model_serializer(mode="wrap")
    def retain_optional_profile(self, handler):
        result = handler(self)
        # Old prompts/action digests keep their original wire representation.
        if self.response_profile == "legacy-v1":
            result.pop("response_profile", None)
        if self.context_profile == "legacy-v1":
            result.pop("context_profile", None)
        if self.artifact_schema is None:
            result.pop("artifact_schema", None)
        for key in ("checked_reuse_registry", "checked_reuse_result", "checked_reuse_candidate", "task_premises", "clarification_policy", "density_dimension", "forge_organization", "forge_preparation"):
            if result.get(key) is None:
                result.pop(key, None)
        if not self.operads:
            result.pop("operads", None)
        return result

    @model_validator(mode="after")
    def validate_artifact_schema(self):
        _validate_checked_reuse(self)
        _validate_closed_schema(self)
        _validate_clarification_policy(self)
        return self


class OptionalToolRoute(BaseModel):
    """An optional host tool alternative for the same required contribution."""

    model_config = ConfigDict(extra="forbid", frozen=True)
    tool: str = Field(min_length=1)
    alternative: str = Field(min_length=1)
    operator: str = ""
    scene: str = ""
    skills: tuple[str, ...] = ()


class TeamworkAction(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)
    action_id: str
    run_id: str = ""
    kind: Literal["build", "review", "repair", "recheck", "digest", "learn", "ddc_store", "ddc_complete", "native_gates"]
    objective: str
    instructions: str
    candidate: str = ""
    findings: tuple[str, ...] = ()
    artifacts: dict[str, str] = Field(default_factory=dict)
    intelligence: IntelligenceRead | None = None
    initial_task_id: str = ""
    checker_id: str = ""
    check_command: tuple[str, ...] = ()
    source_reads: tuple[IntelligenceRead, ...] = ()
    role_id: str = ""
    phase: str = ""
    communication: Literal["pfp", "deterministic", "host"] = "pfp"
    workflow_version: str = "omega.woland.teamwork.v1"
    plan_sha256: str = ""
    role_contributions: tuple[dict[str, Any], ...] = ()
    check_source_id: str = ""
    check_source_paths: dict[str, str] = Field(default_factory=dict)
    ddc_program: TeamworkDdcProgram | None = None
    acceptance_predecessors: tuple[HostAcceptanceRequirement, ...] = ()
    stopped_reason: str = ""
    stopped_status: Literal["", "partial", "blocked"] = ""
    evaluations_used: int = Field(default=0, ge=0, strict=True)
    evaluation_limit: int = Field(default=10, ge=1, le=10, strict=True)
    brief: TeamworkBrief | None = None
    operator: str = ""
    route: OptionalToolRoute | None = None
    feedback_policy: Literal["semantic_digestion_v1", "semantic_digestion_v2"] | None = None
    # W-01: the run's reply rule; it also puts the path rule into the reply schema.
    reply_retry_policy: Literal["retry_invalid_reply_v1"] | None = None
    learning_context: dict[str, Any] | None = None
    clarification_context: dict[str, Any] | None = None
    native_gate_check: NativeGateCheck | None = None
    native_gate_batches: tuple[dict[str, Any], ...] = ()
    native_host_observations: tuple[dict[str, Any], ...] = ()
    operation_binding: dict[str, Any] | None = None
    operation_required: bool = False
    model_tier: str = ""
    assigned_model: str = ""
    assigned_family: str = ""

    @model_serializer(mode="wrap")
    def versioned_wire(self, handler):
        result = handler(self)
        _pop_absent_binding(self, result)
        _pop_blank_fields(result, ("model_tier", "assigned_model", "assigned_family"))
        _pop_blank_fields(result, ("brief", "operator", "route", "feedback_policy", "learning_context", "clarification_context"))
        _pop_blank_fields(result, ("reply_retry_policy",))
        _pop_historical_action_fields(self, result)
        return result



POST_RUN_LEARNING_INSTRUCTIONS = (
    "Use /auto-oe-autop once in its scoped post-run mode in the current IDE session; "
    "its finish invokes /auto-learn once. Read relevant existing skills, rules and "
    "source-bound lessons first. Inspect "
    "this run's actual work and failures, choose a supported useful correction, and apply it "
    "to the existing owning skill, rule, prompt or code file. Reuse the current catalog; "
    "do not create another framework or a report-only substitute. Inspect the changed bytes "
    "and recheck the original task with the relevant focused check. Return actual changed "
    "paths in metadata.changed_paths and observed checks in metadata.verification, or a "
    "justified metadata.no_change_reason when existing guidance already covers the lesson "
    "or evidence does not support a repair. Put unresolved defects of the original work in "
    "findings so the existing repair path handles them. Keep the original deliverable; "
    "do not replace it with the learning summary. No recursive Woland run, concurrency, "
    "broad repository sweep or new receipt is required. A text-only provider can propose "
    "lessons, but must mark metadata.proposed_only true and cannot claim installed changes "
    "or executed IDE skills."
)


_INSTRUCTIONS = {
    "native_gates": "Execute the bound native primary, intergate and empirical predicates at this workflow checkpoint. Retain actual witness/source/binary/spec/candidate bindings and residuals. Native diagnostics never replace independent original-task acceptance.",
    "build": (
        "Azazello/build: recall task-relevant existing rules, skills and source-bound learned "
        "guidance before planning; read the useful existing owners rather than the whole "
        "catalog. Inspect the task, make a short practical plan and produce the requested "
        "artifact with your actual tools. For edits, carry a short checklist of the original "
        "public API and invariants that must survive into each worker brief. Attach useful "
        "existing skills when needed. Return "
        "what you did, candidate content, actual artifact hashes and checks. Identify the real "
        "worker; role names alone do not mean independent agents ran."
    ),
    "review": (
        "Koroviev/review: inspect the actual artifact and acceptance requirements. For edits, "
        "review the complete diff against the original baseline and retained APIs/invariants "
        "as well as the repaired failure; narrow green checks do not cover omitted behavior. Report only "
        "actionable findings with evidence; an empty findings list means this focused review "
        "found none. Do not invent test execution or checker acceptance."
    ),
    "repair": (
        "Margarita/repair: recover the original requirements and, for edits, reread the "
        "relevant original source and invariant checklist alongside the latest failure. "
        "Repair the recorded findings with the "
        "smallest useful change, preserve unaffected behavior, then run the "
        "focused check that decides them. Keep the same objective, permissions and executor. "
        "Return changed content, actual artifact hashes and observed checks."
    ),
    "recheck": (
        "Recheck the original task and every affected descendant against current artifact "
        "bytes using the actual host checker. Retain command, output and checker identity. "
        "A proposed repair or an admitted candidate alone does not close work."
    ),
    "digest": (
        "Digest the intelligence of this work, including the digester's own findings and "
        "wrong lessons. Read the actual resulting report through the existing extractor. "
        "New obstruction returns to repair under the same initial task. An administrative "
        "receipt alone is not new semantic work. Record complete coverage and actual bytes."
    ),
    "learn": POST_RUN_LEARNING_INSTRUCTIONS,
    "ddc_store": "Store the actual observed DDC procedure and read back its sealed native bundle before Bezdomny. No retained verdict accepts the original task.",
    "ddc_complete": "Verify Bezdomny's actual checked procedure consumption; store and read back final work and learning, retaining every stopped reason and open finding. Original-task acceptance remains independent.",
}


def _pop_blank_fields(result: dict, names: tuple[str, ...]) -> None:
    for name in names:
        if not result.get(name):
            result.pop(name, None)


def _pop_named(result: dict, names: tuple[str, ...]) -> None:
    for name in names:
        result.pop(name, None)


def _pop_absent_binding(action: TeamworkAction, result: dict) -> None:
    if action.operation_binding is None:
        result.pop("operation_binding", None)
    if not action.operation_required:
        result.pop("operation_required", None)
    if not action.acceptance_predecessors:
        result.pop("acceptance_predecessors", None)


def _pop_historical_action_fields(action: TeamworkAction, result: dict) -> None:
    if action.workflow_version != "omega.woland.teamwork.v4":
        _pop_named(result, ("native_gate_check", "native_gate_batches", "native_host_observations"))
    if action.workflow_version not in CURRENT_TEAMWORK_VERSIONS:
        _pop_named(result, ("run_id", "check_source_paths", "ddc_program", "stopped_reason",
                            "stopped_status", "evaluations_used", "evaluation_limit"))


def _reuse_selected(brief: TeamworkBrief):
    return (brief.checked_reuse_registry, brief.checked_reuse_result, brief.checked_reuse_candidate)


def _any_present(items) -> bool:
    for item in items:
        if item is not None:
            return True
    return False


def _any_missing(items) -> bool:
    for item in items:
        if item is None:
            return True
    return False


def _reuse_binding_broken(brief: TeamworkBrief, selected) -> bool:
    if _any_missing(selected):
        return True
    if brief.response_profile not in ("compact-v1", "compact-v2"):
        return True
    if brief.artifact_schema is not None:
        return True
    digest = hashlib.sha256(brief.checked_reuse_candidate.encode("utf-8")).hexdigest()
    if digest != brief.checked_reuse_result.target_candidate_sha256:
        return True
    return brief.checked_reuse_registry.sha256 != brief.checked_reuse_result.registry_sha256


def _validate_checked_reuse(brief: TeamworkBrief) -> None:
    selected = _reuse_selected(brief)
    if not _any_present(selected):
        return
    if _reuse_binding_broken(brief, selected):
        raise ValueError("CHECKED_REUSE_BRIEF_BINDING_MISMATCH")


def _non_string_key(required) -> bool:
    for key in required:
        if type(key) is not str:
            return True
    return False


def _closed_artifact_schema(schema: dict) -> bool:
    required = schema.get("required")
    properties = schema.get("properties")
    if schema.get("type") != "object":
        return False
    if schema.get("additionalProperties") is not False:
        return False
    if not isinstance(properties, dict) or not properties:
        return False
    if type(required) is not list or _non_string_key(required):
        return False
    if len(set(required)) != len(required):
        return False
    return set(required) == set(properties)


def _validate_closed_schema(brief: TeamworkBrief) -> None:
    if brief.artifact_schema is None:
        return
    if brief.response_profile not in ("compact-v1", "compact-v2"):
        raise ValueError("ARTIFACT_SCHEMA_PROFILE_REQUIRED")
    if not _closed_artifact_schema(brief.artifact_schema):
        raise ValueError("CLOSED_ARTIFACT_SCHEMA_REQUIRED")


def _clarification_unbound(brief: TeamworkBrief) -> bool:
    return brief.artifact_schema is None and brief.checked_reuse_result is None


def _validate_clarification_policy(brief: TeamworkBrief) -> None:
    if not brief.clarification_policy:
        return
    if brief.response_profile != "compact-v2" or brief.task_premises is None or _clarification_unbound(brief):
        raise ValueError("CLARIFICATION_POLICY_BINDING_REQUIRED")


def _validate_clarification_acceptance(run: TeamworkRun) -> None:
    if not run.brief or not run.brief.clarification_policy:
        return
    if (run.schema_version not in CURRENT_TEAMWORK_VERSIONS or run.acceptance_check is None
            or not run.acceptance_check.check_source_paths):
        raise ValueError("CLARIFICATION_ACCEPTANCE_BINDING_REQUIRED")


def _validate_feedback_policy_version(run: TeamworkRun) -> None:
    if run.feedback_policy and run.schema_version not in CURRENT_TEAMWORK_VERSIONS:
        raise ValueError("FEEDBACK_POLICY_WORKFLOW_MISMATCH: historical workflows cannot gain current obligations")


def _validate_v2_acceptance(run: TeamworkRun) -> None:
    if run.schema_version == "omega.woland.teamwork.v2" and run.intelligence and run.acceptance_check:
        raise ValueError("ACCEPTANCE_BINDING_CONFLICT: intelligence already binds original acceptance")


def _validate_current_allowance(run: TeamworkRun) -> None:
    if run.acceptance_check is None and not (run.intelligence and run.checker_id.strip() and run.check_command):
        raise ValueError("ACCEPTANCE_BINDING_REQUIRED: select the original independent host check")
    if run.max_actions < 3:
        raise ValueError("FINISH_ALLOWANCE_REQUIRED: reserve DDC storage, Bezdomny and final readback")
    if not run.feedback_policy:
        return
    floor = 4
    if run.schema_version == "omega.woland.teamwork.v4":
        floor = 5
    if run.max_actions < floor:
        raise ValueError("FINISH_ALLOWANCE_REQUIRED: reserve native intake, learning, digestion and final readback")


def _validate_v4_workflow(run: TeamworkRun) -> None:
    if run.schema_version != "omega.woland.teamwork.v4":
        return
    if run.native_gate_check is None:
        raise ValueError("NATIVE_GATE_CHECK_REQUIRED")
    if run.max_actions < 4:
        raise ValueError("FINISH_ALLOWANCE_REQUIRED: reserve DDC storage,Bezdomny,native final diagnostics and final readback")


def _validate_retinue_workflow(run: TeamworkRun) -> None:
    if run.retinue_plan is None:
        raise ValueError("RETINUE_PLAN_REQUIRED")
    if not run.learn_after_run:
        raise ValueError("RETINUE_LEARNING_REQUIRED")
    _validate_v2_acceptance(run)
    if run.schema_version in CURRENT_TEAMWORK_VERSIONS:
        _validate_current_allowance(run)
    _validate_v4_workflow(run)


def _reject_legacy_native_gate(run: TeamworkRun) -> None:
    if run.schema_version != "omega.woland.teamwork.v4" and run.native_gate_check is not None:
        raise ValueError("LEGACY_NATIVE_GATE_BACKDATE_FORBIDDEN")


def _required_role_ids(run: TeamworkRun) -> list[str]:
    return [step.role_id for step in run.retinue_plan.steps]


def _observed_role_ids(run: TeamworkRun) -> set:
    found = set()
    for item in run.observations:
        if not item.blocked:
            found.add(item.metadata.get("role_id"))
    return found


def _schedule_skips(run: TeamworkRun, trace: tuple) -> list:
    if run.retinue_plan.schedule is None or len(trace) <= 8:
        return []
    return trace[8].get("schedule_skips", [])


def _skipped_role_ids(skips: list, observed: set) -> set:
    return {item["role_id"] for item in skips} - observed


def _missing_role_ids(required: list[str], observed: set, skipped: set) -> list[str]:
    missing = []
    for role in required:
        if role not in observed and role not in skipped:
            missing.append(role)
    return missing


def _roles_in(required: list[str], chosen: set) -> list[str]:
    return [role for role in required if role in chosen]


_APPROVAL_WORDS = ("none", "no failure found", "clean", "ok", "lgtm")


def _reviewer_finding_set(run: TeamworkRun, required: list[str]) -> set:
    reviewer_ids = set(required[6:20])
    found = set()
    for obs in run.observations:
        if obs.metadata.get("role_id") not in reviewer_ids or obs.blocked or obs.metadata.get("approval"):
            continue
        for finding in obs.findings:
            if finding and str(finding).strip().lower() not in _APPROVAL_WORDS:
                found.add(finding.strip())
    return found


def _host_observations(run: TeamworkRun) -> list:
    rows = []
    for obs in run.observations:
        kind = obs.metadata.get("execution_kind")
        if kind == "host" or obs.metadata.get("role_id") == "host_acceptance":
            rows.append(obs)
    return rows


def _host_finding_set(host_obs: list) -> set:
    found = set()
    for obs in host_obs:
        for finding in obs.findings:
            if finding:
                found.add(finding.strip())
    return found


def _host_check_failed(host_obs: list) -> bool:
    for obs in host_obs:
        if obs.check and obs.check.exit_status != 0:
            return True
    return False


def _observation_faults(rev_findings: set, host_obs: list, host_findings: set) -> tuple[int, int]:
    if not host_obs:
        return 0, 0
    if _host_check_failed(host_obs) or host_findings:
        if host_findings:
            return len(rev_findings & host_findings), len(rev_findings - host_findings)
        return len(rev_findings), 0
    return 0, len(rev_findings)


def _trace_fault_pair(trace: tuple) -> tuple[int, int]:
    if len(trace) <= 8:
        return 0, 0
    return int(trace[8].get("failures_reproduced", 0)), int(trace[8].get("false_alarms", 0))


def _model_seat_counts(run: TeamworkRun, prefixes: list) -> tuple[int, int, int, int]:
    """Distinct workers and models behind unblocked pfp observations.

    Communication is the replayed trace descriptor, never reply metadata.
    """
    if prefixes:
        communications = [prefixes[index][7][2] for index in range(len(run.observations))]
    else:
        from .actions import replayed_actions

        communications = [action.communication if action is not None else ""
                          for action in replayed_actions(run)]
    workers: set[str] = set()
    models: set[str] = set()
    contributions = 0
    undeclared = 0
    for observation, communication in zip(run.observations, communications):
        if observation.blocked or communication != "pfp":
            continue
        contributions += 1
        workers.add(observation.worker)
        model = observation.metadata.get("model")
        if isinstance(model, str) and model:
            models.add(model)
        else:
            undeclared += 1
    return contributions, len(workers), len(models), undeclared


def _coverage_base(run: TeamworkRun, required, observed, missing, failures, alarms, skipped) -> dict:
    return {"status": "OBSERVED" if not missing else "INCOMPLETE",
            "required": required, "observed": _roles_in(required, observed),
            "missing": missing, "complete": not missing,
            "plan_sha256": run.retinue_plan.plan_sha256,
            "declared": len(required), "scheduled": len(required) - len(skipped),
            "contributed": len(_roles_in(required, observed)),
            "failures_reproduced": failures, "false_alarms": alarms}


def _attach_schedule_coverage(coverage: dict, run: TeamworkRun, required, skipped, skips) -> None:
    schedule = run.retinue_plan.schedule
    if schedule is None:
        return
    coverage.update(schedule=schedule.name,
        skipped_by_schedule=_roles_in(required, skipped),
        schedule_skips=[dict(item) for item in skips])


def _measured_retinue_coverage(run: TeamworkRun) -> dict[str, Any]:
    prefixes: list = []
    if run.schema_version in CURRENT_TEAMWORK_VERSIONS:
        # Saved observations must pass the same action/PFP replay as live intake.
        trace = _trace_v3(run, prefixes)
    else:
        trace = _trace(run)  # Saved observations must pass the same action/PFP replay as live intake.
    required = _required_role_ids(run)
    observed = _observed_role_ids(run)
    skips = _schedule_skips(run, trace)
    skipped = _skipped_role_ids(skips, observed)
    missing = _missing_role_ids(required, observed, skipped)
    trace_failures, trace_alarms = _trace_fault_pair(trace)
    host_obs = _host_observations(run)
    host_findings = _host_finding_set(host_obs)
    obs_failures, obs_alarms = _observation_faults(
        _reviewer_finding_set(run, required), host_obs, host_findings)
    coverage = _coverage_base(run, required, observed, missing,
        max(trace_failures, obs_failures), max(trace_alarms, obs_alarms), skipped)
    contributions, workers, models, undeclared = _model_seat_counts(run, prefixes)
    coverage["model_contributions"] = contributions
    coverage["distinct_workers"] = workers
    coverage["distinct_models"] = models
    coverage["undeclared_model_contributions"] = undeclared
    _attach_schedule_coverage(coverage, run, required, skipped, skips)
    if run.retinue_plan.preset:
        coverage["preset"] = run.retinue_plan.preset
    return coverage


def _task_identity(run: TeamworkRun) -> str:
    if run.intelligence:
        return run.intelligence.initial_task_id
    return run.run_id


def _open_findings(stage: str, findings, clarification) -> list:
    if stage != "completed" or clarification is not None:
        return list(findings)
    return []


def _gap_sources(run: TeamworkRun) -> list:
    sources = []
    if run.intelligence:
        sources.append(run.intelligence)
    for item in run.observations:
        if item.intelligence:
            sources.append(item.intelligence)
    return sources


def _coverage_gap_names(run: TeamworkRun) -> list:
    gaps = set()
    for source in _gap_sources(run):
        for gap in source.coverage_gaps:
            gaps.add(gap)
    return sorted(gaps)


def _finish_pending(trace: tuple, stage: str) -> bool:
    if stage in ("ddc_store", "learn", "ddc_complete"):
        return True
    return stage in ("digest", "native_gates") and bool(trace[8]["stopped_status"])


def _attach_current_continuation(record: dict, run: TeamworkRun, trace: tuple, stage: str) -> None:
    if run.schema_version in CURRENT_TEAMWORK_VERSIONS:
        record["evaluations_used"] = trace[8]["evaluations_used"]
        record["evaluation_limit"] = run.max_evaluations
        record["finish_pending"] = _finish_pending(trace, stage)
    if run.schema_version == "omega.woland.teamwork.v4":
        record["native_gates"] = run.native_gate_coverage
    if run.feedback_policy == "semantic_digestion_v2":
        record["semantic_review_pending"] = trace[8]["semantic_review_pending"]


def _continuation_record(run, trace, stage, spent, limits, reason, pending, findings) -> dict:
    clarification = None
    if run.schema_version in CURRENT_TEAMWORK_VERSIONS:
        clarification = trace[8].get("clarification_context")
    record = {
        "reason": reason,
        "pending_stage": pending if run.work_status in ("blocked", "partial") else None,
        "initial_task_id": _task_identity(run),
        "executor": run.executor,
        "actions_used": len(run.observations),
        "action_allowance": limits[1],
        "remaining_actions": max(0, limits[1] - len(run.observations)),
        "repairs_used": spent,
        "repair_allowance": limits[0],
        "remaining_repairs": max(0, limits[0] - spent),
        "open_findings": _open_findings(stage, findings, clarification),
        "coverage_gaps": _coverage_gap_names(run),
        "retinue": run.retinue_coverage,
    }
    if clarification is not None:
        record["clarification_context"] = clarification
    _attach_current_continuation(record, run, trace, stage)
    return record


def _course(run: TeamworkRun) -> tuple[str, TeamworkObservation | None]:
    stage, producer, *_rest = _trace(run)
    return stage, producer


def intelligence_sources(run: TeamworkRun) -> tuple[IntelligenceRead, ...]:
    """Original source followed by actual observed intake/digestion descendants."""
    return tuple(source for source in (
        run.intelligence, *(item.intelligence for item in run.observations)
    ) if source is not None)


def _optional_route(result: TeamworkObservation) -> OptionalToolRoute | None:
    if not result.blocked or result.metadata.get("failure_code") != "OPTIONAL_TOOL_UNAVAILABLE":
        return None
    checked = result.metadata.get("pfp")
    if checked and (not checked.get("schema_valid") or checked.get("failure_class") != "NONE"):
        return None
    route = result.metadata.get("optional_route")
    return OptionalToolRoute.model_validate(route) if route else None


def _f0_list(value) -> list:
    return list(value or ())


def _f0_two_args(args):
    if isinstance(args[0], (list, tuple)):
        findings_raw, host_verdict = args
        return "", "", _f0_list(findings_raw), host_verdict
    candidate_id, host_verdict = args
    return candidate_id, "", [], host_verdict


def _f0_from_args(args):
    candidate_id, candidate_digest, findings, host_verdict = "", "", [], set()
    if len(args) == 4:
        candidate_id, candidate_digest, findings_raw, host_verdict = args
        findings = _f0_list(findings_raw)
    elif len(args) == 2:
        candidate_id, candidate_digest, findings, host_verdict = _f0_two_args(args)
    elif len(args) == 3:
        candidate_id, candidate_digest, findings_raw = args
        findings = _f0_list(findings_raw)
    return candidate_id, candidate_digest, findings, host_verdict


def _f0_kwargs_findings(kwargs, findings):
    if "findings" in kwargs:
        return _f0_list(kwargs["findings"])
    if "reviewer_findings" in kwargs:
        return _f0_list(kwargs["reviewer_findings"])
    return findings


def _f0_kwargs_verdict(kwargs, host_verdict):
    if "host_verdict" in kwargs:
        return kwargs["host_verdict"]
    if "host_planted_faults" in kwargs:
        return kwargs["host_planted_faults"]
    return host_verdict


def _f0_from_kwargs(kwargs, candidate_id, candidate_digest, findings, host_verdict):
    if "candidate_id" in kwargs:
        candidate_id = kwargs["candidate_id"]
    if "candidate_digest" in kwargs:
        candidate_digest = kwargs["candidate_digest"]
    return (candidate_id, candidate_digest, _f0_kwargs_findings(kwargs, findings),
            _f0_kwargs_verdict(kwargs, host_verdict))


def _f0_require_active(kwargs, candidate_digest) -> None:
    active = kwargs.get("active_candidate_digest") or kwargs.get("active_digest")
    if active and candidate_digest and candidate_digest != active:
        raise ValueError(f"STALE_CANDIDATE_DIGEST: claim references {candidate_digest}, active is {active}")


def _f0_dict_faults(host_verdict) -> set:
    planted = host_verdict.get("planted_faults")
    if planted:
        return set(planted)
    faults = host_verdict.get("faults")
    if faults:
        return set(faults)
    return set(host_verdict.get("planted") or ())


def _f0_host_faults(host_verdict) -> set:
    if isinstance(host_verdict, (set, frozenset)):
        return set(host_verdict)
    if isinstance(host_verdict, (list, tuple)):
        return set(host_verdict)
    if isinstance(host_verdict, dict):
        return _f0_dict_faults(host_verdict)
    if host_verdict is None:
        return set()
    return {str(host_verdict)}


def _f0_text(item, key: str) -> str:
    return str(item.get(key) or "")


def _f0_approval(item) -> bool:
    if item.get("approval") is True:
        return True
    return _f0_text(item, "text").strip().lower() in _APPROVAL_WORDS


def _f0_reproduced(item, host_planted_faults) -> bool:
    claim_id = _f0_text(item, "claim_id")
    finding_text = _f0_text(item, "text")
    if claim_id and claim_id in host_planted_faults:
        return True
    return bool(finding_text and finding_text in host_planted_faults)


def _f0_row(item, status: str) -> dict[str, Any]:
    return {"seat_id": _f0_text(item, "seat_id"), "claim_id": _f0_text(item, "claim_id"),
            "text": _f0_text(item, "text"), "status": status}


def _f0_split_findings(findings, host_planted_faults):
    reproduced, alarms = [], []
    for item in findings:
        if _f0_approval(item):
            continue
        if _f0_reproduced(item, host_planted_faults):
            reproduced.append(_f0_row(item, "REPRODUCED_BY_HOST"))
        else:
            alarms.append(_f0_row(item, "FALSE_ALARM"))
    return reproduced, alarms


def _f0_flagged(reproduced) -> set:
    flagged = set()
    for item in reproduced:
        if item["claim_id"]:
            flagged.add(item["claim_id"])
        if item["text"]:
            flagged.add(item["text"])
    return flagged


def _f0_result(candidate_id, candidate_digest, reproduced, alarms, host_planted_faults) -> dict[str, Any]:
    caught = host_planted_faults.issubset(_f0_flagged(reproduced))
    if not host_planted_faults:
        caught = True
    return {
        "candidate_id": candidate_id,
        "candidate_digest": candidate_digest,
        "failures_reproduced": len(reproduced),
        "false_alarms": len(alarms),
        "reproduced_details": reproduced,
        "false_alarm_details": alarms,
        "host_clearance": caught and len(reproduced) >= len(host_planted_faults),
        "approval_weight": 0,
    }


def evaluate_f0_submission(*args: Any, **kwargs: Any) -> dict[str, Any]:
    """Authoritative F0 Failure-First Currency evaluator.

    Invariants:
    1. Approvals ("no failure found", "clean", or empty findings) carry exactly 0 acceptance weight.
    2. A claimed failure counts as a reproduced failure IF AND ONLY IF confirmed by the host checker.
    3. Unreproduced claims are retained with false-alarm credit.
    4. Clearance is granted ONLY if all planted/host defects were reproduced and no unresolved defects remain.
    """
    candidate_id, candidate_digest, findings, host_verdict = _f0_from_kwargs(
        kwargs, *_f0_from_args(args))
    _f0_require_active(kwargs, candidate_digest)
    host_planted_faults = _f0_host_faults(host_verdict)
    reproduced, alarms = _f0_split_findings(findings, host_planted_faults)
    return _f0_result(candidate_id, candidate_digest, reproduced, alarms, host_planted_faults)



def effective_acceptance(run: TeamworkRun) -> HostAcceptanceRequirement | None:
    """Select an explicit wrapper successor without replacing original obligations.

    The host still validates source bytes and exact immutable parent history.
    Prefix replay sees only the continuation markers effective at that prefix.
    """
    selected = run.acceptance_check
    for point in run.continuations:
        successor = point.acceptance_successor
        if successor is None or point.after_observations > len(run.observations):
            continue
        if (selected is None or successor.checker_id != selected.checker_id
                or successor.source_id == selected.source_id
                or any(successor.check_source_paths.get(path) != digest
                       for path, digest in selected.check_source_paths.items())
                or successor.check_source_paths.get(point.parent_state_path) != point.parent_state_sha256):
            raise ValueError("CONTINUATION_ACCEPTANCE_MISMATCH: retain checker, sources and parent")
        selected = successor
    return selected


def ddc_task_premises(action: TeamworkAction) -> dict:
    """Exact task, checker and candidate scope of the existing DDC program."""
    premises = {"initial_task_id": action.initial_task_id,
        "workflow_version": action.workflow_version, "plan_sha256": action.plan_sha256,
        "checker_id": action.checker_id, "check_command": list(action.check_command),
        "check_source_id": action.check_source_id, "check_source_paths": action.check_source_paths,
        "artifacts": dict(action.artifacts),
        "source_reads": [source.model_dump(mode="json") for source in action.source_reads],
        **({"native_gate_check": action.native_gate_check.model_dump(mode="json"),
            "native_gate_receipts": [{key: receipt[key] for key in ("path", "sha256", "receipt_sha256")}
                                     for receipt in action.native_gate_batches]}
           if action.workflow_version == "omega.woland.teamwork.v4" else {})}
    if action.feedback_policy:
        premises["feedback_policy"] = action.feedback_policy
    if action.brief and action.brief.task_premises is not None:
        premises["task_premises"] = action.brief.task_premises
    return premises



from .legacy import (_indexed_points, _continuation_past_end, _require_continuation_positions, _intake_frontier, _Legacy, _legacy_cap, _legacy_resume, _legacy_block, _legacy_findings, _legacy_review_stage, _legacy_digest_stage, _legacy_learn_changed, _legacy_clear_stage, _legacy_checked, _legacy_apply, _legacy_step, _legacy_intake_block, _trace_legacy, _observation_prefix, _Retinue, _retinue_cap, _retinue_resume_reason, _retinue_resume, _retinue_bind, _retinue_block, _retinue_produced, _retinue_reviewed, _retinue_clear_recheck, _retinue_clear_learn, _retinue_clear_checked, _retinue_checked, _retinue_progress, _retinue_same_repair, _retinue_frontier_gate, _retinue_apply, _retinue_step, _retinue_result, _retinue_intake_block, _trace_retinue)
from .trace_v3 import (_trace, _trace_v3, _query_shape, _artifact_digest_matches, _decode_query_candidate, _query_candidate, _CAPTURE_KEYS, _query_host_check, _query_check_binding, _query_capture_meta, _query_capture_shape, _capture_byte, _capture_bytes, _capture_streams_match, _query_output_head, _query_output_binding, _query_output_matches, _query_disposition_record, _checked_query_body, _checked_query_disposition, _v3_final_diagnostics, _v3_semantic_finish, _pending_plan, _pending_repair, _pending_recheck, _pending_digest, _pending_learning_review, _pending_store, _pending_learn, _pending_complete, _V3_PENDING, _v3_pending, _v3_after_learning, _v3_stopped_mode, _V3, _V3_EVAL_MODES, _V3_LEARN_MODES, _v3_eval_finish_actions, _v3_allow_eval, _v3_learn_finish_actions, _v3_learn_action_stop, _v3_learn_eval_stop, _v3_allow_learn, _v3_allowance, _v3_resume_learning, _v3_resume_point, _v3_context, _v3_bind, _v3_spend, _v3_route, _v3_take_route, _v3_blocked_destination, _v3_on_blocked, _v3_produced, _v3_after_build, _v3_corrected_mode, _v3_learning_review, _v3_check_claim_digest, _cohort_clean_findings, _v3_note_clean, _v3_same_repair, _v3_cohort_done, _v3_after_cohort_review, _v3_after_review, _claim_overlaps, _matching_claims, _v3_account_host_failed, _v3_host_failed, _v3_account_recheck, _handoff_entry, _other_residual, _collect_handoff, _v3_finish_digest, _v3_merge_advisory, _v3_keep_digest_query, _v3_apply_checked, _v3_reject_unchecked_query, _v3_apply_query, _v3_store_or_review, _v3_enter_repair, _v3_native_recheck_mode, _v3_source_recheck_mode, _v3_after_recheck_mode, _v3_after_query, _v3_after_recheck_or_digest, _v3_store_mode, _v3_after_store, _v3_clear_handoff, _v3_learn_query, _v3_learn_follow, _v3_learn_next, _v3_after_learn, _v3_native_post, _v3_native_learn_post, _v3_native_plan, _v3_native_recheck, _v3_native_learn_recheck, _v3_native_finish, _V3_NATIVE, _v3_after_native, _v3_after_complete, _V3_STAGE, _v3_apply_stage, _v3_observe, _v3_step, _v3_result, _trace_v3)
from .actions import (_validate_retinue_observation, _validate_retained_role_bytes, next_action, _schedule_of, _seat_id_set, _blind_review, _strip_action_state, _producer_index, _intake_build_ids, _keep_intake_build, _trim_blind_observations, _action_wire, _read_sources, _merged_artifacts, _collect_materials, _role_step, _assigned_model, _assigned_family, _role_assignment, _INTAKE_TEXT, _ROLE_TAIL, _BLIND_REVIEW_TEXT, _OPEN_REVIEW_TEXT, _HELLA_TEXT, _ABADONNA_TEXT, _MASTER_TEXT, _role_preamble, _review_suffix, _named_role_text, _role_text, _with_role, _LEARN_CONSUME, _LEARN_BINDING, _LEARN_HOST, _context_program, _learn_instructions, _latest_match, _is_bezdomny_learn, _is_host_digestion, _model_dump_or_none, _host_observation_dump, _semantic_learning_context, _LEARNING_REVIEW_TEXT, _LEARNING_CORRECTION_TEXT, _learning_phase_text, _clarification_from, _learning_bundle, _brief_operator, _visible_brief, _CLARIFICATION_PERMIT, _CLARIFICATION_CONTEXT, _with_brief, _pending_route, _with_route, _acceptance_chain, _contribution_visible, _role_contributions, _current_run_id, _candidate_text, _plan_sha, _acceptance_fields, _native_gate_batches, _HOST_CAPTURE_KEYS, _host_observation_row, _host_capture_present, _host_execution, _native_host_observations, _context_value, _assemble_action, _make_action, _require_pending_refusal, _require_tool_failure_text, _reject_illegal_alternative, _optional_tool_route, _tool_failure_metadata, tool_unavailable, _reject_legacy_observe, _require_matching_action, _stamp_assigned_field, _stamp_assignment, observe, _validate_review_digest, _route_context_changed, _validate_optional_route_context, _native_should_stop, _validate_native_receipt, _validate_native_gate_action, _ddc_prompt_digest, _ddc_premises_digest, _ddc_binding_broken, _ddc_readback_broken, _run_intake_broken, _validate_stored_intake, _validate_ddc_readback, _stopped_artifact_changed, _stopped_candidate_changed, _learn_consumption_broken, _validate_learn_consumption, _validate_host_intelligence_intake, _validate_current_contracts, _learning_paths_apply, _artifacts_rebound, _require_retained_keys, _validate_digest_bindings, _validate_retinue_artifacts, _acceptance_identity_unbound, _acceptance_check_unbound, _validate_acceptance_recheck, _path_text_changed, _paths_changed, _reason_present, _require_learning_outcome, _stamp_learning_stage, _validate_learning_outcome, _stamp_learning_review, _bound_learning_applies, _missing_learning_output, _require_bound_application, _bound_source_id, _bound_recheck_identity, _bound_recheck_unbound, _validate_bound_recheck, _digestion_ancestry_broken, _validate_bound_digest, _validate_bound_intelligence, _validate_action_result)
from .run import (TeamworkRun, _require_acceptance_binding, _require_start_plan, _reject_unbound_explicit_checks, _require_checker_command, _teamwork_schema, _teamwork_run_id, _teamwork_objective, start_teamwork, _reject_legacy_resume, _reject_open_intake, _observation_coverage_open, _reject_open_sources, _reject_unstopped_resume, _require_continuation_allowance, resume_teamwork, _automatic_density_checkpoint, _density_checkpoint, _drive_executor_gate, _executor_failure, _drive_one, drive_teamwork, ref_parallel_blind_cohort_dispatch, _cohort_schedule, _cohort_first_action, _cohort_producer_match, _cohort_producer, _cohort_trace_producer, _cohort_step_closed, _collect_blind_actions, _run_cohort, _merge_cohort_seat, _merge_cohort, parallel_blind_cohort_dispatch, apply_preset_to_run, pack_run_bundle, verify_run_bundle, replay_run_bundle)
