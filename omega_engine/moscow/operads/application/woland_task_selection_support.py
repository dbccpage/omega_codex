from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ..domain.entities.operation_v3 import PortSpecV3
from ..domain.entities.skill_document_v3 import SkillDocumentV3
from .woland_candidate_plan import (
    _CAPABILITY_NAME,
    _MAX_INSTRUCTION_BYTES,
    _MAX_TREE_NODES,
    CandidateInstructionPlanV01,
    PlanNodeV01,
    PlanRefusal,
    _bound_port,
    compile_candidate_plan,
    port_contract,
)

_ID = re.compile("[a-z][a-z0-9_.-]{0,127}\\Z")
_DIGEST = re.compile("sha256:[0-9a-f]{64}\\Z")
_MAX_ROUTES = 64


def _canonical(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode(
        "ascii"
    )


def task_shape_digest(task: WolandTaskShapeV01) -> str:
    """Bind the actual ordered task contract using the historical wire profile."""
    from .woland_task_shape_v01 import WolandTaskShapeV01

    if type(task) is not WolandTaskShapeV01:
        raise PlanRefusal("TASK_SHAPE_INVALID", "exact task shape required")
    task_record = {
        "schema": "oewas.woland.task_shape.v0.1",
        "request_digest": task.request_digest,
        "workload_profile_id": task.workload_profile_id,
        "workload_profile_digest": task.workload_profile_digest,
        "domain_id": task.domain_id,
        "inputs": [port_contract(port) for port in task.inputs],
        "output": port_contract(task.output),
        "required_operation_ids": sorted(task.required_operation_ids),
        "allowed_effects": sorted(task.allowed_effects),
        "allowed_tool_refs": sorted(task.allowed_tool_refs),
        "max_nodes": task.max_nodes,
        "max_instruction_bytes": task.max_instruction_bytes,
    }
    return "sha256:" + hashlib.sha256(_canonical(task_record)).hexdigest()


def select_candidate_plan(
    task: WolandTaskShapeV01, routes: tuple[WolandCandidateRouteV01, ...]
) -> Result[SelectedCandidatePlanV01, PlanRefusal]:
    """Return the unique applicable candidate or a typed selection refusal."""
    try:
        return Ok(_select_candidate_plan(task, routes))
    except PlanRefusal as error:
        return Err(error)


def _select_candidate_plan(
    task: WolandTaskShapeV01, routes: tuple[WolandCandidateRouteV01, ...]
) -> SelectedCandidatePlanV01:
    """Choose the unique least-node plan satisfying all task obligations.

    A malformed matching route refuses the entire selection. A narrower plan
    wins only after exact profile/domain/boundary and required-operation checks;
    equal minima are ambiguous, never
    settled by route order, prose, or a model.
    """
    from .selected_candidate_plan_v01 import SelectedCandidatePlanV01
    from .woland_candidate_route_v01 import WolandCandidateRouteV01
    from .woland_task_shape_v01 import WolandTaskShapeV01

    if (
        type(task) is not WolandTaskShapeV01
        or type(routes) is not tuple
        or (not 1 <= len(routes) <= _MAX_ROUTES)
    ):
        raise PlanRefusal("SELECTION_INPUT_INVALID", "task and bounded route tuple required")
    if any((type(route) is not WolandCandidateRouteV01 for route in routes)):
        raise PlanRefusal("SELECTION_INPUT_INVALID", "route type")
    route_ids = [route.route_id for route in routes]
    if len(route_ids) != len(set(route_ids)):
        raise PlanRefusal("DUPLICATE_ROUTE_ID", "route ids must be unique")
    considered: list[tuple[WolandCandidateRouteV01, CandidateInstructionPlanV01, bool]] = []
    applicable: list[tuple[WolandCandidateRouteV01, CandidateInstructionPlanV01]] = []
    for route in sorted(routes, key=lambda item: item.route_id):
        if (route.workload_profile_id, route.workload_profile_digest, route.domain_id) != (
            task.workload_profile_id,
            task.workload_profile_digest,
            task.domain_id,
        ):
            continue
        compiled = compile_candidate_plan(
            route.documents,
            route.root,
            allowed_effects=task.allowed_effects,
            allowed_tool_refs=task.allowed_tool_refs,
            max_nodes=task.max_nodes,
            max_instruction_bytes=task.max_instruction_bytes,
            projection=route.projection,
            projection_path=route.projection_path,
        )
        if compiled.is_err:
            raise compiled.error
        plan = compiled.value
        matches = (
            tuple((port_contract(port) for port in plan.inputs))
            == tuple((port_contract(port) for port in task.inputs))
            and port_contract(plan.output) == port_contract(task.output)
            and (task.required_operation_ids <= set(plan.operation_ids))
        )
        considered.append((route, plan, matches))
        if matches:
            applicable.append((route, plan))
    if not applicable:
        raise PlanRefusal("NO_APPLICABLE_PLAN", f"{task.workload_profile_id}:{task.domain_id}")
    least_nodes = min((plan.operation_count for _, plan in applicable))
    minima = [(route, plan) for route, plan in applicable if plan.operation_count == least_nodes]
    if len(minima) != 1:
        raise PlanRefusal(
            "AMBIGUOUS_APPLICABILITY", ",".join((route.route_id for route, _ in minima))
        )
    route, plan = minima[0]
    task_digest = task_shape_digest(task)
    eligible = tuple(((item.route_id, candidate.plan_digest) for item, candidate in applicable))
    considered_rows = tuple(
        ((item.route_id, candidate.plan_digest, matches) for item, candidate, matches in considered)
    )
    selection_record = {
        "schema": "oewas.woland.candidate_selection.v0.1",
        "task_shape_digest": task_digest,
        "applicable_routes": eligible,
        "considered_routes": considered_rows,
        "selected_route_id": route.route_id,
        "selected_plan_digest": plan.plan_digest,
    }
    return SelectedCandidatePlanV01(
        task_shape_digest=task_digest,
        route_id=route.route_id,
        plan=plan,
        considered_routes=considered_rows,
        applicable_routes=eligible,
        selection_digest="sha256:" + hashlib.sha256(_canonical(selection_record)).hexdigest(),
    )


_EXPORTS = [
    "SelectedCandidatePlanV01",
    "WolandCandidateRouteV01",
    "WolandTaskShapeV01",
    "select_candidate_plan",
    "task_shape_digest",
]

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .selected_candidate_plan_v01 import SelectedCandidatePlanV01
    from .woland_candidate_route_v01 import WolandCandidateRouteV01
    from .woland_task_shape_v01 import WolandTaskShapeV01
