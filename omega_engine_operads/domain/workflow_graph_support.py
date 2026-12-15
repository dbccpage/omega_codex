from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Mapping
from .planar_substitution import OperadOperation, SubstitutionError
from .planar_substitution import substitute as _substitute

REQUIRED_WORKFLOW_KEYS = (
    "workflow_id",
    "name",
    "source_colours",
    "target_colour",
    "pipeline",
    "authority_effect",
)


def _require_keys(data: Any, target_name: str) -> None:
    from .workflow_error import WorkflowError

    if not isinstance(data, dict):
        raise WorkflowError("NOT_AN_OBJECT", f"{target_name} is not a JSON object")
    missing = [key for key in REQUIRED_WORKFLOW_KEYS if key not in data]
    if missing:
        raise WorkflowError("MISSING_KEYS", f"{target_name} is missing: {', '.join(missing)}")


def _pipeline_step(step: object, index: int) -> dict[str, Any]:
    from .workflow_error import WorkflowError

    if not isinstance(step, dict):
        raise WorkflowError("BAD_STEP", f"pipeline step {index} must be an object")
    return step


def validate_workflow(
    workflow: Mapping[str, Any], garden: Mapping[str, OperadOperation]
) -> WorkflowReport:
    """Compose a parsed workflow against a skill garden.

    The loader reads the file. This function only sees the object and the
    operations that are allowed to appear in it.
    """
    from .workflow_error import WorkflowError
    from .workflow_finding import WorkflowFinding
    from .workflow_report import WorkflowReport

    if not isinstance(workflow, dict):
        raise WorkflowError("BAD_INPUT", "workflow must be a parsed object")
    data = workflow
    target_name = str(data.get("name", data.get("workflow_id", "workflow")))
    _require_keys(data, target_name)
    known = garden
    workflow_id = str(data["workflow_id"])
    findings: list[WorkflowFinding] = []
    try:
        declared = OperadOperation(
            name=workflow_id,
            source_colours=tuple(data["source_colours"]),
            target_colour=str(data["target_colour"]),
        )
    except SubstitutionError as exc:
        raise WorkflowError(
            "BAD_SIGNATURE", f"{workflow_id} declares an invalid signature: {exc}"
        ) from exc
    if data["authority_effect"] != "None":
        findings.append(
            WorkflowFinding(
                workflow_id=workflow_id,
                code="AUTHORITY",
                detail=f"authority_effect is {data['authority_effect']!r}, not None",
            )
        )
    pipeline = data["pipeline"]
    if not isinstance(pipeline, list) or not pipeline:
        findings.append(
            WorkflowFinding(
                workflow_id=workflow_id,
                code="EMPTY_PIPELINE",
                detail="a workflow with no steps composes nothing",
            )
        )
        return WorkflowReport(workflow_id, declared, None, tuple(findings))
    current: OperadOperation | None = declared
    for index, step in enumerate(pipeline):
        step = _pipeline_step(step, index)
        name = step.get("operation")
        slot = step.get("slot")
        phi = known.get(name) if isinstance(name, str) else None
        if phi is None:
            findings.append(
                WorkflowFinding(
                    workflow_id=workflow_id,
                    code="UNKNOWN_OPERATION",
                    detail=f"{name!r} is not a skill in the garden",
                    step_index=index,
                    operation=name,
                )
            )
            current = None
            continue
        if current is None:
            continue
        sub_res = _substitute(current, slot, phi)
        if sub_res.is_err:
            exc = sub_res.error
            findings.append(
                WorkflowFinding(
                    workflow_id=workflow_id,
                    code=exc.code,
                    detail=str(exc),
                    step_index=index,
                    operation=name,
                )
            )
            current = None
        else:
            current = sub_res.unwrap()
    if current is not None and current.source_colours != declared.source_colours:
        findings.append(
            WorkflowFinding(
                workflow_id=workflow_id,
                code="INPUT_SIGNATURE_DRIFT",
                detail=f"the pipeline requires {current.source_colours} but the workflow declares {declared.source_colours}",
            )
        )
    return WorkflowReport(workflow_id, declared, current, tuple(findings))


def unknown_operations(reports: tuple[WorkflowReport, ...]) -> tuple[str, ...]:
    """Every operation named by a workflow that is not a skill."""
    return tuple(
        sorted(
            {
                finding.operation
                for report in reports
                for finding in report.findings
                if finding.code == "UNKNOWN_OPERATION"
                and isinstance(finding.operation, str)
                and finding.operation
            }
        )
    )


_EXPORTS = [
    "DangerSignalPolicy",
    "REQUIRED_WORKFLOW_KEYS",
    "WorkflowError",
    "WorkflowFinding",
    "WorkflowReport",
    "unknown_operations",
    "validate_workflow",
]

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .workflow_report import WorkflowReport
