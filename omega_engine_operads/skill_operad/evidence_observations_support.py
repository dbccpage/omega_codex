from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Any, Mapping

RECORDED_SCHEMA = "omega.operad.execution_trace.v1"


def classify_residual_observation(
    row: Mapping[str, Any], source_index: int = 0
) -> ResidualObservation:
    """Classify one ledger row without upgrading it to evidence."""
    from .legacy_residual_observation import LegacyResidualObservation
    from .recorded_residual_observation import RecordedResidualObservation
    from .residual_observation_error import ResidualObservationError

    if not isinstance(row, Mapping):
        raise ResidualObservationError("residual observation must be an object")
    skill_id = row.get("skill_id")
    run_id = row.get("run_id")
    if not isinstance(skill_id, str) or not skill_id.strip():
        raise ResidualObservationError("skill_id must be a non-empty string")
    if not isinstance(run_id, str) or not run_id.strip():
        raise ResidualObservationError("run_id must be a non-empty string")
    try:
        before = float(row["phi_before"])
        after = float(row["phi_after"])
    except (KeyError, TypeError, ValueError) as exc:
        raise ResidualObservationError("phi values must be numeric") from exc
    if not math.isfinite(before) or not math.isfinite(after):
        raise ResidualObservationError("phi values must be finite")
    if before < 0.0 or after < 0.0:
        raise ResidualObservationError("phi values must be non-negative")
    schema = row.get("schema")
    if schema == RECORDED_SCHEMA and isinstance(row.get("entry_id"), str):
        cls = RecordedResidualObservation
        classification = "RecordedResidualObservation"
    else:
        cls = LegacyResidualObservation
        classification = "LegacyResidualObservation"
    return cls(
        skill_id=skill_id.strip(),
        run_id=run_id.strip(),
        phi_before=before,
        phi_after=after,
        classification=classification,
        source_index=source_index,
    )


def classify_residual_rows(rows: object) -> list[ResidualObservation]:
    from .residual_observation_error import ResidualObservationError

    if not isinstance(rows, list):
        raise ResidualObservationError("residual ledger must be a JSON array")
    return [classify_residual_observation(row, index) for index, row in enumerate(rows)]


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .residual_observation import ResidualObservation
