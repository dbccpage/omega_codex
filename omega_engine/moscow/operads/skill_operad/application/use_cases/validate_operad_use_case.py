"""ValidateOperadUseCase: Orchestrates multi-coloured operad validation,
two-layer grading laws, agent capability slices, and residual honesty audits.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any, Dict, List, Optional, Set

from ...domain.colours import ADMITTED_FINITE_COLOURS, Colour
from ...domain.errors import (
    ArityMismatchError,
    IllTypedCompositionError,
    InvalidColourError,
    MissingUnitError,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.operad.operad import AgentSlice, ColouredOperad
from omega_engine.moscow.operads.domain.operad.operation import OperationId, OperationSignature
from ...domain.ports import OperadRepositoryPort
from ..dto.operad_dto import ValidationReportDTO
from omega_engine.moscow.operads.domain.skill_source_error import SkillSourceError
from omega_engine.moscow.operads.domain.operad.errors import SliceViolationError
from omega_engine.moscow.operads.domain.operad.skill_source_port import SkillSourcePort
from omega_engine.moscow.operads.domain.operad.operad_validation_error import OperadValidationError


def load_entry_skills(
    skills_root: Path, sources: SkillSourcePort | None = None
) -> Result[Set[str], SkillSourceError] | Set[str]:
    direct = sources is None
    if sources is None:
        from omega_engine.moscow.operads.infrastructure.file_skill_source import FileSkillSource

        sources = FileSkillSource()
    paths = sources.discover(skills_root, "*/SKILL.md", recursive=False)
    if paths.is_err:
        return paths
    entries: Set[str] = set()
    for skill_path in paths.value:
        loaded = sources.read_text(skill_path, encoding="utf-8-sig")
        if loaded.is_err:
            return loaded
        parts = loaded.value.split("---", 2)
        if len(parts) < 3:
            return Err(SkillSourceError("SKILL_FRONTMATTER_INVALID", str(skill_path)))
        frontmatter = parts[1]
        if not re.search(r"(?m)^invocation:\s*entry\s*$", frontmatter):
            continue
        name = re.search(r"(?m)^name:\s*[\"']?([^\r\n\"']+)", frontmatter)
        entries.add(name.group(1).strip() if name else skill_path.parent.name)
    return entries if direct else Ok(entries)


def validate_composition_grading(
    compositions: List[Dict[str, Any]], entry_skills: Set[str]
) -> tuple[List[str], Set[str]]:
    """Refuse any operation composed above a terminal entry operation.

    A composite whose outer operation is entry-graded remains terminal.  Compute
    that closure before checking edges so a reordered matrix cannot hide an
    indirect discipline-over-entry composition.
    """
    terminal_entries = set(entry_skills)
    changed = True
    while changed:
        changed = False
        for composition in compositions:
            outer = composition.get("outer")
            result = composition.get("composite_id", composition.get("result"))
            if outer in terminal_entries and result and result not in terminal_entries:
                terminal_entries.add(str(result))
                changed = True

    errors: List[str] = []
    for composition in compositions:
        outer = composition.get("outer")
        inner = composition.get("inner")
        if inner in terminal_entries:
            errors.append(
                "Two-Layer Grading Violation: nothing may compose above "
                f"terminal entry operation '{inner}' (outer='{outer}')"
            )
    return errors, terminal_entries


class ValidateOperadUseCase:
    """Application use case for validating the multi-coloured operad and all governance boundaries."""

    def __init__(self, repository: OperadRepositoryPort, sources: SkillSourcePort) -> None:
        self.repository = repository
        self.sources = sources
        self.root_dir = repository.root_dir

    def execute(self) -> Result[ValidationReportDTO, OperadValidationError]:
        errors: List[str] = []
        warnings: List[str] = []

        loaded = self.repository.load_operad()
        if loaded.is_err:
            return Err(
                OperadValidationError((f"Failed to load operad signatures: {loaded.error}",))
            )
        operad = loaded.value
        units = operad.ensure_units()
        if units.is_err:
            return Err(OperadValidationError((f"Unit validation error: {units.error}",)))
        added_units = units.value
        validated = operad.validate_types()
        if validated.is_err:
            errors.append(f"Type validation error: {validated.error}")
        compositions = self.repository.load_composition_matrix()
        if compositions.is_err:
            return Err(OperadValidationError((str(compositions.error),)))
        comp_data = compositions.value
        for composition in comp_data.get("compositions", []):
            try:
                outer = composition["outer"]
                inner = composition["inner"]
                slot = composition["slot"]
                result_id = composition.get("composite_id", composition.get("result"))
                if type(slot) is not int or type(result_id) is not str or not result_id:
                    raise ValueError("composition needs an integer slot and result ID")
                result = operad.compose(outer, slot, inner, composite_id=result_id)
                if result.is_err:
                    errors.append(f"Composition {result_id} refused: {result.error}")
                    continue
                candidate = result.value
                existing = operad.operations.get(result_id)
                if existing is None:
                    admitted = operad.add_operation(candidate)
                    if admitted.is_err:
                        errors.append(str(admitted.error))
                elif existing.signature != candidate.signature:
                    errors.append(f"Composition {result_id} result signature differs")
            except (KeyError, TypeError, ValueError) as exc:
                errors.append(f"Invalid composition: {exc}")
        skills_root = self.root_dir.parent / "skills"
        loaded_entries = load_entry_skills(skills_root, self.sources)
        if loaded_entries.is_err:
            return Err(OperadValidationError((str(loaded_entries.error),)))
        entry_skills = loaded_entries.value
        grading_errors, _terminal_entries = validate_composition_grading(
            comp_data.get("compositions", []), entry_skills
        )
        errors.extend(grading_errors)

        assoc_laws = comp_data.get("associativity_laws", [])
        unverified_laws = []
        for law in assoc_laws:
            witness = law.get("verified_equal_id")
            if not (witness and witness in operad.operations):
                unverified_laws.append(
                    f"Declared: {law.get('left_composite')} == {law.get('right_composite')}"
                )

        loaded_slices = self.repository.load_agent_capability_slices()
        if loaded_slices.is_err:
            return Err(OperadValidationError((str(loaded_slices.error),)))
        slice_data = loaded_slices.value
        agents = slice_data.get("agents", {})
        slices_verified = 0

        for agent_id, data in agents.items():
            sliced = operad.slice(agent_id, data.get("licensed_skills", []))
            if sliced.is_err:
                errors.append(
                    f"Agent slice strict validation failed for '{agent_id}': {sliced.error}"
                )
            else:
                slices_verified += 1

        meta_skills = comp_data.get("synthesized_meta_skills", [])
        provisional_meta = {}
        for ms in meta_skills:
            ms_id = ms.get("id", "unknown")
            if ms.get("status") != "provisional":
                errors.append(f"Meta-skill '{ms_id}' is not provisional")
            else:
                provisional_meta[ms_id] = 1

        report = ValidationReportDTO(
            colour_count=len(operad.colours),
            operation_count=len(operad.operations),
            unit_count=len(added_units),
            admitted_entry_skills=sorted(list(entry_skills)),
            slices_verified=slices_verified,
            provisional_meta_skills=provisional_meta,
            unverified_laws=unverified_laws,
            is_valid=(len(errors) == 0),
            warnings=warnings,
            errors=errors,
        )

        if errors:
            return Err(OperadValidationError(tuple(errors)))
        return Ok(report)
