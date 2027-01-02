"""Read-only software planning through the existing research carrier port.

AuthorityEffect: None. No apply or admission authority.
"""
from __future__ import annotations

import hashlib
from pathlib import Path
from typing import Any, Dict, Optional

from omega_engine_woland.domain.research.code_plan import (
    AUTHORITY_EFFECT,
    PROGRAM_SOFTWARE,
    CodePlanError,
    CodeRunPlan,
)
from omega_engine_woland.domain.research.protocols import PaperCarrierPort, get_paper_carrier_port
from omega_engine_woland.domain.research.stage_spec import CODE_STAGE_PIPELINE, code_catalog


def _fingerprint(target: Path) -> str:
    h = hashlib.sha256()
    h.update(str(target.resolve()).encode("utf-8"))
    if target.is_file():
        h.update(target.read_bytes()[:65536])
    elif target.is_dir():
        names = sorted(p.name for p in target.iterdir())[:50]
        h.update("\n".join(names).encode("utf-8"))
    return h.hexdigest()


def plan_software(
    target_path: Path | str,
    *,
    program_id: str = PROGRAM_SOFTWARE,
    enforce_estate: bool = True,
    repo_root: Optional[Path] = None,
    profiles_dir: Optional[Path] = None,
    carrier_port: PaperCarrierPort | None = None,
) -> Dict[str, Any]:
    """Plan CODE_STAGE_PIPELINE for a software target under program software."""
    target = Path(target_path)
    if not target.exists():
        raise CodePlanError(f"target does not exist: {target}")

    port = carrier_port or get_paper_carrier_port()
    profile = port.load_program_profile(program_id, profiles_dir=profiles_dir)
    if profile.id != PROGRAM_SOFTWARE and program_id not in (
        PROGRAM_SOFTWARE,
        "rip-code",
    ):
        # allow only software specialization for this planner
        if "software" not in profile.id and "code" not in (profile.notes or "").lower():
            raise CodePlanError(
                f"plan_software expects program software; got {profile.id!r}"
            )

    if enforce_estate:
        port.enforce_estate_path_gate(target, profile, repo_root=repo_root)

    required = [s.stage_id for s in CODE_STAGE_PIPELINE]
    plan = CodeRunPlan(
        target_path=str(target.resolve()),
        target_hash=_fingerprint(target),
        program_id=profile.id,
        required_stage_ids=required,
        skipped_stage_ids=[],  # no paper stage_5 on software path
        stage_catalog=code_catalog(),
        notes=[
            f"program={profile.id}",
            f"estate_paths={profile.estate_paths}",
            f"default_lanes={profile.default_lanes}",
            "paper stage_5 public object = N/A for software default",
            "human ACCEPT required for any apply",
        ],
    )
    if profile.notes:
        plan.notes.append(f"profile note: {profile.notes[:200]}")

    return {
        "plan": plan.to_dict(),
        "program": profile.to_dict(),
        "increment": "no",
        "authority_effect": AUTHORITY_EFFECT,
        "claims_global_green": False,
    }
