"""Fixed mediated routes for the selected research HTTP composition."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result


@dataclass(frozen=True)
class ResearchDispatchProfile:
    schema_version: str = "woland.research-dispatch.v1"
    routes: tuple[tuple[str, str], ...] = (
        ("candidate", "complete_task_turn"),
        ("propose", "complete_task_turn"),
    )


RESEARCH_PFP_PROFILE = ResearchDispatchProfile()


def validate_research_dispatch_profile(
    profile: ResearchDispatchProfile,
) -> Result[ResearchDispatchProfile, Refusal]:
    if type(profile) is not ResearchDispatchProfile:
        return Err(Refusal("PFP_ROUTE_PROFILE_INVALID", "research profile must have its exact type"))
    if profile.schema_version != RESEARCH_PFP_PROFILE.schema_version:
        return Err(Refusal("PFP_ROUTE_PROFILE_UNSUPPORTED", "research route version is unsupported"))
    if profile.routes != RESEARCH_PFP_PROFILE.routes:
        return Err(Refusal("PFP_ROUTE_UNBOUND", "research routes must bind the shared PFP task adapter"))
    return Ok(profile)
