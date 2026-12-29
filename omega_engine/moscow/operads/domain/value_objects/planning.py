"""Exact, bounded requests for ordered workflow search."""

from __future__ import annotations

from dataclasses import dataclass

from ..errors import DomainInvariantError, Err, Ok, Result
from .port_spec import PortSpecV3


@dataclass(frozen=True, slots=True)
class PlanSearchRequestV1:
    inputs: tuple[PortSpecV3, ...]
    output: PortSpecV3
    allowed_operation_ids: frozenset[str]
    allowed_effects: frozenset[str] = frozenset()
    allowed_tool_refs: frozenset[str] = frozenset()
    max_nodes: int = 32
    max_depth: int = 8
    max_expanded_states: int = 10000
    max_candidates: int = 3

    @staticmethod
    def validate(
        inputs: tuple[PortSpecV3, ...],
        output: PortSpecV3,
        allowed_operation_ids: frozenset[str],
        allowed_effects: frozenset[str] = frozenset(),
        allowed_tool_refs: frozenset[str] = frozenset(),
        max_nodes: int = 32,
        max_depth: int = 8,
        max_expanded_states: int = 10000,
        max_candidates: int = 3,
    ) -> Result[None, DomainInvariantError]:
        """Validate search request bounds, returning Ok(None) or Err(DomainInvariantError)."""
        if type(inputs) is not tuple or len(inputs) > 128 or any(type(p) is not PortSpecV3 for p in inputs):
            return Err(DomainInvariantError(
                code="PLAN_INPUT_INVALID",
                message="Inputs must be a tuple of PortSpecV3 (max 128)",
                locus="PlanSearchRequestV1.inputs",
            ))
        if type(output) is not PortSpecV3:
            return Err(DomainInvariantError(
                code="PLAN_OUTPUT_INVALID",
                message="Output must be a PortSpecV3 instance",
                locus="PlanSearchRequestV1.output",
            ))
        for values, name in (
            (allowed_operation_ids, "allowed_operation_ids"),
            (allowed_effects, "allowed_effects"),
            (allowed_tool_refs, "allowed_tool_refs"),
        ):
            if type(values) is not frozenset or any(
                type(v) is not str or not v.strip() or len(v.strip()) > 512 for v in values
            ):
                return Err(DomainInvariantError(
                    code="PLAN_CEILING_INVALID",
                    message=f"{name} must be a frozenset of non-empty strings <= 512 chars",
                    locus=f"PlanSearchRequestV1.{name}",
                ))
        for value, maximum, name in (
            (max_nodes, 128, "max_nodes"),
            (max_depth, 16, "max_depth"),
            (max_expanded_states, 100000, "max_expanded_states"),
            (max_candidates, 10, "max_candidates"),
        ):
            if type(value) is not int or isinstance(value, bool) or not 1 <= value <= maximum:
                return Err(DomainInvariantError(
                    code="PLAN_CEILING_INVALID",
                    message=f"{name} must be an integer between 1 and {maximum}",
                    locus=f"PlanSearchRequestV1.{name}",
                ))
        return Ok(None)

    @classmethod
    def create(
        cls,
        inputs: tuple[PortSpecV3, ...],
        output: PortSpecV3,
        allowed_operation_ids: frozenset[str],
        allowed_effects: frozenset[str] = frozenset(),
        allowed_tool_refs: frozenset[str] = frozenset(),
        max_nodes: int = 32,
        max_depth: int = 8,
        max_expanded_states: int = 10000,
        max_candidates: int = 3,
    ) -> Result[PlanSearchRequestV1, DomainInvariantError]:
        """ROP constructor returning Result[PlanSearchRequestV1, DomainInvariantError]."""
        check = cls.validate(
            inputs=inputs,
            output=output,
            allowed_operation_ids=allowed_operation_ids,
            allowed_effects=allowed_effects,
            allowed_tool_refs=allowed_tool_refs,
            max_nodes=max_nodes,
            max_depth=max_depth,
            max_expanded_states=max_expanded_states,
            max_candidates=max_candidates,
        )
        if check.is_err:
            return Err(check.unwrap_err())
        return Ok(cls(
            inputs=inputs,
            output=output,
            allowed_operation_ids=allowed_operation_ids,
            allowed_effects=allowed_effects,
            allowed_tool_refs=allowed_tool_refs,
            max_nodes=max_nodes,
            max_depth=max_depth,
            max_expanded_states=max_expanded_states,
            max_candidates=max_candidates,
        ))

    def __post_init__(self) -> None:
        check = self.validate(
            inputs=self.inputs,
            output=self.output,
            allowed_operation_ids=self.allowed_operation_ids,
            allowed_effects=self.allowed_effects,
            allowed_tool_refs=self.allowed_tool_refs,
            max_nodes=self.max_nodes,
            max_depth=self.max_depth,
            max_expanded_states=self.max_expanded_states,
            max_candidates=self.max_candidates,
        )
        if check.is_err:
            raise check.unwrap_err()
