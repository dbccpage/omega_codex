"""Operad Prompt Binding Value Object.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Mapping

from omega_engine.moscow.operads.domain.operad import ADMITTED_FINITE_COLOURS


@dataclass(frozen=True)
class OperadPromptBinding:
    """Binds a prompt node to a coloured operad operation and degree-of-freedom locks.

    Declares preflight constraints; it does not certify mathematical exactness.

    PH-BIND-01: sources have a complete ordered slot map.
    PH-BIND-02: admitted configuration cannot change through caller aliases.

    Declared constraints include:
    1. Typed source/target colours from ADMITTED_FINITE_COLOURS.
    2. Independent sub-channel pins (`required_slot_pins`) with zero free tuning parameters.
    3. Cross-slot canonical witness equality (`cross_slot_equality_groups`) across Paper, Code, and Proof.
    4. Boundary/counterexample falsifier slots (`required_boundary_witness_slots`) preventing scalar proxy substitution.
    """

    operation_id: str
    source_colours: tuple[str, ...]
    target_colour: str
    slot_to_colour: Mapping[str, str] = field(default_factory=dict)
    required_slot_pins: tuple[str, ...] = ()
    cross_slot_equality_groups: tuple[tuple[str, ...], ...] = ()
    required_boundary_witness_slots: tuple[str, ...] = ()
    equivariant: bool = False
    residual_effect: str = "contractive"

    def __post_init__(self) -> None:
        if type(self.operation_id) is not str or not self.operation_id.strip():
            raise ValueError("OPERAD_BINDING_INVALID: operation_id must be a non-empty string")
        if not isinstance(self.source_colours, (tuple, list)):
            raise ValueError("OPERAD_BINDING_INVALID: source_colours must be an array")
        object.__setattr__(self, "source_colours", tuple(self.source_colours))
        for c in (*self.source_colours, self.target_colour):
            if type(c) is not str or c not in ADMITTED_FINITE_COLOURS:
                raise ValueError(f"OPERAD_BINDING_INVALID_COLOUR: {c!r} not in {ADMITTED_FINITE_COLOURS}")
        if not isinstance(self.slot_to_colour, Mapping):
            raise ValueError("OPERAD_BINDING_INVALID: slot_to_colour must be a mapping")
        slots = dict(self.slot_to_colour)
        if any(type(k) is not str or not k.strip() for k in slots):
            raise ValueError("OPERAD_BINDING_INVALID: slot names must be nonempty text")
        if tuple(slots.values()) != self.source_colours:
            raise ValueError("OPERAD_BINDING_INVALID: slot colours must match ordered sources")
        object.__setattr__(self, "slot_to_colour", MappingProxyType(slots))
        if type(self.equivariant) is not bool:
            raise ValueError("OPERAD_BINDING_INVALID: equivariant must be boolean")
        for name in ("required_slot_pins", "required_boundary_witness_slots"):
            values = getattr(self, name)
            if (not isinstance(values, (tuple, list))
                    or any(type(s) is not str or not s.strip() for s in values)
                    or len(set(values)) != len(values)):
                raise ValueError(f"OPERAD_BINDING_INVALID: {name}")
            object.__setattr__(self, name, tuple(values))
        if not isinstance(self.cross_slot_equality_groups, (tuple, list)):
            raise ValueError("OPERAD_BINDING_INVALID: equality groups must be an array")
        groups = []
        for group in self.cross_slot_equality_groups:
            if (not isinstance(group, (tuple, list)) or len(group) < 2
                    or any(type(s) is not str or not s.strip() for s in group)
                    or len(set(group)) != len(group)):
                raise ValueError("OPERAD_BINDING_INVALID: equality group needs distinct slots")
            groups.append(tuple(group))
        object.__setattr__(
            self,
            "cross_slot_equality_groups",
            tuple(groups),
        )

    @property
    def locked_constraint_count(self) -> int:
        """Count declared checks; this is not a mathematical dimension."""
        return (
            len(self.source_colours)
            + len(self.required_slot_pins)
            + len(self.cross_slot_equality_groups)
            + len(self.required_boundary_witness_slots)
        )


__all__ = ["OperadPromptBinding"]
