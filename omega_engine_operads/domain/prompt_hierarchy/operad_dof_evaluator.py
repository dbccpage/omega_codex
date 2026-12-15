"""Declared prompt-constraint preflight, with independently supplied references.

PH-EVIDENCE-01: candidate fields cannot supply their own trusted pins or witnesses.
The legacy residual_degrees_of_freedom field counts outstanding declared checks;
it is not a dimension, theorem certificate, or native execution receipt.
AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from .operad_prompt_binding import OperadPromptBinding


def _same(left: Any, right: Any) -> bool:
    return type(left) is type(right) and left == right


import math


def is_vacuous_witness(val: Any) -> bool:
    """Return True if val represents vacuous evidence.

    Vacuous values include:
    - None
    - False (boolean False; boolean subclass guard enforced)
    - Empty or whitespace-only strings
    - Empty collections (lists, tuples, dicts, sets, frozensets)
    - Floating-point NaN values

    Legitimate mathematical values (including exact zero: 0, 0.0,
    Fraction(0), Decimal(0), or complex(0)) are NOT vacuous.
    """
    if val is None:
        return True
    if type(val) is bool:
        return not val
    if isinstance(val, str):
        return len(val.strip()) == 0
    if isinstance(val, (list, tuple, dict, set, frozenset)):
        return len(val) == 0
    if isinstance(val, float) and math.isnan(val):
        return True
    return False


def _present(value: Any) -> bool:
    return not is_vacuous_witness(value)



class OperadDofEvaluator:
    """Check declared constraints against host-provided reference evidence."""

    @staticmethod
    def evaluate_dof_locks(
        binding: OperadPromptBinding,
        payload: Mapping[str, Any],
        *,
        trusted_slot_pins: Mapping[str, Any] | None = None,
        trusted_witnesses: Mapping[str, Any] | None = None,
    ) -> tuple[int, str | None, str | None]:
        residual = binding.locked_constraint_count

        def refuse(code: str, message: str) -> tuple[int, str, str]:
            return residual, code, message

        # PH-SOURCE-01: absence of an explicit source map is never satisfaction.
        if tuple(binding.slot_to_colour.values()) != binding.source_colours:
            return refuse("OPERAD_ARITY_OR_COLOUR_MISMATCH", "Source slots do not match the signature")
        for slot in binding.slot_to_colour:
            if slot not in payload or payload[slot] is None:
                return refuse("OPERAD_MISSING_SOURCE_SLOT", f"Missing required source slot {slot!r}")
            residual -= 1

        pins = payload.get("slot_pins")
        if binding.required_slot_pins:
            if not isinstance(pins, Mapping):
                return refuse("DOF_UNPINNED_SUBCHANNEL_COMPENSATION", "Candidate slot_pins are absent")
            free = payload.get("free_parameter_count")
            if type(free) is not int or free != 0:
                return refuse("DOF_NONZERO_FREE_PARAMETERS", "Explicit free_parameter_count == 0 is required")
            for slot in binding.required_slot_pins:
                if slot not in payload or slot not in pins or not _same(payload[slot], pins[slot]):
                    return refuse("DOF_UNPINNED_SUBCHANNEL_COMPENSATION", f"Candidate pin differs for {slot!r}")
                if (trusted_slot_pins is None or slot not in trusted_slot_pins
                        or trusted_slot_pins[slot] is None):
                    return refuse("DOF_TRUSTED_PINS_REQUIRED", f"Independent pin is required for {slot!r}")
                if not _same(payload[slot], trusted_slot_pins[slot]):
                    return refuse("DOF_UNPINNED_SUBCHANNEL_COMPENSATION", f"Candidate differs from independent pin {slot!r}")
                residual -= 1

        for group in binding.cross_slot_equality_groups:
            if any(slot not in payload or not _present(payload[slot]) for slot in group):
                return refuse("DOF_WITNESS_CERTIFICATE_DESYNCHRONIZATION", f"Absent or vacuous witness in {group!r}")
            if any(not _same(payload[group[0]], payload[slot]) for slot in group[1:]):
                return refuse("DOF_WITNESS_CERTIFICATE_DESYNCHRONIZATION", f"Witnesses disagree in {group!r}")
            for slot in group:
                if (trusted_witnesses is None or slot not in trusted_witnesses
                        or not _present(trusted_witnesses[slot])):
                    return refuse("DOF_TRUSTED_WITNESS_REQUIRED", f"Independent witness is required for {slot!r}")
                if not _same(payload[slot], trusted_witnesses[slot]):
                    return refuse("DOF_WITNESS_CERTIFICATE_DESYNCHRONIZATION", f"Witness differs from independent reference {slot!r}")
            residual -= 1

        for slot in binding.required_boundary_witness_slots:
            if slot not in payload or not _present(payload[slot]) or payload[slot] is False:
                return refuse("DOF_SCALAR_PROXY_SUBSTITUTION", f"Absent or vacuous boundary witness {slot!r}")
            if (trusted_witnesses is None or slot not in trusted_witnesses
                    or not _present(trusted_witnesses[slot])):
                return refuse("DOF_TRUSTED_WITNESS_REQUIRED", f"Independent boundary witness is required for {slot!r}")
            if not _same(payload[slot], trusted_witnesses[slot]):
                return refuse("DOF_BOUNDARY_WITNESS_MISMATCH", f"Boundary witness differs from independent reference {slot!r}")
            residual -= 1

        return residual, None, None


def evaluate_operad_dof_locks(
    binding: OperadPromptBinding,
    payload: Mapping[str, Any],
    *,
    trusted_slot_pins: Mapping[str, Any] | None = None,
    trusted_witnesses: Mapping[str, Any] | None = None,
) -> tuple[int, str | None, str | None]:
    return OperadDofEvaluator.evaluate_dof_locks(
        binding, payload, trusted_slot_pins=trusted_slot_pins,
        trusted_witnesses=trusted_witnesses,
    )


__all__ = ["OperadDofEvaluator", "evaluate_operad_dof_locks", "is_vacuous_witness"]

