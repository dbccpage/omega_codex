"""DDC Tape Trajectory DFA Validator (Sprint 026 Remediation).

Validates DDC tape based on OE-010 laws:
1. AE=None (Authority Effect is None)
2. Post-T nonmutation
3. Intake refusals remain outside the trace

AuthorityEffect: None.
"""

from __future__ import annotations

import sys
from typing import Any, Dict, Sequence


def validate_ddc_trajectory(trajectory: Sequence[Dict[str, Any]]) -> tuple[bool, str]:
    """Validates a DDC trace according to OE-010 rules.

    Each item in the trajectory is a dict representing a state, e.g.:
    {
        "state": "E",
        "authority_effect": "None",
        "is_intake_refusal": False
    }
    """
    if not trajectory:
        return False, "empty trajectory"

    has_reached_t = False
    terminal_step: Dict[str, Any] | None = None

    for i, step in enumerate(trajectory):
        state = (step.get("state") or "").strip().upper()
        ae = step.get("authority_effect")
        is_refusal = step.get("is_intake_refusal", False)

        # Rule 1: AE=None
        if ae != "None":
            return False, f"Rule violation: AuthorityEffect must be 'None', found {ae!r} at index {i}"

        # Rule 3: Intake refusals must stay outside the trace
        if is_refusal:
            return False, f"Rule violation: Intake refusal found in trace at index {i} (must remain outside)"

        # Rule 2: Post-T nonmutation (state letter AND active payload/dict must remain identical)
        if has_reached_t:
            if state != "T":
                return False, f"Rule violation: Post-T state mutation detected at index {i} ('T' -> {state!r})"
            if step != terminal_step:
                return (
                    False,
                    f"Rule violation: Post-T payload mutation detected at index {i}: "
                    f"expected {terminal_step!r}, observed {step!r}",
                )

        if state == "T" and not has_reached_t:
            has_reached_t = True
            terminal_step = dict(step)

    return True, "VALID_DDC_TRAJECTORY"


def validate_dda_trajectory(trajectory: Sequence[Dict[str, Any]]) -> tuple[bool, str]:
    """Backwards compatibility alias for validate_ddc_trajectory."""
    ok, msg = validate_ddc_trajectory(trajectory)
    if ok and msg == "VALID_DDC_TRAJECTORY":
        return True, "VALID_DDA_TRAJECTORY"
    return ok, msg


def main() -> int:
    sample_valid = [
        {"state": "E", "authority_effect": "None"},
        {"state": "R", "authority_effect": "None"},
        {"state": "T", "authority_effect": "None"},
        {"state": "T", "authority_effect": "None"},
    ]
    ok, msg = validate_ddc_trajectory(sample_valid)
    if not ok:
        print(f"[FAIL] DDC Tape Validator self-test failed: {msg}")
        return 1
    print("[PASS] DDC Tape Trajectory Validator: self-test OK")
    return 0


__all__ = ["validate_ddc_trajectory", "validate_dda_trajectory", "main"]

if __name__ == "__main__":
    sys.exit(main())
