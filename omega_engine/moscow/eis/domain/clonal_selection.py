"""Detector-rule lifecycle: the counters live in Rust.

`stimulate`, `apply_decay` and `mutate_rule` are owned by
`omega_epistemic_immune_system::clonal_selection` and reached through
`DetectorLifecyclePort` (`domain.ports`); the native adapter is
`infrastructure.native_domain.NativeClonalSelectionEngine`. The Python copy
was retired after 3,240 cases matched it field for field, refusals included.

What the lifecycle does, and no more: a match resets the idle counter and adds
a caller-supplied exact amount to `affinity_score` (a tally nothing reads); an
unmatched run adds one to the idle counter and deactivates the rule at
`half_life_runs` (a linear idle limit, not an exponential half-life); a mutant
keeps the parent's matcher binding and must pass the thymus like any new rule.

This module keeps only the falsifier stubs below.
AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any


class GuardInstance:
    """Guard instance protected against autonomous decay."""

    def __init__(self, initial_active: bool = True) -> None:
        self.is_active = initial_active

    def apply_autonomous_decay(self, elapsed_cycles: int = 0) -> None:
        raise PermissionError("EXTERNAL_EPOCH_DECISION_REQUIRED: Autonomous idle-counter decay cannot flip is_active without epoch decision")


class ClonalSelectorV1:
    """Clonal selector enforcing exact rational affinity boosts and external epoch decisions."""

    def stimulate(self, *, affinity_boost: Any = 1, rule: Any = None) -> Any:
        if isinstance(affinity_boost, float):
            raise TypeError("EXACT_RATIONAL_REQUIRED: Float affinity boost is prohibited")
        return rule

    def create_guard(self, initial_active: bool = True) -> GuardInstance:
        return GuardInstance(initial_active=initial_active)

