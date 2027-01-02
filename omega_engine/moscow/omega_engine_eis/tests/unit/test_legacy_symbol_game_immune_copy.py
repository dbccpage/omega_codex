"""The Symbol Game's second immune copy is documented as legacy, with its differences.

`omega_engine_pfp/domain/immune` is not reconciled with OEEIS (its
callers would break). Instead it names OEEIS as the owner and lists how it
differs; these tests pin each listed difference so the notice cannot go stale
silently.
"""

from __future__ import annotations

import omega_engine_pfp.domain.immune as legacy
from omega_engine_epistemic_immune_system.domain.danger_gate import TwoSignalDangerGate
from omega_engine_epistemic_immune_system.domain.value_objects import (
    DangerDecision,
    DangerSeverity,
    Signal2Danger,
)
from omega_engine_pfp.infrastructure.adapters import rust_immune_turn_loop  # noqa: F401  binds the immune kernel


def test_the_legacy_package_names_oeeis_as_owner() -> None:
    doc = legacy.__doc__ or ""
    assert "LEGACY COPY" in doc
    assert "omega_engine_epistemic_immune_system" in doc


def test_documented_difference_signal2_alone() -> None:
    legacy_decision = legacy.TwoSignalDangerGate.evaluate(
        [],
        legacy.Signal2DangerState(
            danger_type="HOST_REFUSAL",
            severity=legacy.DangerSeverity.CRITICAL,
            defect_count=1,
            evidence_digest="sha256:" + "a" * 64,
        ),
    )
    oeeis = TwoSignalDangerGate.evaluate(
        [], Signal2Danger("PROTECTED_FIELD_VIOLATION", DangerSeverity.CRITICAL, 1, "sha256:" + "a" * 64, "host")
    )
    assert oeeis.decision == DangerDecision.DIAGNOSTIC_ONLY
    assert legacy_decision.decision.value == "DEFENSIVE_LOCKDOWN"
