"""The Woland native adapter preserves the existing two-signal law."""

import os

import pytest

from omega_engine.moscow.operads.application.ports.immune_screen_port import (
    DetectorIdentity,
    DetectorMatch,
    HostDangerObservation,
    ImmuneEvidenceRefusal,
)
from omega_engine_woland.infrastructure.estates.native_immune_screen import NativeImmuneScreen

pytestmark = pytest.mark.skipif(
    not os.environ.get("OMEGA_SYMBOL_GAME_HOST"),
    reason="set OMEGA_SYMBOL_GAME_HOST to current build",
)

IDENTITY = DetectorIdentity("pharmacy-pattern", frozenset(), True)
MATCHES = (DetectorMatch("overreach", "universal claim", 0),)


def test_native_requires_both_independent_signals():
    screen = NativeImmuneScreen()
    one = screen.danger_verdict(MATCHES, None, detector=IDENTITY).unwrap()
    assert not one.blocks
    assert one.decision == "DIAGNOSTIC_ONLY"
    danger = HostDangerObservation(
        "PROTECTED_FIELD_VIOLATION", "HIGH", 1, "sha256:" + "a" * 64, "finite-checker"
    )
    both = screen.danger_verdict(MATCHES, danger, detector=IDENTITY).unwrap()
    assert both.blocks
    assert both.decision == "QUARANTINED"


def test_native_refuses_detector_as_its_own_host_observer():
    danger = HostDangerObservation(
        "PROTECTED_FIELD_VIOLATION", "HIGH", 1, "sha256:" + "a" * 64, "pharmacy-pattern"
    )
    refused = NativeImmuneScreen().danger_verdict(MATCHES, danger, detector=IDENTITY)
    assert refused.is_err and refused.error.code == "TWO_SIGNAL_COLLAPSE"
