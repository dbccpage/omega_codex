"""The experiment ports stay inside a declared file set. AuthorityEffect: None."""

from __future__ import annotations

import dataclasses
import subprocess
from pathlib import Path

from omega_engine_woland.use_cases.base_swarm.woland_swarm import WolandSpineV1

REPO = Path(__file__).resolve().parents[3]
EXPERIMENT_NAMES = r"CouncilNotice|council_notice|CognitiveScreen|cognitive_screen|ScreenSubjectKind"
DECLARED = {
    "omega_engine_woland/domain/council_notice.py",
    "omega_engine_woland/domain/cognitive_screen.py",
    "omega_engine_woland/infrastructure/experiments/__init__.py",
    "omega_engine_woland/infrastructure/experiments/council_notice.py",
    "omega_engine_woland/infrastructure/experiments/cognitive_screen.py",
    "omega_engine_woland/use_cases/base_swarm/woland_swarm.py",
    "omega_engine_woland/runtime.py",
}


def test_experiment_names_appear_only_in_declared_files():
    out = subprocess.run(
        ["git", "grep", "-lE", EXPERIMENT_NAMES, "--", "*.py", "*.rs", ":!*/tests/*"],
        cwd=REPO,
        capture_output=True,
        text=True,
    )
    assert out.returncode in (0, 1), out.stderr
    assert set(out.stdout.split()) <= DECLARED


def test_spine_experiment_fields_have_null_defaults():
    defaults = {
        f.name: f.default_factory()
        for f in dataclasses.fields(WolandSpineV1)
        if f.name in {"council_notice", "cognitive_screen"}
    }
    assert {type(v).__name__ for v in defaults.values()} == {"NullCouncilNotice", "NullCognitiveScreen"}
