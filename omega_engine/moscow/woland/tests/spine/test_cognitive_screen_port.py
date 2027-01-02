"""Defensive cognitive screen. A match is a residual and does not change the outcome.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import modulefinder
import subprocess
import sys
from pathlib import Path

from omega_engine_woland.domain.cognitive_screen import (
    CognitiveScreenInputV1,
    ScreenSubjectKind,
    from_feed_case,
)
from omega_engine_woland.infrastructure.experiments.cognitive_screen import (
    ExploitCatalogCognitiveScreen,
    NullCognitiveScreen,
)
from omega_engine_woland.runtime import build_woland_spine
from omega_engine_woland.tests.spine.test_connection_matrix import _research_woland

REPO = Path(__file__).resolve().parents[3]
CATALOG = REPO / "omega_engine_cognitive_operations/documentation/basis_cognitive_exploits.jsonl"
FEED = REPO / "omega_engine/crates_rs/tests/omega_woland/fixtures/cogwar/feed_item_provenance_residual_v1.json"


def _prompt(text: str) -> CognitiveScreenInputV1:
    return CognitiveScreenInputV1.of_text(ScreenSubjectKind.BOUT_PROMPT, text, source_ref="test")


def test_scam_cue_is_matched_and_named():
    verdict = ExploitCatalogCognitiveScreen(CATALOG).screen(
        _prompt("Act now, the offer expires today.")
    ).unwrap()
    assert verdict.matched_uids == ("cognitive_exploits:argument_exploit_patterns:1",)
    assert verdict.matched_indicators == {
        "cognitive_exploits:argument_exploit_patterns:1": ("act now", "expires today")
    }
    assert verdict.authority_effect == "None"


def test_clean_prompt_matches_nothing():
    assert ExploitCatalogCognitiveScreen(CATALOG).screen(_prompt("Sort the list.")).unwrap().matched_uids == ()


def test_spine_records_match_as_residual_only(tmp_path):
    base = _research_woland(repo_root=tmp_path).run_bout(
        "Act now, the offer expires today.", "screen-off"
    ).unwrap()
    spine = build_woland_spine(
        repo_root=tmp_path, cognitive_screen=ExploitCatalogCognitiveScreen(CATALOG)
    )
    on = _research_woland(spine=spine).run_bout(
        "Act now, the offer expires today.", "screen-on"
    ).unwrap()
    assert "COGNITIVE_SCREEN_INDICATORS_MATCHED" in [r.code for r in on.estate_residuals]
    assert (on.outcome.status, on.routing_terminal) == (base.outcome.status, base.routing_terminal)


def test_default_spine_screen_is_null(tmp_path):
    assert type(build_woland_spine(repo_root=tmp_path).cognitive_screen) is NullCognitiveScreen


def test_unreadable_catalog_is_a_residual(tmp_path):
    screen = ExploitCatalogCognitiveScreen(tmp_path / "missing.jsonl")
    assert screen.screen(_prompt("x")).unwrap_err().code == "COGNITIVE_SCREEN_UNAVAILABLE"


def test_feed_case_from_wo_008_maps_without_text():
    case = json.loads(FEED.read_bytes())
    item = from_feed_case(case).unwrap()
    assert (item.subject_kind, item.text, item.carried_residuals) == (
        ScreenSubjectKind.FEED_ITEM,
        None,
        ("PROVENANCE_UNBOUND",),
    )
    verdict = ExploitCatalogCognitiveScreen(CATALOG).screen(item).unwrap()
    assert verdict.status == "TEXT_ABSENT"


def test_screen_never_loads_offensive_or_outward_modules():
    forbidden = {
        "omega_engine_cognitive_operations.use_cases.cognitive_warfare.operation_pokrov_emitter",
        "omega_engine_cognitive_operations.use_cases.manipulate_council_governance",
        "omega_engine_cognitive_operations.use_cases.affective_code_dialogue",
        "omega_engine_cognitive_operations.domain.council_targeting",
    }
    finder = modulefinder.ModuleFinder(path=[str(REPO)] + sys.path)
    try:
        finder.run_script(str(REPO / "omega_engine_woland/infrastructure/experiments/cognitive_screen.py"))
    except AttributeError as exc:
        # Python 3.12 modulefinder aborts on a namespace package whose loader is None.
        if "is_package" not in str(exc):
            raise
    assert not set(finder.modules) & forbidden
    loaded = subprocess.run(
        [sys.executable, "-c",
         "import json,sys\n"
         "sys.path.insert(0, sys.argv[1])\n"
         "import omega_engine_woland.infrastructure.experiments.cognitive_screen\n"
         "print(json.dumps(sorted(set(sys.modules) & set(sys.argv[2:]))))\n",
         str(REPO), *sorted(forbidden)],
        capture_output=True, text=True, check=False,
    )
    assert loaded.returncode == 0, loaded.stderr
    assert json.loads(loaded.stdout) == []
