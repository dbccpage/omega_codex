"""The original pilot remains reproducible while the current input follows the repaired graph."""

import hashlib
import json
import subprocess
from pathlib import Path

from omega_engine_applications.omega_codex_apps.codex_search.atlas.use_cases.render_pilot_pages import RenderPilotPagesUseCase

ROOT = Path(__file__).resolve().parents[5]


def test_original_and_current_manifests_bind_their_own_git_editions():
    original_bytes = (ROOT / "omega_engine_applications/omega_codex_apps/codex_search/atlas/pilot_manifests/pilot_source_manifest.json").read_bytes()
    current = json.loads((ROOT / "omega_engine_applications/omega_codex_apps/codex_search/atlas/pilot_manifests/pilot_current_manifest.json").read_bytes())
    assert current["historical_manifest"]["sha256"] == hashlib.sha256(original_bytes).hexdigest()
    for manifest in (json.loads(original_bytes), current):
        assert {page["claim_id"] for page in manifest["pages"]} == {"DER-49", "DER-52", "OWE-3665"}
        for page in manifest["pages"]:
            for source in page["sources"]:
                contents = subprocess.check_output(
                    ["git", "-C", str(ROOT), "show", f"{manifest['edition_revision']}:{source['path']}"]
                )
                assert hashlib.sha256(contents).hexdigest() == source["sha256"]


def test_current_pilot_is_fresh_without_promoting_the_two_open_interpretations(tmp_path):
    bundle = RenderPilotPagesUseCase().execute(
        workspace_root=ROOT,
        manifest_path=ROOT / "omega_engine_applications/omega_codex_apps/codex_search/atlas/pilot_manifests/pilot_current_manifest.json",
        out_root=tmp_path / "exports",
        edition_label="current-repaired-pilot",
    ).unwrap()
    assert bundle.staleness_report.page_statuses == {
        "DER-52": "VALID", "DER-49": "VALID", "OWE-3665": "VALID"
    }
    assert bundle.pages["DER-52"].positive_label_allowed is True
    assert bundle.pages["DER-49"].positive_label_allowed is False
    assert bundle.pages["OWE-3665"].positive_label_allowed is False
    assert bundle.t7_cmp_status == "NOT_RUN"
