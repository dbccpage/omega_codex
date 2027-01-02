"""Exact historical-output custody does not authorize copies or live provider code."""

from __future__ import annotations

import hashlib
import json

import pytest

from omega_engine_operations.use_cases.cicd import challenge_harness_lints as lints
from omega_engine_woland.tests.providers import test_single_openrouter_call_site as gate

SOURCE = (
    "import requests\nrequests." + 'post("https://open' + 'router.ai/api/v1/chat/completions")\n'
).encode()


@pytest.fixture
def estate(tmp_path, monkeypatch):
    folder = tmp_path / "paper/publication/review"
    folder.mkdir(parents=True)
    source = folder / "output.py"
    source.write_bytes(SOURCE)
    manifest = folder / "manifest.json"
    manifest.write_text(
        json.dumps(
            {
                "schema": "pfp.publication-collection.v1",
                "status": "author-review; not deposited",
                "inputs": {"current/input.py": hashlib.sha256(SOURCE).hexdigest()},
                "outputs": {"publication/review/output.py": hashlib.sha256(SOURCE).hexdigest()},
            }
        ),
        encoding="utf-8",
    )
    monkeypatch.setattr(gate, "REPO", tmp_path)
    monkeypatch.setattr(
        gate,
        "_tracked_python",
        lambda: sorted(p.relative_to(tmp_path).as_posix() for p in tmp_path.rglob("*.py")),
    )
    monkeypatch.setattr(lints, "EVALUATOR_ROOT", tmp_path)
    monkeypatch.setattr(lints, "HISTORICAL_REPLAY_CONFIGS", {})
    monkeypatch.setattr(
        lints,
        "HISTORICAL_MANIFEST_TREES",
        (
            (
                manifest.relative_to(tmp_path).as_posix(),
                hashlib.sha256(manifest.read_bytes()).hexdigest(),
                "publication/review",
                "publication_outputs",
            ),
        ),
    )
    return tmp_path, folder, source, manifest


def test_exact_output_handling_leaves_raw_scanner_findings_visible(estate):
    root, _, source, _ = estate
    assert gate.offenders() == {source.relative_to(root).as_posix(): ["URL_LITERAL", "HTTP_CLIENT"]}
    assert gate.live_offenders() == {}


@pytest.mark.parametrize("location", ["input", "copy", "wrapper"])
def test_unregistered_live_source_and_copies_remain_blocking(estate, location):
    root, folder, _, _ = estate
    assert gate.live_offenders() == {}
    path = (
        root / "paper/current/input.py"
        if location == "input"
        else folder / ("copy.py" if location == "copy" else "replay.py")
    )
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(SOURCE)
    assert gate.live_offenders() == {
        path.relative_to(root).as_posix(): ["URL_LITERAL", "HTTP_CLIENT"]
    }
    assert len(gate.offenders()) == 2


@pytest.mark.parametrize("mutation", ["source", "missing", "manifest", "coherent"])
def test_changed_registered_bytes_or_resealed_manifest_refuse(estate, mutation):
    _, _, source, manifest = estate
    assert gate.live_offenders() == {}
    if mutation == "missing":
        source.unlink()
    elif mutation == "manifest":
        manifest.write_bytes(manifest.read_bytes() + b" ")
    else:
        source.write_bytes(SOURCE + b"# changed\n")
        if mutation == "coherent":
            value = json.loads(manifest.read_bytes())
            value["outputs"]["publication/review/output.py"] = hashlib.sha256(
                source.read_bytes()
            ).hexdigest()
            manifest.write_text(json.dumps(value), encoding="utf-8")
    with pytest.raises(lints.HistoricalCustodyError):
        gate.live_offenders()


def test_post_scan_source_change_refuses(estate, monkeypatch):
    source = estate[2]
    assert gate.live_offenders() == {}
    raw_scan = gate.offenders

    def mutate():
        result = raw_scan()
        source.write_bytes(SOURCE + b"# changed after scan\n")
        return result

    monkeypatch.setattr(gate, "offenders", mutate)
    with pytest.raises(lints.HistoricalCustodyError):
        gate.live_offenders()


def test_external_root_cannot_borrow_historical_disposition(estate, monkeypatch):
    root, _, source, _ = estate
    monkeypatch.setattr(lints, "EVALUATOR_ROOT", root / "different-checkout")
    assert gate.live_offenders() == {
        source.relative_to(root).as_posix(): ["URL_LITERAL", "HTTP_CLIENT"]
    }
