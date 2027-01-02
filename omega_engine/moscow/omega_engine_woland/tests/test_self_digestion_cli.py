"""Self-digestion CLI over a fixture corpus with the provider call stubbed (no network)."""

from __future__ import annotations

import json

import pytest

from omega_engine_woland.entrypoints import self_digestion_cli as cli
from omega_engine_woland.tests.test_self_digestion import _bundle, _obs

GOOD = {"operad_id": "unverified-hand-check", "kind": "anti_pattern", "seats": ["koroviev"],
        "detector": {"role": "koroviev", "finding_regex": "unverified"}, "outcome": {"kind": "SEAT_BLOCKED"},
        "evidence": ["a" * 32 + "#0"], "description": "Unverified hand checks precede a blocked seat.",
        **{name: "text" for name in ("summary", "failed_claim", "cause", "correction", "applicability",
                                     "exceptions", "guidance")}}


@pytest.fixture
def ledger(tmp_path):
    runs = tmp_path / "runs"
    runs.mkdir()
    flagged = _obs("koroviev", findings=["Intake hand check (unverified): c4 is false"])
    _bundle(runs, "a" * 32 + "-ddc_complete-1", [flagged, _obs("bezdomny", blocked=True)])
    _bundle(runs, "b" * 32 + "-ddc_complete-2", [flagged, _obs("azazello", blocked=True)])
    _bundle(runs, "c" * 32 + "-ddc_complete-3", [_obs("koroviev", findings=["fine"]), _obs("woland")])
    pricing = tmp_path / "pricing.json"
    pricing.write_text(json.dumps({"rows": [{"id": "claude-haiku-5-5", "pricing": {
        "prompt": "0.0000001", "completion": "0.0000005"}}]}), encoding="utf-8")
    folder = tmp_path / "ledger"
    assert cli.main(["init", "--ledger", str(folder), "--runs-root", str(runs), "--pricing-snapshot",
                     str(pricing), "--max-cost-usd", "0.01", "--max-tokens", "500000"]) == 0
    return folder


def _stub(answers):
    calls = []

    def call(ledger, label, prompt, parsed):
        calls.append(label)
        answer = answers[min(len(calls) - 1, len(answers) - 1)]
        return ({"ok": True, "usage": {"prompt_tokens": 1000, "completion_tokens": 200},
                 "rated_cost_usd": "0.0002", "pfp": {"answer": answer}}, 0.1), calls
    return call, calls


def test_digest_records_every_candidate_and_stops_at_a_fixed_point(ledger, monkeypatch, capsys):
    call, calls = _stub([{"candidates": [GOOD, {**GOOD, "operad_id": "BAD"}]}, {"candidates": []}])
    monkeypatch.setattr(cli, "_call", lambda *a: call(*a)[0])
    assert cli.main(["digest", "--ledger", str(ledger)]) == 0
    report = json.loads(capsys.readouterr().out)
    # All three fixture runs share an executor, so they form one prompt family.
    assert report["admitted"] == ["unverified-hand-check"] and report["families"] == 1
    assert report["statuses"]["REJECTED"] >= 1 and report["unknown_cost_attempts"] == 0
    rows = [json.loads(line) for line in (ledger / "candidates.jsonl").read_text(encoding="utf-8").splitlines()]
    assert {row["status"] for row in rows} >= {"ADMITTED", "REJECTED"}
    assert calls == ["f00:p0", "f00:p1"]  # p1 admitted nothing: fixed point
    arms = [json.loads(line) for line in (ledger / "arms.jsonl").read_text(encoding="utf-8").splitlines()]
    assert arms[0]["notes"]["run_ids"] == ["a" * 32, "b" * 32, "c" * 32]


def test_caps_refuse_before_dispatch(ledger, monkeypatch, capsys):
    call, calls = _stub([{"candidates": []}])
    monkeypatch.setattr(cli, "_call", lambda *a: call(*a)[0])
    caps = json.loads((ledger / "caps.json").read_text(encoding="utf-8"))
    caps["max_tokens"] = 100
    (ledger / "caps.json").write_text(json.dumps(caps), encoding="utf-8")
    assert cli.main(["digest", "--ledger", str(ledger)]) == 2
    assert "CAMPAIGN_TOKEN_CAP" in capsys.readouterr().out and calls == []


def test_compile_writes_pinned_catalogue_entries_and_registry(ledger, tmp_path, monkeypatch, capsys):
    from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import parse_typed_capability

    call, _ = _stub([{"candidates": [GOOD]}, {"candidates": []}])
    monkeypatch.setattr(cli, "_call", lambda *a: call(*a)[0])
    assert cli.main(["digest", "--ledger", str(ledger)]) == 0
    root = tmp_path / "repo"
    assert cli.main(["compile", "--ledger", str(ledger), "--repo-root", str(root)]) == 0
    capsys.readouterr()
    lesson = root / cli.CATALOGUE / "lessons" / "woland-unverified-hand-check.json"
    wire = parse_typed_capability(lesson.read_bytes())
    witness = (root / wire.lesson.source.path).read_text(encoding="utf-8")
    assert wire.lesson.evidence_excerpt in witness
    registry = json.loads((root / cli.REGISTRY).read_text(encoding="utf-8"))
    assert [item["skill_id"] for item in registry["families"][cli.FAMILY]] == ["woland-unverified-hand-check"]
    assert cli.main(["compile", "--ledger", str(ledger), "--repo-root", str(root)]) == 0  # idempotent


def test_corpus_drift_refuses(ledger, tmp_path, capsys):
    _bundle(tmp_path / "runs", "d" * 32 + "-ddc_complete-4", [_obs("woland", blocked=True)])
    assert cli.main(["digest", "--ledger", str(ledger)]) == 2
    assert "CORPUS_DRIFT" in capsys.readouterr().out


def test_manifest_lists_every_file(ledger, tmp_path, capsys):
    out = tmp_path / "manifest.json"
    assert cli.main(["manifest", "--runs-root", str(tmp_path / "runs"), "--out", str(out)]) == 0
    assert json.loads(out.read_text(encoding="utf-8"))["files"][0]["sha256"]
