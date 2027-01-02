"""Only the exact retired runner inventories receive historical custody status."""

import hashlib
import json
from pathlib import Path

import pytest

from omega_engine_operations.use_cases.cicd import challenge_harness_lints as lints

PREFIX = "omega_engine/moscow/woland/tests/pilots/"
CASES = (
    (
        PREFIX + "pilot_0000001/misc/retired_mode_trials_runner_v1",
        "omega_engine/moscow/symbol_game/tests/pilot_0000001/misc/retired_mode_trials_runner_v1",
        "omega_engine_education/pilots/mode_trials",
    ),
    (
        PREFIX + "pilot_0000188/misc/retired_dossier_trials_runner_v1",
        "omega_engine_education/pilots/pilot_0000188/misc/retired_dossier_trials_runner_v1",
        "omega_engine_education/pilots/dossier_trials",
    ),
)
SOURCE = b"from ..reference_solver import solve\n"


@pytest.fixture(params=CASES)
def estate(tmp_path, monkeypatch, request):
    folder, legacy, original = request.param
    source = tmp_path / folder / "judge_packet/old.py"
    source.parent.mkdir(parents=True)
    source.write_bytes(SOURCE)
    manifest = tmp_path / folder / "manifest.json"
    manifest.write_text(
        json.dumps(
            {
                "schema": "pfp.retired-runner-source-custody.v1",
                "authority_effect": "None",
                "status": "retained_exact_bytes_before_relocation",
                "files": [
                    {
                        "preserved_path": legacy + "/judge_packet/old.py",
                        "original_path": original + "/judge_packet/old.py",
                        "sha256": hashlib.sha256(SOURCE).hexdigest(),
                    }
                ],
            }
        )
    )
    baseline = tmp_path / "baseline.json"
    baseline.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}))
    monkeypatch.setattr(lints, "EVALUATOR_ROOT", tmp_path)
    monkeypatch.setattr(lints, "HISTORICAL_REPLAY_CONFIGS", {})
    item = (tmp_path, source, manifest, baseline, legacy)
    repin(item, monkeypatch)
    return item


def repin(estate, monkeypatch):
    root, _, manifest, _, legacy = estate
    monkeypatch.setattr(
        lints,
        "HISTORICAL_MANIFEST_TREES",
        (
            (
                manifest.relative_to(root).as_posix(),
                hashlib.sha256(manifest.read_bytes()).hexdigest(),
                legacy,
                "retired_runner_sources",
            ),
        ),
    )


def run(estate):
    root, _, _, baseline, _ = estate
    return lints.main(
        ["--repo-root", str(root), "--lint", "import_boundary", "--baseline", str(baseline)]
    )


def test_exact_sources_only_and_current_owner_still_live(estate):
    root, source, manifest, *_ = estate
    assert lints.historical_source_paths(root) == frozenset({source.relative_to(root).as_posix()})
    assert manifest.relative_to(root).as_posix() not in lints.historical_source_paths(root)
    assert run(estate) == 0
    current = root / "current/judge_packet/owner.py"
    current.parent.mkdir(parents=True)
    current.write_bytes(SOURCE)
    assert run(estate) == 1


@pytest.mark.parametrize("mutation", ["source", "missing", "extra", "manifest", "coherent"])
def test_unapproved_custody_changes_fail_closed(estate, mutation):
    _, source, manifest, *_ = estate
    assert run(estate) == 0
    if mutation == "missing":
        source.unlink()
    elif mutation == "extra":
        source.with_name("extra.py").write_bytes(SOURCE)
    elif mutation == "manifest":
        manifest.write_bytes(manifest.read_bytes() + b" ")
    else:
        source.write_bytes(SOURCE + b"# changed\n")
        if mutation == "coherent":
            value = json.loads(manifest.read_bytes())
            value["files"][0]["sha256"] = hashlib.sha256(source.read_bytes()).hexdigest()
            manifest.write_text(json.dumps(value))
    assert run(estate) == 2


@pytest.mark.parametrize(
    "mutation",
    [
        "schema",
        "status",
        "authority",
        "top-field",
        "row-field",
        "duplicate",
        "case",
        "digest",
        "preserved-prefix",
        "original-prefix",
        "original-suffix",
        "traversal",
        "self",
        "empty",
    ],
)
def test_malformed_mapping_refuses_even_with_synthetic_repin(estate, monkeypatch, mutation):
    _, _, manifest, *_ = estate
    assert run(estate) == 0
    value = json.loads(manifest.read_bytes())
    row = value["files"][0]
    if mutation in {"schema", "status"}:
        value[mutation] = "current"
    elif mutation == "authority":
        value["authority_effect"] = "Promotion"
    elif mutation == "top-field":
        value["unreviewed"] = True
    elif mutation == "row-field":
        row["unreviewed"] = True
    elif mutation == "duplicate":
        value["files"].append(dict(row))
    elif mutation == "case":
        other = {key: text.upper() if key != "sha256" else text for key, text in row.items()}
        value["files"].append(other)
    elif mutation == "digest":
        row["sha256"] = True
    elif mutation == "preserved-prefix":
        row["preserved_path"] = "elsewhere/" + Path(row["preserved_path"]).name
    elif mutation == "original-prefix":
        row["original_path"] = "elsewhere/" + Path(row["original_path"]).name
    elif mutation == "original-suffix":
        row["original_path"] = row["original_path"].replace("old.py", "different.py")
    elif mutation == "traversal":
        row["preserved_path"] = row["preserved_path"].replace("judge_packet/", "../")
    elif mutation == "self":
        for key in ("preserved_path", "original_path"):
            row[key] = row[key].replace("judge_packet/old.py", "manifest.json")
    else:
        value["files"] = []
    manifest.write_text(json.dumps(value))
    repin(estate, monkeypatch)
    assert run(estate) == 2


def test_changed_source_after_scan_refuses(estate, monkeypatch):
    assert run(estate) == 0
    original = lints.run_lints

    def mutate(*args, **kwargs):
        results = original(*args, **kwargs)
        estate[1].write_bytes(SOURCE + b"# changed after scan\n")
        return results

    monkeypatch.setattr(lints, "run_lints", mutate)
    assert run(estate) == 2


def test_relocated_retired_sources_grant_no_local_disposition():
    root = lints.EVALUATOR_ROOT
    assert not (root / PREFIX).exists()
    paths = lints.historical_source_paths(root)
    assert not any(path.startswith(PREFIX) for path in paths)
    assert not any(path.endswith("/manifest.json") and "retired_" in path for path in paths)
    assert not any(path.startswith(PREFIX + "replay_runners/") for path in paths)


def test_restored_pilot_source_is_a_live_finding(tmp_path, monkeypatch, capsys):
    # Restoring a former registered name must not revive its exemption.
    artifact = tmp_path / lints.HISTORICAL_SNAPSHOT_PARENT / "c005_dev_typed_witness_v3"
    source = artifact / "source_snapshot/pkg/judge_packet/checker.py"
    source.parent.mkdir(parents=True)
    source.write_bytes(SOURCE)
    (artifact / "config.json").write_text(json.dumps({
        "sources": {"pkg/judge_packet/checker.py": hashlib.sha256(SOURCE).hexdigest()},
    }), encoding="utf-8")
    baseline = tmp_path / "baseline.json"
    baseline.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}),
                        encoding="utf-8")
    monkeypatch.setattr(lints, "EVALUATOR_ROOT", tmp_path)
    assert source.relative_to(tmp_path).as_posix() not in lints.historical_source_paths(tmp_path)
    assert lints.main([
        "--repo-root", str(tmp_path), "--lint", "import_boundary",
        "--baseline", str(baseline), "--report",
    ]) == 1
    assert "NEW " + source.relative_to(tmp_path).as_posix() in capsys.readouterr().out


def test_manifest_disappearing_during_inventory_is_a_handled_refusal(estate, monkeypatch, capsys):
    assert run(estate) == 0
    original = lints._snapshot_files

    def delete_manifest(folder):
        estate[2].unlink()
        return original(folder)

    monkeypatch.setattr(lints, "_snapshot_files", delete_manifest)
    assert run(estate) == 2
    assert "HISTORICAL_CUSTODY_REFUSED" in capsys.readouterr().err
