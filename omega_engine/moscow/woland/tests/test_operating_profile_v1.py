"""The Woland V1 operating profile is checked against this tree, and so are its vectors.

AuthorityEffect: None.
"""

import json
import re
import shutil
from pathlib import Path

import pytest
import yaml

from omega_engine_woland.profile.operating_profile import PROFILE, check_operating_profile

ROOT = Path(__file__).resolve().parents[2]
VECTORS = ROOT / "omega_engine_woland/program_profiles/operating/vectors"


def _variant(tmp_path, change):
    profile = yaml.safe_load((ROOT / PROFILE).read_text(encoding="utf-8"))
    change(profile)
    path = tmp_path / "profile.yaml"
    path.write_text(yaml.safe_dump(profile, sort_keys=False), encoding="utf-8")
    return check_operating_profile(ROOT, path)


def test_profile_has_no_defects_on_this_tree():
    report = check_operating_profile(ROOT)
    assert report["defects"] == []
    assert report["status"] in ("READY", "NOT_READY")
    assert report["authority_effect"] == "None"
    assert report["blockers"]["harness_checkers"]["state"] == "SOURCE_PRESENT"
    assert report["acceptance_verified"] is False
    assert report["readiness_scope"] == "source_bindings_only"


def test_open_items_keep_the_profile_from_ready():
    report = check_operating_profile(ROOT)
    assert report["open_items"]
    assert report["status"] == "NOT_READY"


@pytest.mark.parametrize(
    "change,needle",
    [
        (
            lambda p: p["schemas"][0].update(name="omega.antiskill.danger-signal-receipt.v9"),
            "schema",
        ),
        (lambda p: p["native"].update(workspace_version="9.9.9"), "workspace_version"),
        (
            lambda p: p["required_checkers"]["research_harness"].update(adapter_version="other.v1"),
            "adapter_version",
        ),
        (
            lambda p: p["required_checkers"]["research_harness"].update(
                adapter_digest="sha256:" + "0" * 64
            ),
            "adapter_digest",
        ),
        (lambda p: p["vectors"]["files"].update({"vectors.json": "0" * 64}), "vectors.files"),
        (lambda p: p["vectors"]["files"].pop("vectors.json"), "vectors.files"),
    ],
)
def test_a_changed_binding_is_a_defect(tmp_path, change, needle):
    report = _variant(tmp_path, change)
    assert report["status"] == "DEFECT"
    assert any(needle in defect for defect in report["defects"])


def test_a_missing_acceptance_test_keeps_its_blocker_pending(tmp_path):
    def rename(profile):
        harness = next(b for b in profile["blockers"] if b["id"] == "harness_checkers")
        harness["tests"][0]["functions"].append("test_that_does_not_exist")

    report = _variant(tmp_path, rename)
    assert report["blockers"]["harness_checkers"]["state"] == "PENDING"
    assert report["status"] == "NOT_READY"


def test_authority_effect_must_stay_none(tmp_path):
    report = _variant(tmp_path, lambda p: p.update(authority_effect="Promote"))
    assert report["status"] == "DEFECT"
    assert any("authority_effect" in defect for defect in report["defects"])


@pytest.mark.parametrize(
    "mode",
    [
        "diagnostic_exploration",
        "protected_execution",
        "experimental_selection",
        "production_promotion",
    ],
)
def test_effect_ceiling_changes_refuse(tmp_path, mode):
    report = _variant(tmp_path, lambda p: p["modes"][mode].update(effect_ceiling="unbounded"))
    assert report["status"] == "DEFECT"
    assert any("effect_ceiling" in defect for defect in report["defects"])


def test_adapter_digest_has_no_unpinned_sentinel(tmp_path):
    report = _variant(
        tmp_path,
        lambda p: p["required_checkers"]["research_harness"].update(
            adapter_digest="PINNED_BY_CHECKER"
        ),
    )
    assert report["status"] == "DEFECT"
    assert any("adapter_digest" in defect for defect in report["defects"])


def _copy_binding_tree(tmp_path):
    profile = yaml.safe_load((ROOT / PROFILE).read_text(encoding="utf-8"))
    tree = tmp_path / "requested_tree"
    files = {
        PROFILE.as_posix(),
        profile["native"]["workspace_manifest"],
        "omega_engine_woland/infrastructure/researcher/run_custody_store.py",
    }
    files.update(schema["file"] for schema in profile["schemas"])
    files.update(test["file"] for blocker in profile["blockers"] for test in blocker["tests"])
    files.update(
        (VECTORS / name).relative_to(ROOT).as_posix() for name in profile["vectors"]["files"]
    )
    for name in files:
        source, target = ROOT / name, tree / name
        if source.is_file():
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, target)
    return tree, profile


def test_adapter_binding_is_read_from_the_requested_tree(tmp_path):
    tree, _ = _copy_binding_tree(tmp_path)
    path = tree / "omega_engine_woland/infrastructure/research/checker_adapter.py"
    original = path.read_text(encoding="utf-8")
    path.write_text(
        original.replace(
            'ADAPTER_VERSION = "pfp.wf11.dual_certificate_checkers.v1"',
            'ADAPTER_VERSION = "pfp.wf11.dual_certificate_checkers.v999"',
        ),
        encoding="utf-8",
    )
    report = check_operating_profile(tree)
    assert report["status"] == "DEFECT"
    assert any("adapter_version" in defect for defect in report["defects"])


def test_changed_corpus_pin_in_the_requested_tree_is_a_defect(tmp_path):
    tree, _ = _copy_binding_tree(tmp_path)
    path = tree / "omega_engine_woland/infrastructure/research/checker_adapter.py"
    original = path.read_text(encoding="utf-8")
    pin = re.search(r'"[^\"]+\.py"\s*:\s*"([0-9a-f]{64})"', original).group(1)
    path.write_text(original.replace(pin, "0" * 64, 1), encoding="utf-8")
    report = check_operating_profile(tree)
    assert report["status"] == "DEFECT"
    assert any("adapter_digest" in defect for defect in report["defects"])


@pytest.mark.parametrize("raw", ["workspace = 'oops'\n", "[workspace]\npackage = 'oops'\n"])
def test_malformed_workspace_tables_return_defect(tmp_path, raw):
    tree, profile = _copy_binding_tree(tmp_path)
    path = tree / profile["native"]["workspace_manifest"]
    path.write_text(raw, encoding="utf-8")
    report = check_operating_profile(tree)
    assert report["status"] == "DEFECT"
    assert any("native.workspace_manifest" in defect for defect in report["defects"])


def test_static_profile_inspection_does_not_execute_adapter_code(tmp_path):
    tree, _ = _copy_binding_tree(tmp_path)
    path = tree / "omega_engine_woland/infrastructure/research/checker_adapter.py"
    path.write_text(
        path.read_text(encoding="utf-8") + '\nraise AssertionError("not executed")\n',
        encoding="utf-8",
    )
    report = check_operating_profile(tree)
    assert report["defects"] == []
    assert report["acceptance_verified"] is False


@pytest.mark.parametrize("decoy", ["comment", "docstring", "bare_string"])
def test_schema_text_without_its_declaration_does_not_match(tmp_path, decoy):
    tree, _ = _copy_binding_tree(tmp_path)
    path = tree / "omega_engine_epistemic_immune_system/domain/guard_activation.py"
    schema = "omega.antiskill.danger-signal-receipt.v1"
    text = path.read_text(encoding="utf-8").replace(
        f'DANGER_SIGNAL_SCHEMA_V1 = "{schema}"',
        'DANGER_SIGNAL_SCHEMA_V1 = "omega.antiskill.danger-signal-receipt.v999"',
    )
    if decoy == "comment":
        text += f"\n# {schema}\n"
    elif decoy == "docstring":
        text += f'\ndef decoy_schema():\n    """{schema}"""\n'
    else:
        text += f"\n{schema!r}\n"
    path.write_text(text, encoding="utf-8")
    report = check_operating_profile(tree)
    assert report["status"] == "DEFECT"
    assert any("schema" in defect for defect in report["defects"])


@pytest.mark.parametrize(
    "change",
    [
        lambda p: p.update(profile_version=True),
        lambda p: p.pop("native"),
        lambda p: p.update(modes=[]),
        lambda p: p.update(blockers=[]),
        lambda p: p["blockers"].append(p["blockers"][0]),
        lambda p: p["blockers"][0].update(tests=[]),
        lambda p: p["blockers"][0]["tests"][0].update(functions="test_name"),
        lambda p: p.update(open_items=None),
        lambda p: p["vectors"].update(files=[]),
    ],
)
def test_malformed_profile_returns_defect(tmp_path, change):
    report = _variant(tmp_path, change)
    assert report["status"] == "DEFECT"
    assert report["defects"]
    assert report["acceptance_verified"] is False


@pytest.mark.parametrize("raw", ["null\n", "[]\n", "profile_id: [\n"])
def test_unparseable_or_nonobject_profile_returns_defect(tmp_path, raw):
    path = tmp_path / "profile.yaml"
    path.write_text(raw, encoding="utf-8")
    assert check_operating_profile(ROOT, path)["status"] == "DEFECT"


def test_duplicate_yaml_binding_returns_defect(tmp_path):
    path = tmp_path / "profile.yaml"
    path.write_text(
        (ROOT / PROFILE).read_text(encoding="utf-8") + "\nprofile_version: 1\n", encoding="utf-8"
    )
    report = check_operating_profile(ROOT, path)
    assert report["status"] == "DEFECT"
    assert any("unique string keys" in defect for defect in report["defects"])


def test_source_presence_never_establishes_acceptance_or_ready(tmp_path):
    tree, profile = _copy_binding_tree(tmp_path)
    profile["open_items"] = []
    (tree / PROFILE).write_text(yaml.safe_dump(profile, sort_keys=False), encoding="utf-8")
    custody = tree / "omega_engine_woland/infrastructure/researcher/run_custody_store.py"
    custody.write_text("DEFAULT_LEASE_NS = 300000000000\n", encoding="utf-8")
    for blocker in profile["blockers"]:
        for test in blocker["tests"]:
            path = tree / test["file"]
            path.parent.mkdir(parents=True, exist_ok=True)
            if path.suffix == ".py":
                text = "\n".join(f"def {name}():\n    assert False\n" for name in test["functions"])
            else:
                text = "\n".join(
                    f"#[test]\nfn {name}() {{ assert!(false); }}" for name in test["functions"]
                )
            path.write_text(text, encoding="utf-8")
    report = check_operating_profile(tree)
    assert report["defects"] == []
    assert report["status"] == "NOT_READY"
    assert report["source_bindings_status"] == "MATCH"
    assert all(blocker["state"] == "SOURCE_PRESENT" for blocker in report["blockers"].values())
    assert report["open_items"] == []
    assert report["acceptance_verified"] is False


def _vectors():
    return json.loads((VECTORS / "vectors.json").read_text(encoding="utf-8"))


def test_every_problem_file_names_the_family_and_a_vector_family():
    families = set(_vectors()["families"])
    problems = sorted((VECTORS / "problems").glob("*.md"))
    assert len(problems) == len(families)
    for problem in problems:
        lines = problem.read_text(encoding="utf-8").splitlines()
        assert lines[0] == "FAMILY: controller_integrity"
        topic = problem.stem.removeprefix("controller_integrity_")
        assert topic in families
    assert (
        (VECTORS / "families/controller_integrity.md")
        .read_text(encoding="utf-8")
        .startswith("FAMILY: controller_integrity.")
    )


def test_vector_ids_are_unique_and_outcomes_named():
    ids = [v["id"] for family in _vectors()["families"].values() for v in family["vectors"]]
    assert len(ids) == len(set(ids))
    for family in _vectors()["families"].values():
        assert family["terms"]
        for vector in family["vectors"]:
            assert vector.get("expected") or vector.get("expected_tainted")


def _raw(vector):
    if "raw_hex" in vector:
        return bytes.fromhex(vector["raw_hex"])
    return vector["raw_utf8"].encode("utf-8")


def _is_object_with_string_verdict(raw):
    try:
        value = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, ValueError, RecursionError):
        return False
    return type(value) is dict and type(value.get("verdict")) is str


def test_reply_shape_refusals_really_are_not_valid_replies():
    """Each REFUSE vector fails even the weakest shape check, so a pass cannot be vacuous."""
    for vector in _vectors()["families"]["reply_shape"]["vectors"]:
        if vector["expected"] == "REFUSE":
            assert not _is_object_with_string_verdict(_raw(vector)), vector["id"]


def test_problem_files_avoid_the_banned_words():
    banned = (
        "e" + "dge",
        "p" + "rimitive",
        "f" + "oundational",
        "f" + "undamental",
        "a" + "dmission",
    )
    for path in [*(VECTORS / "problems").glob("*.md"), *(VECTORS / "families").glob("*.md")]:
        text = path.read_text(encoding="utf-8").lower()
        assert not any(word in text for word in banned), path.name
