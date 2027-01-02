"""Public temporary-canon controls. No production migration or authority."""

from __future__ import annotations

import pytest
import yaml

from omega_engine_governance.domain.intelligence_community import (
    AgencyCode,
    IntelligenceCommunity,
)

AGENCIES = tuple(code.value for code in AgencyCode)


def mission_record(code: str, mission: str) -> dict[str, object]:
    return {
        "name": code,
        "abbr": code.upper(),
        "designation": "member",
        "tier": 2,
        "mandate": mission,
        "capabilities": [f"{code}-capability"],
        "produces": [f"{code}_artifact"],
        "clearance": "internal",
        "status": "active",
        "brief": mission,
    }


def canon():
    return {code: mission_record(code, f"Mission for {code}") for code in AGENCIES}


def write_canon(tmp_path, value):
    path = tmp_path / "canon.yaml"
    path.write_text(yaml.safe_dump(value), encoding="utf-8", newline="\n")
    return path


def test_list_of_pairs_is_not_an_agency_mapping(tmp_path):
    path = write_canon(tmp_path, {"intelligence_community": list(map(list, canon().items()))})
    with pytest.raises(ValueError, match="Malformed intelligence community YAML"):
        IntelligenceCommunity.load_canon(path)


@pytest.mark.parametrize("agencies", [None, "odni", 1, [], False])
def test_inner_container_refuses_deliberately(tmp_path, agencies):
    path = write_canon(tmp_path, {"intelligence_community": agencies})
    with pytest.raises(ValueError, match="Malformed intelligence community YAML"):
        IntelligenceCommunity.load_canon(path)


def test_exact_agency_control_and_fresh_reload(tmp_path):
    values = canon()
    path = write_canon(tmp_path, {"intelligence_community": values})
    community = IntelligenceCommunity.load_canon(path)
    assert set(community.agencies) == set(AGENCIES)
    for code in AGENCIES:
        assert community.get_definition(code) == f"Mission for {code}"
    values["cia"] = mission_record("cia", "Fresh mission")
    path.write_text(
        yaml.safe_dump({"intelligence_community": values}), encoding="utf-8", newline="\n"
    )
    assert community.get_definition("cia") == "Mission for cia"
    assert IntelligenceCommunity.load_canon(path).get_definition("cia") == "Fresh mission"


@pytest.mark.parametrize("change", ["missing", "extra", "empty", "nonstring"])
def test_existing_membership_and_definition_guards(tmp_path, change):
    values = canon()
    if change == "missing":
        del values["cia"]
    elif change == "extra":
        values["xyz"] = "Unknown mission"
    elif change == "empty":
        values["nsa"] = "  "
    else:
        values["nsa"] = 7
    with pytest.raises(ValueError):
        IntelligenceCommunity.load_canon(write_canon(tmp_path, {"intelligence_community": values}))


@pytest.mark.parametrize("root", [None, [], "canon", 7, {"other": {}}])
def test_existing_root_guard(tmp_path, root):
    with pytest.raises(ValueError, match="Malformed intelligence community YAML"):
        IntelligenceCommunity.load_canon(write_canon(tmp_path, root))


@pytest.mark.parametrize("key", ["nsa", '"n\\x73a"'])
def test_duplicate_agency_key_is_not_silently_overwritten(tmp_path, key):
    path = write_canon(tmp_path, {"intelligence_community": canon()})
    with path.open("a", encoding="utf-8", newline="\n") as stream:
        stream.write(f"  {key}: Replacement mission\n")
    with pytest.raises(ValueError, match="Duplicate canon key"):
        IntelligenceCommunity.load_canon(path)


def test_duplicate_root_canon_is_refused(tmp_path):
    body = yaml.safe_dump({"intelligence_community": canon()})
    path = tmp_path / "canon.yaml"
    path.write_text(body + body, encoding="utf-8", newline="\n")
    with pytest.raises(ValueError, match="Duplicate canon key"):
        IntelligenceCommunity.load_canon(path)


def test_missing_canon_retains_file_not_found(tmp_path):
    with pytest.raises(FileNotFoundError):
        IntelligenceCommunity.load_canon(tmp_path / "missing.yaml")


@pytest.mark.parametrize("level", ["root", "agency", "sequence"])
def test_non_string_canon_keys_refuse_before_hashing_or_model_coercion(tmp_path, level):
    if level == "root":
        body = yaml.safe_dump({1: "ignored metadata", "intelligence_community": canon()})
    elif level == "agency":
        body = yaml.safe_dump({"intelligence_community": {**canon(), 1: "Unknown mission"}})
    else:
        body = "intelligence_community:\n  ? [nsa, alias]\n  : Unknown mission\n"
    path = tmp_path / "canon.yaml"
    path.write_text(body, encoding="utf-8", newline="\n")
    with pytest.raises(ValueError, match="Canon mapping keys must be strings"):
        IntelligenceCommunity.load_canon(path)


def test_yaml_syntax_error_is_a_deliberate_canon_failure(tmp_path):
    path = tmp_path / "canon.yaml"
    path.write_text("intelligence_community: [\n", encoding="utf-8", newline="\n")
    with pytest.raises(ValueError, match="Malformed intelligence community YAML") as refused:
        IntelligenceCommunity.load_canon(path)
    assert isinstance(refused.value.__cause__, yaml.YAMLError)


@pytest.mark.parametrize("override", [False, True])
def test_yaml_merge_preserves_exact_canon_or_refuses_a_duplicate_override(tmp_path, override):
    defaults = "\n".join("  " + line for line in yaml.safe_dump(canon()).splitlines()) + "\n"
    body = "defaults: &defaults\n" + defaults + "intelligence_community:\n  <<: *defaults\n"
    if override:
        body += "  nsa: Replacement mission\n"
    path = tmp_path / "canon.yaml"
    path.write_text(body, encoding="utf-8", newline="\n")
    if override:
        with pytest.raises(ValueError, match="Duplicate canon key"):
            IntelligenceCommunity.load_canon(path)
    else:
        community = IntelligenceCommunity.load_canon(path)
        assert {code: community.get_definition(code) for code in AGENCIES} == {
            code: f"Mission for {code}" for code in AGENCIES
        }
        assert community.get_definition("nsa") == "Mission for nsa"
