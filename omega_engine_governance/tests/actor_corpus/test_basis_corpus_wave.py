"""The 4E/life-domain JSONL wave is parseable dual-use, not a census pin.

Opens the live ooutwire `_docs` files. A wave row without a countermeasure,
without a required domain, or with a duplicate uid must fail. Estate line
counts are not asserted.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_governance.domain.actor_corpus.basis_corpus_wave import (
    AUTHORITY_EFFECT,
    CONFIRMATION_BIAS_UID,
    FOUR_E_CLAIMS,
    REQUIRED_DOMAINS,
    REQUIRED_TOP_KEYS,
    WAVE_ID,
    WaveRecordError,
    assert_unique_uids,
    coverage_report,
    domain_coverage,
    four_e_claim_names,
    validate_wave_record,
)
from omega_engine_governance.infrastructure.actor_corpus.basis_corpus_wave import (
    docs_dir,
    iter_jsonl_objects,
    uid_exists,
    wave_paths,
)
from omega_engine_governance.use_cases.actor_corpus.basis_corpus_wave import (
    load_wave_records,
)


def _wave_obj(**overrides: object) -> dict:
    props = {
        "corpus_wave": WAVE_ID,
        "domain": "pedagogy",
        "name": "canary",
        "countermeasure": "delay and name the game",
        "authority_effect": AUTHORITY_EFFECT,
    }
    extra_props = overrides.pop("properties", None)
    if isinstance(extra_props, dict):
        props.update(extra_props)
    obj: dict = {
        "uid": "pedagogy:cognitive_surface:canary",
        "label": "canary",
        "properties": props,
    }
    obj.update(overrides)
    return obj


def test_language_json_decoder_rejects_a_non_object_line(tmp_path: Path) -> None:
    """json.loads of a list must not be silently accepted as a record."""
    path = tmp_path / "bad.jsonl"
    path.write_text("[1, 2]\n", encoding="utf-8")
    with pytest.raises(WaveRecordError, match="not a JSON object"):
        list(iter_jsonl_objects(path))


def test_language_json_decoder_rejects_invalid_json(tmp_path: Path) -> None:
    path = tmp_path / "bad.jsonl"
    path.write_text("{not json}\n", encoding="utf-8")
    with pytest.raises(WaveRecordError, match="not JSON"):
        list(iter_jsonl_objects(path))


def test_missing_countermeasure_is_a_schema_failure() -> None:
    obj = _wave_obj(properties={"countermeasure": ""})
    with pytest.raises(WaveRecordError, match="countermeasure"):
        validate_wave_record(obj)


def test_authority_effect_other_than_none_is_refused() -> None:
    obj = _wave_obj(properties={"authority_effect": "Certified"})
    with pytest.raises(WaveRecordError, match="authority_effect"):
        validate_wave_record(obj)


def test_unknown_domain_is_refused() -> None:
    obj = _wave_obj(properties={"domain": "not_a_domain"})
    with pytest.raises(WaveRecordError, match="domain"):
        validate_wave_record(obj)


def test_duplicate_wave_uids_fail() -> None:
    one = _wave_obj()
    with pytest.raises(WaveRecordError, match="duplicate"):
        assert_unique_uids([one, dict(one)])


def test_live_wave_files_exist_on_disk() -> None:
    """The shipped paths, not a tmp copy of invented records."""
    missing = [str(path) for path in wave_paths() if not path.is_file()]
    assert missing == []
    assert docs_dir().is_dir()


def test_live_wave_parses_and_covers_named_domains() -> None:
    records = load_wave_records(wave_paths(), read_records=iter_jsonl_objects)
    assert_unique_uids(records)
    assert records, "wave appends are missing from the live JSONL files"
    for obj in records:
        for key in REQUIRED_TOP_KEYS:
            assert key in obj
        assert obj["properties"]["corpus_wave"] == WAVE_ID
        assert obj["properties"]["authority_effect"] == AUTHORITY_EFFECT
        assert obj["properties"]["domain"] in REQUIRED_DOMAINS
    coverage = domain_coverage(records)
    missing = [domain for domain, count in coverage.items() if count < 1]
    assert missing == [], f"named domains with zero new records: {missing}"
    claims = four_e_claim_names(records)
    assert claims == FOUR_E_CLAIMS, (
        f"4E must land as four claims, not a one-line blur; got {sorted(claims)}"
    )
    report = coverage_report(records)
    assert "missing_domains: none" in report
    assert WAVE_ID in report


def test_existing_confirmation_bias_row_still_present() -> None:
    """The 12k exploit file was read, not treated as empty or rewritten away."""
    exploits = docs_dir() / "basis_cognitive_exploits.jsonl"
    assert uid_exists(exploits, CONFIRMATION_BIAS_UID)
    # One live line, decoded by json.loads, still names the bias.
    found = False
    for obj in iter_jsonl_objects(exploits):
        if obj.get("uid") == CONFIRMATION_BIAS_UID:
            assert obj["label"] == "Confirmation Bias"
            found = True
            break
    assert found


def test_wave_appends_did_not_replace_the_exploit_dump_with_only_wave_rows() -> None:
    """Spot-check: the huge file is still a mixed corpus, not a recode."""
    exploits = docs_dir() / "basis_cognitive_exploits.jsonl"
    wave = 0
    other = 0
    for obj in iter_jsonl_objects(exploits):
        props = obj.get("properties") or {}
        if isinstance(props, dict) and props.get("corpus_wave") == WAVE_ID:
            wave += 1
        else:
            other += 1
        if other > 20 and wave > 0:
            break
    assert other > 20
    assert wave >= 1
