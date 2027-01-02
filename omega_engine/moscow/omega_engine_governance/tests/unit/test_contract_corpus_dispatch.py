"""Closed inventory dispatch refuses to launder parsing into enforcement."""

import hashlib
import io
from pathlib import Path

import pytest

from omega_engine_governance.contracts import contract_corpus as corpus


FILE_V1 = '''schema_version: omega.file_contract.v1
contract_id: urn:omega:test:fixture:v1.0.0
crate: omega_fixture
file: crates_rs/omega_fixture/src/lib.rs
role: utility
status: active
title: Fixture
authority_effect: none
'''


def _report(tmp_path, text, name="fixture.contract.yaml"):
    (tmp_path / name).write_text(text, encoding="utf-8")
    return corpus.validate_contract_corpus(tmp_path)


def test_valid_partial_shape_is_explicitly_not_operational_validation(tmp_path):
    report = _report(tmp_path, FILE_V1)
    assert [item.disposition for item in report.dispositions] == ["FILE_V1_STRUCTURAL_ONLY"]
    assert report.summary_dict()["errors"] == 0
    assert report.summary_dict()["operationally_validated"] == 0
    assert report.status is not corpus.CorpusValidationStatus.COMPLETE
    assert report.summary_dict()["status"] == "INCOMPLETE"


def test_git_bytes_dispatch_never_opens_its_declared_path(tmp_path, monkeypatch):
    path = tmp_path / "not-checked-out.contract.yaml"

    def forbidden_open(*args, **kwargs):
        raise AssertionError("Git-supplied contract path was opened")

    monkeypatch.setattr(Path, "open", forbidden_open)
    raw = FILE_V1.encode("utf-8")
    item = corpus.corpus_item_from_bytes(path, raw, display_root=tmp_path)
    assert item.relpath == "not-checked-out.contract.yaml"
    assert item.sha256 == hashlib.sha256(raw).hexdigest()
    assert item.parsed["contract_id"] == "urn:omega:test:fixture:v1.0.0"
    assert item.parse_error is None


def test_supplied_oversize_bytes_are_digest_scoped_before_hashing(tmp_path, monkeypatch):
    monkeypatch.setattr(corpus, "MAX_DOCUMENT_BYTES", 8)
    item = corpus.corpus_item_from_bytes(
        tmp_path / "bomb.contract.yaml", b"0123456789abcdef", display_root=tmp_path,
    )
    assert item.bytes_observed == 9
    assert item.digest_scope == "CONSUMED_PREFIX"
    assert item.sha256 == hashlib.sha256(b"012345678").hexdigest()
    assert "DOCUMENT_SIZE_REFUSED" in item.parse_error
    assert item.parsed is None


def test_supplied_document_type_is_not_implicitly_coerced(tmp_path):
    with pytest.raises(TypeError, match="EXACT_DOCUMENT_BYTES_REQUIRED"):
        corpus.corpus_item_from_bytes(tmp_path / "f.yaml", bytearray(b"schema: x"))


def test_direct_file_checker_cannot_silently_accept_an_unknown_schema(tmp_path):
    path = tmp_path / "fixture.contract.yaml"
    path.write_text("schema_version: omega.contract.v999\n", encoding="utf-8")
    item = corpus.load_corpus_item(path, display_root=tmp_path)
    assert [finding.code for finding in corpus.validate_file_contract_item(item)] == ["UNSUPPORTED_FILE_CONTRACT_SCHEMA"]


def test_reference_classification_is_orthogonal_to_operational_validation():
    # Synthetic report assembly tests the aggregation contract, not real corpus validity.
    operational = corpus.CorpusDocumentDisposition("op", "fixture", "DONE", "OPERATIONAL_CONTRACT", "OPERATIONALLY_VALIDATED", validator_id="fixture.validator.v1")
    reference = corpus.CorpusDocumentDisposition("reference", None, "DONE", "REFERENCE", "REFERENCE_CLASSIFICATION_VALIDATED")
    report = corpus.ContractValidationReport(2, 1, (), (operational, reference))
    assert report.status is corpus.CorpusValidationStatus.COMPLETE and report.summary_dict()["operationally_validated"] == 1
    assert corpus.ContractValidationReport(1, 0, (), (reference,)).status is corpus.CorpusValidationStatus.INCOMPLETE


def test_public_decision_distinguishes_incomplete_from_invalid(tmp_path, monkeypatch):
    from importlib import import_module
    api = import_module("omega_engine_governance.contracts.validate")
    incomplete = _report(tmp_path, FILE_V1)
    monkeypatch.setattr(api, "validate_contract_corpus", lambda: incomplete)
    result = api.validate_python_contract_mirror()
    assert not result.ok and result.code == "OMEGA_CONTRACTS_MIRROR_INCOMPLETE"
    (tmp_path / "fixture.contract.yaml").write_text("schema_version: unknown\n", encoding="utf-8")
    invalid = corpus.validate_contract_corpus(tmp_path)
    monkeypatch.setattr(api, "validate_contract_corpus", lambda: invalid)
    result = api.validate_python_contract_mirror()
    assert not result.ok and result.code == "OMEGA_CONTRACTS_MIRROR_INVALID"


def test_missing_file_authority_is_a_named_shape_refusal(tmp_path):
    report = _report(tmp_path, FILE_V1.replace("authority_effect: none\n", ""))
    assert [item.disposition for item in report.dispositions] == ["FILE_V1_SHAPE_REFUSED"]
    assert any(item.code == "MISSING_FIELD" and "authority_effect" in item.message for item in report.issues)
    assert report.status is not corpus.CorpusValidationStatus.COMPLETE


def test_wrong_authority_type_is_a_named_document_finding_not_an_uncaught_error(tmp_path):
    report = _report(tmp_path, FILE_V1.replace("authority_effect: none", "authority_effect: [none]"))
    assert report.dispositions[0].disposition == "FILE_V1_SHAPE_REFUSED"
    assert any(item.code == "UNKNOWN_AUTHORITY_EFFECT" for item in report.issues)


@pytest.mark.parametrize("text,expected", [
    ("schema_version: [unterminated", "MALFORMED_DOCUMENT"),
    (FILE_V1 + "authority_effect: state_transition\n", "MALFORMED_DOCUMENT"),
    ("schema_version: omega.contract.v999\n", "UNSUPPORTED_DOCUMENT_SCHEMA"),
    ("contract_id: fixture\n", "UNSUPPORTED_DOCUMENT_SCHEMA"),
    ("[]\n", "MALFORMED_DOCUMENT"),
    ("schema_version: omega.contract.v1\ncontract_id: fixture\n", "RECOGNIZED_UNVALIDATED"),
    ("schema_version: omega.contract.v2\ncontract_id: fixture\n", "RECOGNIZED_UNVALIDATED"),
])
def test_no_document_can_silently_fall_through_dispatch(tmp_path, text, expected):
    report = _report(tmp_path, text)
    assert report.total_documents == report.checked_yaml == 1
    assert [item.disposition for item in report.dispositions] == [expected]
    assert report.issues and all(item.relpath == "fixture.contract.yaml" for item in report.issues)
    assert report.status is not corpus.CorpusValidationStatus.COMPLETE and report.summary_dict()["operationally_validated"] == 0


def test_noncanonical_supported_schema_and_reference_text_get_no_contract_credit(tmp_path):
    report = _report(tmp_path, FILE_V1, "fixture copy.yaml")
    assert report.dispositions[0].disposition == "NONCANONICAL_CONTRACT_PATH"
    (tmp_path / "notes.md").write_text("PROVED AND AUTHORIZED", encoding="utf-8")
    report = corpus.validate_contract_corpus(tmp_path)
    assert {item.disposition for item in report.dispositions} == {
        "NONCANONICAL_CONTRACT_PATH", "REFERENCE_REVIEW_REQUIRED",
    }
    assert report.status is not corpus.CorpusValidationStatus.COMPLETE


def test_raw_byte_digest_is_preserved_even_when_utf8_is_refused(tmp_path):
    path = tmp_path / "fixture.contract.yaml"
    raw = b"schema_version: omega.file_contract.v1\r\n# invalid byte: \xff\r\n"
    path.write_bytes(raw)
    item = corpus.load_corpus_item(path, display_root=tmp_path)
    assert item.sha256 == hashlib.sha256(raw).hexdigest()
    assert item.parse_error and "UnicodeDecodeError" in item.parse_error
    assert corpus.validate_contract_corpus(tmp_path).dispositions[0].disposition == "MALFORMED_DOCUMENT"


def test_duplicate_keys_and_alias_expansion_are_refused_before_construction(tmp_path):
    report = _report(tmp_path, FILE_V1 + "nested: {authority: none, authority: state_transition}\n")
    assert "DUPLICATE_YAML_KEY" in report.issues[0].message
    path = tmp_path / "fixture.contract.yaml"
    path.write_text(FILE_V1 + "base: &base {value: original}\nchild: {<<: *base, value: override}\n", encoding="utf-8")
    item = corpus.load_corpus_item(path, display_root=tmp_path)
    assert item.parsed is None and "YAML_ALIAS_ANCHOR_OR_TAG_REFUSED" in item.parse_error


@pytest.mark.parametrize("schema", ["omega.contract.v1", "omega.contract.v2", "omega.file_contract.v1"])
@pytest.mark.parametrize("identity", ["", "contract_id: ''\n", "contract_id: []\n"])
def test_recognized_envelopes_need_a_typed_nonempty_identity(tmp_path, schema, identity):
    report = _report(tmp_path, f"schema_version: {schema}\n" + identity)
    assert report.dispositions[0].disposition == "CONTRACT_ENVELOPE_REFUSED"
    assert report.summary_dict()["status"] == "INVALID"
    assert report.issues[0].code == "CONTRACT_ID_MISSING"


@pytest.mark.parametrize("field", ["crate", "file", "role", "status"])
def test_partial_file_shape_requires_its_existing_typed_fields(tmp_path, field):
    text = "\n".join(line for line in FILE_V1.splitlines() if not line.startswith(field + ":"))
    report = _report(tmp_path, text)
    assert report.dispositions[0].disposition == "FILE_V1_SHAPE_REFUSED"
    assert any(item.code == "MISSING_FIELD" and field in item.message for item in report.issues)


def test_unknown_noncontract_yaml_is_review_required_not_operational_credit(tmp_path):
    report = _report(tmp_path, "notes: unclassified\n", "reference.yaml")
    assert report.dispositions[0].disposition == "REFERENCE_REVIEW_REQUIRED_NOT_VALIDATED"
    assert report.summary_dict()["status"] == "INCOMPLETE"
    assert report.summary_dict()["operationally_validated"] == 0


def test_oversize_read_stops_at_limit_plus_one_and_never_claims_a_full_digest(tmp_path, monkeypatch):
    path = tmp_path / "large.contract.yaml"
    raw = b"x" * 1024
    path.write_bytes(raw)
    monkeypatch.setattr(corpus, "MAX_DOCUMENT_BYTES", 64)
    reads = []
    class BoundedSource(io.BytesIO):
        def read(self, size=-1):
            reads.append(size)
            assert size == 65
            return super().read(size)
    original = Path.open
    monkeypatch.setattr(Path, "open", lambda self, *a, **kw: BoundedSource(raw) if self == path else original(self, *a, **kw))
    item = corpus.load_corpus_item(path, display_root=tmp_path)
    assert reads == [65] and item.bytes_observed == 65
    assert item.digest_scope == "CONSUMED_PREFIX"
    assert item.sha256 == hashlib.sha256(raw[:65]).hexdigest()
    assert "DOCUMENT_SIZE_REFUSED" in item.parse_error and "total_size_unobserved" in item.parse_error
    with pytest.raises(ValueError, match="FULL_CORPUS_DIGEST_UNAVAILABLE"):
        corpus.corpus_hash(tmp_path)


def test_parser_limits_depth_and_node_count_before_construction(tmp_path, monkeypatch):
    monkeypatch.setattr(corpus, "MAX_YAML_DEPTH", 3)
    report = _report(tmp_path, "nested: [[[[0]]]]\n")
    assert "YAML_DEPTH_REFUSED" in report.issues[0].message
    monkeypatch.setattr(corpus, "MAX_YAML_EVENTS", 3)
    report = _report(tmp_path, FILE_V1)
    assert "YAML_EVENT_LIMIT_REFUSED" in report.issues[0].message


@pytest.mark.parametrize("text", ["{}", '{"schema_version":"unknown"}'])
def test_operational_registry_requires_its_schema(tmp_path, monkeypatch, text):
    path = tmp_path / "registry.json"
    path.write_text(text, encoding="utf-8")
    item = corpus.load_corpus_item(path, display_root=tmp_path)
    monkeypatch.setattr(corpus, "iter_corpus_items", lambda root: iter((item,)))
    report = corpus.validate_contract_corpus(tmp_path)
    assert report.dispositions[0].disposition == "REGISTRY_SCHEMA_REFUSED"
    assert report.summary_dict()["status"] == "INVALID"


def test_public_corpus_root_and_default_selector_have_identical_scope():
    assert corpus.corpus_paths(corpus.CONTRACT_CORPUS_ROOT) == corpus.corpus_paths()


def test_empty_and_missing_scopes_refuse(tmp_path):
    with pytest.raises(ValueError, match="EMPTY_CORPUS_SCOPE"):
        corpus.validate_contract_corpus(tmp_path)
    with pytest.raises(ValueError, match="CORPUS_ROOT_MISSING"):
        corpus.corpus_paths(tmp_path / "absent")


def test_parsed_registry_and_duplicate_json_have_distinct_named_dispositions(tmp_path):
    path = tmp_path / "registry.json"
    path.write_text('{"schema_version":"fixture", "schema_version":"forged"}', encoding="utf-8")
    item = corpus.load_corpus_item(path, display_root=tmp_path)
    assert item.parse_error and "DUPLICATE_JSON_KEY" in item.parse_error
    path.write_text("[]", encoding="utf-8")
    item = corpus.load_corpus_item(path, display_root=tmp_path)
    assert item.parsed is None and "JSON_MAPPING_REQUIRED" in item.parse_error


def test_published_count_counts_contract_assets_not_markdown_or_registry(monkeypatch):
    from omega_engine_governance.contracts import published_corpus
    monkeypatch.setattr(published_corpus, "corpus_paths", lambda: (
        Path("one.contract.yaml"), Path("README.md"), Path("registry.json"),
    ))
    assert published_corpus.published_contract_count() == 1


def _ar010_op(validator_id=None):
    return corpus.CorpusDocumentDisposition(
        "op", "fixture", "DONE", "OPERATIONAL_CONTRACT", "OPERATIONALLY_VALIDATED", validator_id=validator_id
    )


def test_ar010_missing_validator_is_incomplete():
    report = corpus.ContractValidationReport(1, 1, (), (_ar010_op(),))
    assert report.status is corpus.CorpusValidationStatus.INCOMPLETE
    assert not hasattr(report, "ok")
    assert "ok" not in report.summary_dict()
    assert report.summary_dict()["status"] == "INCOMPLETE"


def test_ar010_complete_names_its_validator():
    report = corpus.ContractValidationReport(1, 1, (), (_ar010_op("fixture.validator.v1"),))
    assert report.status is corpus.CorpusValidationStatus.COMPLETE


@pytest.mark.parametrize("blank", ["", "   "])
def test_ar010_blank_validator_is_incomplete(blank):
    assert corpus.ContractValidationReport(1, 1, (), (_ar010_op(blank),)).status is corpus.CorpusValidationStatus.INCOMPLETE


def test_ar010_error_is_invalid_even_with_validator():
    issue = corpus.ContractValidationIssue("op", "error", "ERROR", "fixture")
    assert corpus.ContractValidationReport(1, 1, (issue,), (_ar010_op("validator"),)).status is corpus.CorpusValidationStatus.INVALID


def test_ar010_live_corpus_is_not_complete():
    report = corpus.validate_contract_corpus()
    assert report.summary_dict()["operationally_validated"] == 0
    assert report.status is not corpus.CorpusValidationStatus.COMPLETE
