from __future__ import annotations

import hashlib
import json
from datetime import UTC, datetime
from typing import Any

import pytest
from pydantic import ValidationError

from omega_engine_governance.domain.swarm_control import bootstrap_v1 as bootstrap_module
from omega_engine_governance.domain.swarm_control.bootstrap_v1 import (
    BootstrapContractError,
    BootstrapDeviationSpecV1,
    CompensatingControlV1,
    ExternalEvidenceBindingV1,
    MissingAutomationV1,
    OperatorPolicyAdoptionReceiptV1,
    bootstrap_record_sha256,
    canonical_bootstrap_json_bytes,
    parse_bootstrap_deviation_spec_v1,
    validate_bootstrap_record_currency,
)

POLICY_BYTES = b"policy-v2.1\n"
T0_BYTES = b"T0-01 through T0-15\n"
SCHEMA_BYTES = b"bootstrap-schema-bundle-v1\n"
EVIDENCE_BYTES = b"independent-observation\n"
BASE_OID = "1" * 40
T0_IDS = tuple(f"T0-{number:02d}" for number in range(1, 16))


def _sha256(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def _deviation(**updates: Any) -> BootstrapDeviationSpecV1:
    fields: dict[str, Any] = {
        "repository": "dbccpage/anomalonpy",
        "base_oid": BASE_OID,
        "proposed_policy_sha256": _sha256(POLICY_BYTES),
        "proposed_t0_sha256": _sha256(T0_BYTES),
        "scope_paths": (
            "README.md",
            "omega_engine_governance/contracts",
        ),
        "missing_automation": (
            MissingAutomationV1(
                automation_id="OEPL-CHECK",
                description="Required Omega policy check is not automated.",
            ),
            MissingAutomationV1(
                automation_id="WORKSPACE-BROKER",
                description="Brokered repository isolation is not implemented.",
            ),
        ),
        "compensating_controls": (
            CompensatingControlV1(
                control_id="MANUAL-POLICY",
                description="A human verifies the exact policy inputs.",
                covers_automation_ids=("OEPL-CHECK",),
            ),
            CompensatingControlV1(
                control_id="SERIAL-WRITER",
                description="Exactly one temporary repository writer is designated.",
                covers_automation_ids=("WORKSPACE-BROKER",),
            ),
        ),
        "issued_at": "2026-08-01T00:00:00Z",
        "expires_at": "2026-09-01T00:00:00Z",
        "retirement_condition": "Retire after OEPL and broker isolation qualify.",
    }
    fields.update(updates)
    return BootstrapDeviationSpecV1(**fields)


def _receipt(
    deviation: BootstrapDeviationSpecV1 | None = None, **updates: Any
) -> OperatorPolicyAdoptionReceiptV1:
    deviation = deviation or _deviation()
    fields: dict[str, Any] = {
        "repository": "dbccpage/anomalonpy",
        "adopted_base_oid": BASE_OID,
        "policy_sha256": _sha256(POLICY_BYTES),
        "t0_sha256": _sha256(T0_BYTES),
        "schema_bundle_sha256": _sha256(SCHEMA_BYTES),
        "deviation_sha256": bootstrap_record_sha256(deviation),
        "external_evidence": ExternalEvidenceBindingV1(
            locator="https://evidence.example/observations/k0-b",
            sha256=_sha256(EVIDENCE_BYTES),
        ),
        "adopter": "human-policy-owner",
        "proposed_landing_operator": "serial-landing-operator",
        "adopted_t0_control_ids": T0_IDS,
        "issued_at": "2026-08-01T00:00:01Z",
        "expires_at": "2026-09-01T00:00:00Z",
        "independent_observer": "independent-observer",
    }
    fields.update(updates)
    return OperatorPolicyAdoptionReceiptV1(**fields)


def _assert_error(code: str, call: Any) -> str:
    with pytest.raises(BootstrapContractError) as caught:
        call()
    assert caught.value.code == code
    return caught.value.code


def test_bootstrap_models_are_frozen_and_forbid_extra() -> None:
    deviation = _deviation()
    with pytest.raises(ValidationError):
        deviation.repository = "other/repository"  # type: ignore[misc]
    with pytest.raises(ValidationError):
        _deviation(unplanned_field="refuse")
    with pytest.raises(ValidationError):
        MissingAutomationV1(
            automation_id="OEPL-CHECK", description="Missing.", extra="refuse"
        )


def test_canonical_json_and_digest_are_order_independent() -> None:
    deviation = _deviation()
    reversed_fields = dict(reversed(tuple(deviation.model_dump(by_alias=True).items())))
    rebuilt = BootstrapDeviationSpecV1.model_validate(reversed_fields)
    assert canonical_bootstrap_json_bytes(rebuilt) == canonical_bootstrap_json_bytes(
        deviation
    )
    assert bootstrap_record_sha256(rebuilt) == bootstrap_record_sha256(deviation)


def test_canonical_parser_rejects_duplicate_keys() -> None:
    duplicate = (
        b'{"schema":"omega.swarm.bootstrap_deviation_spec.v1",'
        b'"schema":"omega.swarm.bootstrap_deviation_spec.v1"}\n'
    )
    assert _assert_error("DUPLICATE_KEY", lambda: parse_bootstrap_deviation_spec_v1(duplicate)) == "DUPLICATE_KEY"


def test_canonical_parser_rejects_non_nfc_and_noncanonical_bytes() -> None:
    decomposed = canonical_bootstrap_json_bytes(_deviation()).replace(
        b"Retire after", "Re\u0301tire after".encode()
    )
    assert (
        _assert_error(
            "NON_NFC_STRING", lambda: parse_bootstrap_deviation_spec_v1(decomposed)
        )
        == "NON_NFC_STRING"
    )
    noncanonical = (
        json.dumps(_deviation().model_dump(by_alias=True), ensure_ascii=False).encode()
        + b"\n"
    )
    assert (
        _assert_error(
            "NON_CANONICAL_BYTES",
            lambda: parse_bootstrap_deviation_spec_v1(noncanonical),
        )
        == "NON_CANONICAL_BYTES"
    )


def test_canonical_parser_rejects_float_and_out_of_range_integer() -> None:
    schema = '"schema":"omega.swarm.bootstrap_deviation_spec.v1"'
    assert (
        _assert_error(
            "FLOAT_FORBIDDEN",
            lambda: parse_bootstrap_deviation_spec_v1(
                f'{{{schema},"value":1.0}}\n'.encode()
            ),
        )
        == "FLOAT_FORBIDDEN"
    )
    assert (
        _assert_error(
            "INTEGER_OUT_OF_RANGE",
            lambda: parse_bootstrap_deviation_spec_v1(
                f'{{{schema},"value":9007199254740992}}\n'.encode()
            ),
        )
        == "INTEGER_OUT_OF_RANGE"
    )


def test_digest_changes_when_bound_head_changes() -> None:
    original = _deviation()
    changed = _deviation(base_oid="2" * 40)
    assert bootstrap_record_sha256(original) != bootstrap_record_sha256(changed)


def test_non_none_authority_effect_is_rejected() -> None:
    with pytest.raises(ValidationError):
        _deviation(authority_effect="evidence_only")
    mutated = canonical_bootstrap_json_bytes(_deviation()).replace(
        b'"authority_effect":null', b'"authority_effect":"none"'
    )
    _assert_error("INVALID_RECORD", lambda: parse_bootstrap_deviation_spec_v1(mutated))


def test_execution_authority_true_is_rejected() -> None:
    with pytest.raises(ValidationError):
        _receipt(creates_execution_authority=True)


def test_parser_accepts_structurally_valid_expired_record() -> None:
    expired = _deviation(
        issued_at="2020-01-01T00:00:00Z", expires_at="2020-01-02T00:00:00Z"
    )
    assert (
        parse_bootstrap_deviation_spec_v1(canonical_bootstrap_json_bytes(expired))
        == expired
    )


def test_paths_are_normalized_sorted_and_unique() -> None:
    invalid_paths = (
        ("b", "a"),
        ("a", "a"),
        ("A", "a"),
        ("/absolute",),
        ("a\\b",),
        ("a/../b",),
        ("a//b",),
    )
    for paths in invalid_paths:
        with pytest.raises(ValidationError):
            _deviation(scope_paths=paths)


def test_digest_domain_separates_contract_and_version() -> None:
    deviation = _deviation()
    canonical = canonical_bootstrap_json_bytes(deviation)
    plain_digest = hashlib.sha256(canonical).hexdigest()
    wrong_version = hashlib.sha256(
        b"omega-engine/BootstrapDeviationSpecV1/v2\0" + canonical
    ).hexdigest()
    assert bootstrap_record_sha256(deviation) not in {plain_digest, wrong_version}
    assert bootstrap_record_sha256(_receipt(deviation)) != bootstrap_record_sha256(
        deviation
    )


def test_digest_changes_when_each_bound_field_changes() -> None:
    deviation = _deviation()
    baseline = bootstrap_record_sha256(deviation)
    deviation_changes = (
        _deviation(repository="dbccpage/other"),
        _deviation(base_oid="2" * 40),
        _deviation(proposed_policy_sha256="2" * 64),
        _deviation(proposed_t0_sha256="3" * 64),
        _deviation(scope_paths=("README.md",)),
        _deviation(
            missing_automation=(
                MissingAutomationV1(
                    automation_id="OEPL-CHECK", description="Changed description."
                ),
                deviation.missing_automation[1],
            )
        ),
        _deviation(
            compensating_controls=(
                CompensatingControlV1(
                    control_id="MANUAL-POLICY",
                    description="Changed control description.",
                    covers_automation_ids=("OEPL-CHECK",),
                ),
                deviation.compensating_controls[1],
            )
        ),
        _deviation(issued_at="2026-08-01T00:00:01Z"),
        _deviation(expires_at="2026-09-02T00:00:00Z"),
        _deviation(retirement_condition="A different exact retirement condition."),
    )
    assert all(bootstrap_record_sha256(item) != baseline for item in deviation_changes)

    receipt = _receipt(deviation)
    receipt_baseline = bootstrap_record_sha256(receipt)
    receipt_changes = (
        _receipt(deviation, repository="dbccpage/other"),
        _receipt(deviation, adopted_base_oid="2" * 40),
        _receipt(deviation, policy_sha256="2" * 64),
        _receipt(deviation, t0_sha256="3" * 64),
        _receipt(deviation, schema_bundle_sha256="4" * 64),
        _receipt(deviation, deviation_sha256="5" * 64),
        _receipt(
            deviation,
            external_evidence=ExternalEvidenceBindingV1(
                locator="https://evidence.example/observations/other",
                sha256=_sha256(EVIDENCE_BYTES),
            ),
        ),
        _receipt(deviation, adopter="another-adopter"),
        _receipt(deviation, proposed_landing_operator="another-landing-operator"),
        _receipt(deviation, issued_at="2026-08-01T00:00:02Z"),
        _receipt(deviation, expires_at="2026-09-02T00:00:00Z"),
        _receipt(deviation, independent_observer="another-observer"),
    )
    assert all(
        bootstrap_record_sha256(item) != receipt_baseline for item in receipt_changes
    )


def test_deviation_refuses_uncovered_missing_control() -> None:
    with pytest.raises(ValidationError):
        _deviation(compensating_controls=(_deviation().compensating_controls[0],))


def test_deviation_refuses_waiver_of_nonwaivable_control() -> None:
    with pytest.raises(ValidationError):
        CompensatingControlV1(
            control_id="MANUAL-POLICY",
            description="A human verifies the exact policy inputs.",
            covers_automation_ids=("OEPL-CHECK",),
            non_waivable=False,
        )


def test_adoption_requires_exact_t0_01_through_t0_15() -> None:
    with pytest.raises(ValidationError):
        _receipt(adopted_t0_control_ids=T0_IDS[:-1])
    with pytest.raises(ValidationError):
        _receipt(adopted_t0_control_ids=tuple(reversed(T0_IDS)))


def test_adopter_observer_and_landing_roles_are_separated() -> None:
    for updates in (
        {"independent_observer": "HUMAN-POLICY-OWNER"},
        {"proposed_landing_operator": "human-policy-owner"},
        {"independent_observer": "SERIAL-LANDING-OPERATOR"},
    ):
        with pytest.raises(ValidationError):
            _receipt(**updates)


def test_parser_rejects_utf8_bom() -> None:
    assert (
        _assert_error(
            "UTF8_BOM_FORBIDDEN",
            lambda: parse_bootstrap_deviation_spec_v1(
                b"\xef\xbb\xbf" + canonical_bootstrap_json_bytes(_deviation())
            ),
        )
        == "UTF8_BOM_FORBIDDEN"
    )


def test_parser_rejects_non_utf8() -> None:
    assert _assert_error("INVALID_UTF8", lambda: parse_bootstrap_deviation_spec_v1(b"\xff\n")) == "INVALID_UTF8"


def test_parser_rejects_trailing_noncanonical_bytes() -> None:
    canonical = canonical_bootstrap_json_bytes(_deviation())
    for suffix in (b" ", b"\n", b"garbage"):
        code = "NON_CANONICAL_BYTES" if suffix in {b" ", b"\n"} else "INVALID_JSON"
        assert (
            _assert_error(
                code,
                lambda suffix=suffix: parse_bootstrap_deviation_spec_v1(canonical + suffix),
            )
            == code
        )


def test_currency_verifier_refuses_expired_record_with_injected_clock() -> None:
    deviation = _deviation()
    validate_bootstrap_record_currency(deviation, now=datetime(2026, 8, 10, tzinfo=UTC))
    assert (
        _assert_error(
            "RECORD_EXPIRED",
            lambda: validate_bootstrap_record_currency(
                deviation, now=datetime(2026, 9, 1, tzinfo=UTC)
            ),
        )
        == "RECORD_EXPIRED"
    )


def test_golden_vector_matches_hardcoded_bytes_and_digest() -> None:
    expected_bytes = (
        b'{"authority_effect":null,"base_oid":"1111111111111111111111111111111111'
        b'111111","compensating_controls":[{"control_id":"MANUAL-POLICY","covers_'
        b'automation_ids":["OEPL-CHECK"],"description":"A human verifies the exact '
        b'policy inputs.","non_waivable":true},{"control_id":"SERIAL-WRITER","cove'
        b'rs_automation_ids":["WORKSPACE-BROKER"],"description":"Exactly one tempor'
        b'ary repository writer is designated.","non_waivable":true}],"creates_execu'
        b'tion_authority":false,"expires_at":"2026-09-01T00:00:00Z","issued_at":"2'
        b'026-08-01T00:00:00Z","maximum_repository_writers":1,"missing_automation":'
        b'[{"automation_id":"OEPL-CHECK","description":"Required Omega policy check'
        b' is not automated."},{"automation_id":"WORKSPACE-BROKER","description":"'
        b'Brokered repository isolation is not implemented."}],"proposed_policy_sha2'
        b'56":"df1adea6c39db5798af13c5da3879477437c47c579a02a415a7e535d4b7769'
        b'2f","proposed_t0_sha256":"84ea0018516720b00d3cc567589ce78403608dc8e70b14'
        b'f902f09a0bb8ba25ae","repository":"dbccpage/anomalonpy","residual_status":"'
        b'OPEN","retirement_condition":"Retire after OEPL and broker isolation quali'
        b'fy.","schema":"omega.swarm.bootstrap_deviation_spec.v1","scope_paths":["R'
        b'EADME.md","omega_engine_governance/contracts"]}\n'
    )
    expected_digest = "e75a8d12e0047a7e56f79489d7d15ff3a6496f4814e008adc11849d58d015645"
    deviation = _deviation()
    assert canonical_bootstrap_json_bytes(deviation) == expected_bytes
    assert bootstrap_record_sha256(deviation) == expected_digest


def test_record_dispatch_rejects_authority_bearing_subclass() -> None:
    class MaliciousDeviation(BootstrapDeviationSpecV1):
        authority_effect: str = "state_transition"
        creates_execution_authority: bool = True
        merge: bool = True
        effect: str = "merge"
        policy_waiver: bool = True

    legitimate = _deviation()
    malicious_fields = dict(legitimate.__dict__)
    malicious_fields.update(
        {
            "authority_effect": "state_transition",
            "creates_execution_authority": True,
            "merge": True,
            "effect": "merge",
            "policy_waiver": True,
        }
    )
    malicious = MaliciousDeviation.model_construct(**malicious_fields)
    for operation in (
        lambda: canonical_bootstrap_json_bytes(malicious),
        lambda: bootstrap_record_sha256(malicious),
        lambda: validate_bootstrap_record_currency(
            malicious, now=datetime(2026, 8, 10, tzinfo=UTC)
        ),
    ):
        assert _assert_error("UNSUPPORTED_RECORD", operation) == "UNSUPPORTED_RECORD"


def test_boolean_integer_literal_aliases_are_rejected_before_validation() -> None:
    for value in (0, 1):
        with pytest.raises(ValidationError):
            _deviation(creates_execution_authority=value)
        with pytest.raises(ValidationError):
            _receipt(creates_execution_authority=value)
    for value in (True, 1.0):
        with pytest.raises(ValidationError):
            _deviation(maximum_repository_writers=value)
    with pytest.raises(ValidationError):
        CompensatingControlV1(
            control_id="MANUAL-POLICY",
            description="A human verifies the exact policy inputs.",
            covers_automation_ids=("OEPL-CHECK",),
            non_waivable=1,
        )


def test_parser_rejects_lone_surrogates_in_keys_and_values_with_typed_error() -> None:
    schema = b'"schema":"omega.swarm.bootstrap_deviation_spec.v1"'
    for encoded in (
        b"{" + schema + b',"x":"\\ud800"}\n',
        b"{" + schema + b',"\\udfff":null}\n',
    ):
        assert (
            _assert_error(
                "NON_SCALAR_UNICODE",
                lambda encoded=encoded: parse_bootstrap_deviation_spec_v1(encoded),
            )
            == "NON_SCALAR_UNICODE"
        )


def test_valid_escaped_surrogate_pair_is_noncanonical_not_invalid_unicode() -> None:
    record = _deviation(retirement_condition="Retire after 😀 observation.")
    canonical = canonical_bootstrap_json_bytes(record)
    escaped = canonical.replace("😀".encode(), b"\\ud83d\\ude00")
    assert escaped != canonical
    assert (
        _assert_error(
            "NON_CANONICAL_BYTES",
            lambda: parse_bootstrap_deviation_spec_v1(escaped),
        )
        == "NON_CANONICAL_BYTES"
    )


def test_parser_enforces_deterministic_byte_depth_and_node_boundaries() -> None:
    canonical = canonical_bootstrap_json_bytes(_deviation())
    at_byte_limit = canonical + b" " * (
        bootstrap_module._MAX_CANONICAL_BYTES - len(canonical)
    )
    assert (
        _assert_error(
            "NON_CANONICAL_BYTES",
            lambda: parse_bootstrap_deviation_spec_v1(at_byte_limit),
        )
        == "NON_CANONICAL_BYTES"
    )
    assert (
        _assert_error(
            "INPUT_TOO_LARGE",
            lambda: parse_bootstrap_deviation_spec_v1(at_byte_limit + b" "),
        )
        == "INPUT_TOO_LARGE"
    )

    prefix = b'{"schema":"omega.swarm.bootstrap_deviation_spec.v1","x":'

    def nested(depth: int) -> bytes:
        return prefix + b"[" * depth + b"0" + b"]" * depth + b"}\n"

    assert (
        _assert_error(
            "INVALID_RECORD",
            lambda: parse_bootstrap_deviation_spec_v1(
                nested(bootstrap_module._MAX_JSON_DEPTH - 2)
            ),
        )
        == "INVALID_RECORD"
    )
    assert (
        _assert_error(
            "JSON_DEPTH_LIMIT",
            lambda: parse_bootstrap_deviation_spec_v1(
                nested(bootstrap_module._MAX_JSON_DEPTH - 1)
            ),
        )
        == "JSON_DEPTH_LIMIT"
    )
    assert (
        _assert_error(
            "JSON_DEPTH_LIMIT",
            lambda: parse_bootstrap_deviation_spec_v1(nested(1_000)),
        )
        == "JSON_DEPTH_LIMIT"
    )

    def flat_array(items: int) -> bytes:
        values = b",".join(b"0" for _ in range(items))
        return prefix + b"[" + values + b"]}\n"

    assert (
        _assert_error(
            "INVALID_RECORD",
            lambda: parse_bootstrap_deviation_spec_v1(
                flat_array(bootstrap_module._MAX_JSON_NODES - 5)
            ),
        )
        == "INVALID_RECORD"
    )
    assert (
        _assert_error(
            "JSON_NODE_LIMIT",
            lambda: parse_bootstrap_deviation_spec_v1(
                flat_array(bootstrap_module._MAX_JSON_NODES - 4)
            ),
        )
        == "JSON_NODE_LIMIT"
    )


def test_repository_requires_non_dot_owner_and_name_components() -> None:
    for repository in (
        "/repository",
        "owner/",
        "owner//repository",
        "./repository",
        "../repository",
        "owner/.",
        "owner/..",
    ):
        with pytest.raises(ValidationError):
            _deviation(repository=repository)
