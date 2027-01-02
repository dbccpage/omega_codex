"""Finite candidate evidence through the existing Woland checker port."""

from __future__ import annotations

import json
import os
from dataclasses import replace
from pathlib import Path

import pytest

from omega_engine_woland.domain.evidence import CheckerVerdict, sha256_ref


@pytest.fixture(scope="module")
def consumer():
    from omega_engine_pfp.infrastructure.level_engine.context import (
        installed_context,
    )
    from omega_engine_pfp.infrastructure.level_engine.finite_consumer import (
        FiniteLevelEngineConsumer,
    )

    vendor = os.environ.get("LEVEL_ENGINE_VENDOR")
    if not vendor:
        pytest.skip("The finite checker requires the exact read-only LEVEL_ENGINE_VENDOR")
    return FiniteLevelEngineConsumer(installed_context(vendor_root=Path(vendor)))


def _candidate(consumer, fixture="pos"):
    rows = json.loads(consumer.context.resource("payload/edge_endpoints/instance.json").read_bytes())
    row = next(row for row in rows["fixtures"] if row["id"] == fixture)
    return json.dumps(row["structure"], separators=(",", ":")).encode()


def _checker(consumer):
    from omega_engine_woland.infrastructure.level_engine_checker import (
        LevelEngineCandidateChecker,
    )

    return LevelEngineCandidateChecker(consumer, run_key="finite-check", objective="Check endpoints")


def _check(checker, raw, **overrides):
    return checker.check_candidate(**{
        "run_key": "finite-check", "objective": "Check endpoints", "candidate_id": "candidate-1",
        "candidate_bytes": raw, "carrier_context": None, **overrides,
    }).unwrap()


@pytest.mark.parametrize("fixture,verdict", [
    ("pos", CheckerVerdict.ACCEPTED), ("near_source", CheckerVerdict.REJECTED),
])
def test_actual_finite_check_retains_binding_and_research_grade(consumer, fixture, verdict):
    raw = _candidate(consumer, fixture)
    checker = _checker(consumer)
    checked = _check(checker, raw)
    assert checked.verdict is verdict
    record = json.loads(checked.checker_receipt_bytes)
    assert record["candidate_content_sha256"] == sha256_ref(raw)
    assert record["run_key"] == "finite-check"
    assert record["objective_sha256"] == sha256_ref(b"Check endpoints")
    assert record["binding"]["candidate_sha256"] == sha256_ref(raw).removeprefix("sha256:")
    assert record["binding"]["protected_pairs"] == [[0, 2]]
    for name in ("checker_sha256", "source_sha256", "fixture_set_sha256", "resource_sha256"):
        assert len(record["binding"][name]) == 64
    assert record["evidence_grade"] == "RESEARCH_FIXTURE_REPLAY"
    assert record["fixture_terminal"] == "FIXTURE_EXPECTATIONS_MATCHED"
    assert record["authority_effect"] == "None"
    # A fresh deterministic check has no model port and retains the same bytes.
    assert _check(checker, raw).checker_receipt_bytes == checked.checker_receipt_bytes


def test_retained_binding_replays_at_existing_consumer_and_rejects_transplants(consumer):
    from omega_engine_pfp.infrastructure.level_engine import (
        EvidenceRefusal,
    )
    from omega_engine_pfp.infrastructure.level_engine.finite_consumer import (
        FiniteCandidateBinding,
    )

    raw = _candidate(consumer)
    record = json.loads(_check(_checker(consumer), raw).checker_receipt_bytes)
    fields = record["binding"]
    binding = FiniteCandidateBinding(**{
        **fields, "protected_pairs": tuple(tuple(pair) for pair in fields["protected_pairs"]),
    })
    assert consumer.check("edge_endpoints", raw, binding).accepted
    for field in ("checker_sha256", "source_sha256", "fixture_set_sha256", "resource_sha256"):
        with pytest.raises(EvidenceRefusal, match="frozen checker or resource bytes differ"):
            consumer.check("edge_endpoints", raw, replace(binding, **{field: "0" * 64}))
    with pytest.raises(EvidenceRefusal) as refusal:
        consumer.check("edge_endpoints", raw + b"\n", binding)
    assert refusal.value.code == "CANDIDATE_BINDING_MISMATCH"


def test_carrier_annotations_cannot_replace_host_protected_pairs(consumer):
    structure = json.loads(_candidate(consumer))
    mutation = json.loads(consumer.context.resource("payload/edge_endpoints/mutation.json").read_bytes())
    structure["tuples"].extend(mutation["add_tuples"])
    raw = json.dumps(structure).encode()
    check = _check(_checker(consumer), raw, carrier_context={"protected_pairs": []})
    assert check.verdict is CheckerVerdict.REJECTED
    assert json.loads(check.checker_receipt_bytes)["candidate_code"] == "FAILS:protect"


@pytest.mark.parametrize("override", [{"run_key": "foreign"}, {"objective": "Different task"}])
def test_foreign_task_is_not_checked(consumer, override, monkeypatch):
    checker = _checker(consumer)
    monkeypatch.setattr(consumer, "prepare", lambda *a, **kw: pytest.fail("Foreign task reached checker"))
    check = _check(checker, _candidate(consumer), **override)
    assert check.verdict is CheckerVerdict.NOT_MEASURED
    assert "LEVEL_ENGINE_TASK_BINDING_MISMATCH" in check.reason


@pytest.mark.parametrize("raw", [b"{}", b'{"sorts":[],"sorts":[]}', b"\xff"])
def test_malformed_candidate_is_not_an_accepted_fixture_replay(consumer, raw):
    check = _check(_checker(consumer), raw)
    assert check.verdict is CheckerVerdict.NOT_MEASURED
    assert "INVALID_FINITE_CANDIDATE" in check.reason
    assert not check.checker_receipt_bytes


def test_missing_vendor_is_typed_unavailable(consumer):
    from omega_engine_pfp.infrastructure.level_engine.finite_consumer import (
        FiniteLevelEngineConsumer,
    )

    absent = FiniteLevelEngineConsumer(replace(consumer.context, vendor_root=None))
    check = _check(_checker(absent), _candidate(consumer))
    assert check.verdict is CheckerVerdict.NOT_MEASURED
    assert "PINNED_VENDOR_UNAVAILABLE" in check.reason


def test_candidate_change_is_checked_again_and_old_evidence_does_not_bind(consumer):
    checker = _checker(consumer)
    before = _check(checker, _candidate(consumer))
    bad = _candidate(consumer, "near_source")
    assert not before.binds("candidate-1", (sha256_ref(bad),))
    assert _check(checker, bad).verdict is CheckerVerdict.REJECTED


def test_a_supplied_python_checker_is_refused_not_ignored(tmp_path):
    """The Python bout that consumed a candidate checker is retired; the spine refuses one."""
    from omega_engine_pfp.infrastructure.level_engine.context import (
        installed_context,
    )
    from omega_engine_pfp.infrastructure.level_engine.finite_consumer import (
        FiniteLevelEngineConsumer,
    )
    from omega_engine_woland.runtime import build_woland_swarm
    from omega_engine_woland.use_cases.base_swarm.woland_swarm import (
        OmegaEngineWolandSwarm,
    )

    checker = _checker(FiniteLevelEngineConsumer(installed_context(vendor_root=None)))
    with pytest.raises(ValueError, match="^WOLAND_PYTHON_BOUT_RETIRED:"):
        build_woland_swarm(OmegaEngineWolandSwarm, repo_root=tmp_path, candidate_checker=checker)
