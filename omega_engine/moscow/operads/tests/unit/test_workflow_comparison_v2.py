"""Native comparison, batch custody, and revised budget ceilings."""
import json
from pathlib import Path
import pytest
from omega_engine.moscow.operads.contracts.workflow_comparison_v2 import WorkflowComparisonRequestV2
from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.budget import BudgetController, GatewayPolicy, PriceTable
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.infrastructure.providers.openai_compat import fixture_openai_compat_payload
from omega_engine_woland.infrastructure.workflow_comparison import compare_workflow
from omega_engine_woland.infrastructure.workflow_comparison_v2 import validate_batch
from omega_engine_woland.infrastructure.workflow_comparison_replay_v2 import replay_comparison_v2
from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import canonical_bytes, digest_bytes

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "pyproject.toml").is_file())
MODEL = "openai/gpt-4o-mini"


class BatchFixtureTransport:
    provenance = "fixture"
    def __init__(self, malformed=False):
        self.requests = []
        self.malformed = malformed
    def maximum_liability(self, provider, model, request, limit, quote):
        return 160768
    def dispatch(self, admitted):
        self.requests.append(admitted)
        cases = json.loads(admitted.request.user)["cases"]
        value = fixture_openai_compat_payload(admitted.request, provider=admitted.provider, model=admitted.model)
        value["id"] = f"gen-fixture-{len(self.requests)}"
        value["choices"][0]["message"]["content"] = json.dumps({} if self.malformed else {c["case_id"]: [] for c in cases})
        return json.dumps(value).encode()


def run(tmp_path, *, malformed=False, **limits):
    request = WorkflowComparisonRequestV2(run_id="batch-test", profile="live", model=MODEL, **limits)
    transport = BatchFixtureTransport(malformed)
    gateway = OearsLlmGateway(ModelAllowlist.builtin(), GatewayPolicy(PriceTable.builtin(),
        BudgetController(request.max_cost_microusd), min(16384, request.max_output_tokens)), transport)
    return compare_workflow(request, repo_root=ROOT, output_directory=tmp_path / "run", gateway=gateway), transport


def test_fifty_frozen_cases_direct_native_and_expected_match(tmp_path):
    report = compare_workflow(WorkflowComparisonRequestV2(run_id="deterministic-test"),
        repo_root=ROOT, output_directory=tmp_path / "deterministic")
    assert report["status"] == "COMPLETED", report.get("stop_code")
    assert report["completed_pairs"] == report["agreements"] == 50
    for row in report["cases"]:
        assert row["direct"] == row["composed"]["output"], row["case_id"]
        assert row["direct_score"]["exact"], (row["case_id"], row["direct_score"])


def test_fifty_pairs_use_seventy_five_attempts_and_reserve_full_liability(tmp_path):
    report, transport = run(tmp_path)
    assert report["status"] == "COMPLETED", report.get("stop_code")
    assert report["completed_pairs"] == report["agreements"] == 50
    assert report["calls_attempted"] == len(transport.requests) == 75
    assert report["routes"]["direct"]["false_negative"] > 0
    assert report["budget"]["spent_microusd"] == 75 * 160768 < 25_000_000
    assert len(report["budget"]["pending_attempts"]) == 75
    assert all(len(json.loads(a.request.user)["cases"]) == 2 for a in transport.requests)
    assert all(a.max_output_tokens == 16384 and not a.request.decoding.allow_fallbacks for a in transport.requests)


def test_partial_batch_retains_two_incomplete_pairs_and_never_retries(tmp_path):
    report, transport = run(tmp_path, max_calls=2)
    assert report["status"] == "INCOMPLETE" and report["stop_code"] == "CALL_BUDGET_EXHAUSTED"
    assert len(transport.requests) == 2 and len(report["cases"]) == 2
    assert report["completed_pairs"] == 0 and len(report["unattempted_cases"]) == 48
    assert all(row["direct"] and row["composed_failure"] for row in report["cases"])


def test_money_refused_before_send(tmp_path):
    report, transport = run(tmp_path, max_cost_microusd=160767)
    assert not transport.requests and report["status"] == "INCOMPLETE"
    assert report["budget"]["spent_microusd"] == 0


def test_missing_batch_id_invalidates_batch_and_retains_raw_replies(tmp_path):
    report, transport = run(tmp_path, malformed=True, max_cases=2)
    assert report["status"] == "INCOMPLETE" and report["completed_pairs"] == 0
    assert len(transport.requests) == 3
    assert all(row["status"] == "INVALID_OUTPUT" and row["raw_reply_base64"] for row in report["calls"])


def test_batch_cannot_transplant_paths_or_case_ids():
    docs = {"cases": [{"case_id": "a", "paper": {"a.md": "text"}}]}
    with pytest.raises(ValueError, match="IDENTITIES"):
        validate_batch({"b": []}, docs)
    hit = dict(gate="G3-hype", severity="WARN", path="b.md", line=1, message="test")
    with pytest.raises(ValueError, match="PATH"):
        validate_batch({"a": [hit]}, docs)


@pytest.mark.parametrize("profile", ["deterministic", "live"])
def test_offline_replay_binds_retained_responses_and_scores(tmp_path, profile):
    if profile == "live":
        report, _ = run(tmp_path, max_cases=2)
    else:
        report = compare_workflow(WorkflowComparisonRequestV2(run_id="replay-test", max_cases=2),
            repo_root=ROOT, output_directory=tmp_path/"run")
    directory = tmp_path/"run"
    replay = replay_comparison_v2(directory, repo_root=ROOT, expected_receipt_digest=report["receipt_digest"])
    assert replay["status"] == "REPLAYED" and replay["cases"] == 2
    report["routes"]["direct"]["true_positive"] = 999
    report.pop("receipt_digest")
    report["receipt_digest"] = digest_bytes(canonical_bytes(report))
    (directory/"report.json").write_bytes(canonical_bytes(report))
    with pytest.raises(ValueError, match="SUMMARY"):
        replay_comparison_v2(directory, repo_root=ROOT, expected_receipt_digest=report["receipt_digest"])


@pytest.mark.parametrize("field,value", [("max_cases", 51), ("max_calls", 121),
    ("max_cost_microusd", 25000001), ("max_output_tokens", 100001), ("max_calls", True), ("batch_size", 3)])
def test_new_limits_cannot_be_widened(field, value):
    with pytest.raises(ValueError):
        WorkflowComparisonRequestV2(run_id="bad", **{field: value})
