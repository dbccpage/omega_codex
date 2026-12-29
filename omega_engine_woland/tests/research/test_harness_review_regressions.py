"""Offline regression controls for review defects; no Linux or provider execution."""

import json
from types import SimpleNamespace

import pytest

from omega_engine.moscow.operads.domain.autopoiesis.research import HarnessCandidateV1
from omega_engine_operations.domain.rop.result import Ok
from omega_engine_pfp.infrastructure.adapters.harness_provider import ModelCall
from omega_engine_woland.entrypoints.research import harness_cli
from omega_engine_woland.infrastructure.research.harness_evaluator import (
    HarnessEvaluator,
    HarnessProposer,
)
from omega_engine_woland.infrastructure.research.harness_store import HarnessStore
from omega_engine_woland.infrastructure.research.harness_tasks import freeze_tasks
from omega_engine_woland.infrastructure.research.reference_harness import reference
from omega_engine_woland.tests.research.harness_fixtures import pricing_cli_args
from omega_engine_woland.tests.research.test_harness_contracts import spec as fixture_spec
from omega_engine_woland.tests.research.test_harness_execution import CODE, Runner


@pytest.mark.parametrize("status", ["INCOMPLETE", "TYPED_REFUSAL"])
def test_uncompleted_provider_results_never_become_programs_or_rewrites(tmp_path, status):
    store = HarnessStore(tmp_path)
    spec = fixture_spec()
    root = reference(spec.source)
    store.retain(root)
    task = next(t for t in freeze_tasks() if t["kind"] == "exact_type")
    content = json.dumps(
        {"protocol": "SPK-001", "diagnosis": "Check exact input types", "code": CODE}
    )
    provider = SimpleNamespace(
        call=lambda *a, **kw: ModelCall(content, status, 0, 1, 1, store.put(content.encode()))
    )
    evaluator = HarnessEvaluator(
        spec=spec,
        store=store,
        provider=provider,
        runner=Runner(),
        tasks=[task],
        repo=tmp_path,
        repetitions=1,
        turns=1,
    )
    row = evaluator.trial(root, task, "discovery", "trial", 0)
    assert not row.private_pass and store.lookup("trial/turn-0/public") is None
    content = json.dumps(
        {
            "diagnosis": "Keep the checked interfaces",
            "strategy": "repair",
            "mutation": "refused",
            "files": dict(root.files),
        }
    )
    with pytest.raises(ValueError, match="REWRITE_PROVIDER_NOT_COMPLETED"):
        HarnessProposer(provider, store).propose(
            root, occurrence="trajectory/step-0/rewrite", evidence=(), phase="discovery"
        )


@pytest.mark.parametrize("files", [[], None, "not a mapping", 42])
def test_malformed_rewrite_files_are_rejections_not_attribute_errors(tmp_path, files):
    store = HarnessStore(tmp_path)
    root = reference(fixture_spec().source)
    store.retain(root)
    content = json.dumps(
        {
            "diagnosis": "Keep the checked interfaces",
            "strategy": "repair",
            "mutation": "bad shape",
            "files": files,
        }
    )
    provider = SimpleNamespace(
        call=lambda *a, **kw: ModelCall(
            content, "PROVIDER_COMPLETED", 0, 1, 1, store.put(content.encode())
        )
    )
    with pytest.raises(ValueError, match="REWRITE_FILES"):
        HarnessProposer(provider, store).propose(
            root, occurrence="trajectory/step-0/rewrite", evidence=(), phase="discovery"
        )
    with pytest.raises(ValueError, match="CANDIDATE_FIELDS"):
        HarnessCandidateV1.from_dict({**root.to_dict(), "files": files})
    assert store.lookup("trajectory/step-0/rewrite/proposal") is None


def test_repeated_preflight_does_not_promote_a_settled_refusal(tmp_path, monkeypatch):
    store = HarnessStore(tmp_path / "campaign")
    store.record("preflight/compatibility/inner/settled", {"status": "TYPED_REFUSAL"})
    binary = tmp_path / "fixture-host"
    binary.write_bytes(b"fixture; never executed")
    roles = []

    def call(*args, role, **kwargs):
        roles.append(role)
        return ModelCall(
            "", "TYPED_REFUSAL" if role == "inner" else "PROVIDER_COMPLETED", 0, 0, 0, "0" * 64
        )

    monkeypatch.setattr(harness_cli, "require_checkers", lambda: None)
    monkeypatch.setattr(harness_cli, "prepare", lambda *a: fixture_spec())
    monkeypatch.setattr(
        harness_cli,
        "RootlessContainerRunner",
        lambda image: SimpleNamespace(preflight=lambda: {"fixture": True}),
    )
    monkeypatch.setattr(
        harness_cli, "locate_host_binary", lambda: Ok(SimpleNamespace(binary=binary))
    )
    monkeypatch.setattr(harness_cli, "HarnessProvider", lambda **kw: SimpleNamespace(call=call))
    monkeypatch.setattr(harness_cli, "replay", lambda *a: {"status": "NOT_RUN"})
    monkeypatch.setattr(harness_cli, "markdown_report", lambda value: "Fixture only")
    with pytest.raises(ValueError, match="PROVIDER_COMPATIBILITY_FAILED"):
        harness_cli.main(["preflight", "--live", "--image", "fixture", "--output", str(store.root),
                          *pricing_cli_args(tmp_path / "pricing")])
    assert roles == ["inner"]
    assert store.lookup("preflight/live") is None






@pytest.mark.parametrize(
    "mutation,error",
    [
        ("status", "CALL_RESULT_CHANGED"),
        ("content", "CALL_RESULT_CHANGED"),
        ("effort", "MODEL_CONFIGURATION_CHANGED"),
    ],
)
def test_resigned_provider_result_or_configuration_is_rejected(
    tmp_path, monkeypatch, mutation, error
):
    from omega_engine.moscow.operads.domain.autopoiesis.learning import canonical
    from omega_engine_woland.infrastructure.research.harness_replay import replay
    from omega_engine_woland.tests.research.test_harness_execution import ROOT, prepared

    store, _, candidate, _, evaluator = prepared(tmp_path)
    evaluator.evaluate(candidate, panel="selection", phase="discovery", occurrence="review")
    suffix = "/admitted" if mutation == "effort" else "/settled"
    event = next(e for e in store.events() if e["name"].endswith(suffix))
    altered = json.loads(store.get(event["object"]))
    if mutation == "effort":
        altered["body"]["output_config"]["effort"] = "high"
    elif mutation == "content":
        altered["content"] = "substituted response"
    else:
        altered["status"] = "INCOMPLETE"
    original = store.get
    monkeypatch.setattr(
        store, "get", lambda key: canonical(altered) if key == event["object"] else original(key)
    )
    with pytest.raises(ValueError, match=error):
        replay(ROOT, store)


def test_blank_diagnosis_is_not_a_rewrite(tmp_path):
    store = HarnessStore(tmp_path)
    root = reference(fixture_spec().source)
    store.retain(root)
    content = json.dumps(
        {
            "diagnosis": " " * 20,
            "strategy": "repair",
            "mutation": "blank",
            "files": dict(root.files),
        }
    )
    provider = SimpleNamespace(
        call=lambda *a, **kw: ModelCall(
            content, "PROVIDER_COMPLETED", 0, 1, 1, store.put(content.encode())
        )
    )
    with pytest.raises(ValueError, match="REWRITE_DIAGNOSIS_REQUIRED"):
        HarnessProposer(provider, store).propose(
            root, occurrence="rewrite", evidence=(), phase="discovery"
        )


def test_outer_proposal_replays_against_exact_provider_reply(tmp_path, monkeypatch):
    from omega_engine.moscow.operads.domain.autopoiesis.learning import canonical
    from omega_engine_woland.infrastructure.research.harness_replay import replay
    from omega_engine_woland.tests.research.test_harness_execution import (
        ROOT,
        pfp_reply,
        prepared,
    )

    store, _, candidate, transport, evaluator = prepared(tmp_path)
    dispatch = transport.dispatch

    def rewrite(admitted):
        raw = json.loads(dispatch(admitted))
        raw["content"][0]["text"] = pfp_reply(
            admitted,
            {
                "diagnosis": "Retain existing checked behavior",
                "strategy": "repair",
                "mutation": "reference fork",
                "files": dict(candidate.files),
            },
        )
        return canonical(raw)

    monkeypatch.setattr(transport, "dispatch", rewrite)
    HarnessProposer(evaluator.provider, store).propose(
        candidate, occurrence="rewrite", evidence=(), phase="discovery"
    )
    assert replay(ROOT, store)["fixture_calls"] == 1
    event = next(e for e in store.events() if e["name"] == "rewrite/proposal")
    altered = {**store.lookup("rewrite/proposal"), "diagnosis": "unrelated diagnosis"}
    original = store.get
    monkeypatch.setattr(
        store, "get", lambda key: canonical(altered) if key == event["object"] else original(key)
    )
    with pytest.raises(ValueError, match="PROPOSAL_REPLY_BINDING_CHANGED"):
        replay(ROOT, store)
