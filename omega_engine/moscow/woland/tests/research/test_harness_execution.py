"""Offline orchestration doubles, adversarial receipt replay, and runtime task checks.

No generated candidate program is executed by these tests. The runner double
interprets two explicit fixture programs; live isolation needs the Linux preflight.
"""

import copy
import json
from dataclasses import replace
from pathlib import Path

import pytest

from omega_engine.moscow.operads.domain.autopoiesis.learning import canonical, digest
from omega_engine_operations.domain.rop.result import Ok
from omega_engine_pfp.infrastructure.adapters.harness_budget import HarnessBudgetLedger
from omega_engine_pfp.infrastructure.adapters.harness_provider import HarnessProvider
from omega_engine_prompt_civilization.use_cases.research_selection import decide
from omega_engine_woland.domain.providers.types import ProviderError
from omega_engine_woland.infrastructure.providers.anthropic_messages import AnthropicTransport
from omega_engine_woland.infrastructure.research.harness_evaluator import HarnessEvaluator
from omega_engine_woland.infrastructure.research.harness_protocol import prepare, source_manifest
from omega_engine_woland.infrastructure.research.harness_replay import replay
from omega_engine_woland.infrastructure.research.harness_store import HarnessStore
from omega_engine_woland.infrastructure.research.reference_harness import CONTEXT, SEARCH, reference
from omega_engine_woland.tests.research.harness_fixtures import pricing_fixture
from omega_engine_woland.tests.research.test_harness_contracts import receipt
from omega_engine_woland.tests.research.test_harness_contracts import spec as fixture_spec
from omega_engine_woland.use_cases.research.harness_campaign import HarnessCampaign

ROOT = Path(__file__).resolve().parents[3]
PRICES = pricing_fixture()
CODE = "import json,sys\nx=json.load(sys.stdin)\nprint(json.dumps({'accepted':isinstance(x['value'],int)}))\n"


def pfp_reply(admitted, answer):
    """The PFP task-turn envelope a compliant model returns for ``answer``."""
    turn = json.loads(admitted.request.user)
    keys = ("task_id", "attempt_id", "input_sha256")
    return json.dumps({**{key: turn[key] for key in keys}, "answer": answer})


class Transport(AnthropicTransport):
    provenance = "fixture"

    def __init__(self, missing_usage=False):
        super().__init__(api_key="fixture")
        self.calls = 0
        self.missing_usage = missing_usage

    def dispatch(self, admitted):
        self.calls += 1
        response = {
            "id": "fixture-" + str(self.calls),
            "model": admitted.model,
            "content": [
                {
                    "type": "text",
                    "text": pfp_reply(
                        admitted,
                        {"protocol": "SPK-001", "diagnosis": "Accept integer inputs", "code": CODE},
                    ),
                }
            ],
            "stop_reason": "end_turn",
            "usage": {"input_tokens": 100, "output_tokens": 50},
        }
        if self.missing_usage:
            del response["usage"]
        return canonical(response)


class Runner:
    image = "sha256:" + "1" * 64

    def execute(self, files, payload):
        if "search_policy.py" in files:
            # Execute only repository-owned reference bytes, never a model proposal.
            assert files["search_policy.py"] == SEARCH and files["context_policy.py"] == CONTEXT
            search, context = {}, {}
            exec(SEARCH, search)
            exec(CONTEXT, context)
            choice = search["choose"](payload)
            result = {
                "choice": choice,
                "user": context["context"](payload, choice),
                "system": files["prompt.txt"],
            }
        elif "solution.py" in files:
            assert files["solution.py"] == CODE
            result = {"accepted": isinstance(payload["value"], int)}
        else:
            assert files == {"entrypoint.py": "print('{}')\n"}
            result = {}
        return {
            "stdout": json.dumps(result),
            "returncode": 0,
            "timeout": False,
            "truncated": False,
            "image": self.image,
        }


def prepared(tmp_path):
    store = HarnessStore(tmp_path)
    spec = prepare(ROOT, store, PRICES)
    candidate = reference(spec.source)
    store.retain(candidate)
    transport = Transport()
    provider = HarnessProvider(
        spec=spec,
        store=store,
        prices=PRICES,
        transport=transport,
        clock=lambda: "2026-10-23T15:00:00.000000Z",
    )
    task = next(
        t for t in store.lookup("tasks") if t["panel"] == "selection" and t["kind"] == "exact_type"
    )
    evaluator = HarnessEvaluator(
        spec=spec,
        store=store,
        provider=provider,
        runner=Runner(),
        tasks=[task],
        repo=ROOT,
        repetitions=1,
    )
    return store, spec, candidate, transport, evaluator


def test_public_only_improvement_fails_private_and_replays(tmp_path):
    store, spec, candidate, transport, evaluator = prepared(tmp_path)
    rows = evaluator.evaluate(candidate, panel="selection", phase="discovery", occurrence="test")
    assert len(rows) == 1 and rows[0].public_pass and not rows[0].private_pass
    report = replay(ROOT, store)
    assert report["fixture_calls"] == 1 and report["independent_provider_calls"] == 0
    assert report["evaluated_trials"] == 1 and report["spent_microusd"] == rows[0].cost == 35
    evaluator.evaluate(candidate, panel="selection", phase="discovery", occurrence="test")
    assert transport.calls == 1


def test_resume_after_settlement_does_not_dispatch_again(tmp_path, monkeypatch):
    store, spec, candidate, transport, evaluator = prepared(tmp_path)
    original = store.record
    stopped = False

    def record(name, value):
        nonlocal stopped
        if name.endswith("/public") and not stopped:
            stopped = True
            raise RuntimeError("simulated process interruption")
        return original(name, value)

    monkeypatch.setattr(store, "record", record)
    with pytest.raises(RuntimeError, match="interruption"):
        evaluator.evaluate(
            candidate, panel="selection", phase="discovery", occurrence="interrupted"
        )
    assert transport.calls == 1
    rows = evaluator.evaluate(
        candidate, panel="selection", phase="discovery", occurrence="interrupted"
    )
    assert len(rows) == 1 and transport.calls == 1
    assert replay(ROOT, store)["fixture_calls"] == 1


def test_missing_usage_retains_reservation_and_halts_restart(tmp_path):
    store, spec, _, _, evaluator = prepared(tmp_path)
    transport = Transport(missing_usage=True)
    provider = HarnessProvider(
        spec=spec,
        store=store,
        prices=PRICES,
        transport=transport,
        clock=lambda: "2026-10-23T15:00:00.000000Z",
    )
    with pytest.raises(ProviderError):
        provider.call("system", "task", role="inner", phase="preflight", occurrence="missing")
    reopened = HarnessProvider(
        spec=spec,
        store=HarnessStore(tmp_path),
        prices=PRICES,
        transport=transport,
        clock=lambda: "2026-10-23T15:00:00.000000Z",
    )
    with pytest.raises(ProviderError, match="UNRECONCILED"):
        reopened.call("system", "task", role="inner", phase="preflight", occurrence="second")
    assert transport.calls == 1
    snapshot = HarnessBudgetLedger(
        tmp_path / "budget.sqlite", spec=spec, phase="preflight"
    ).snapshot()
    assert snapshot["spent"] == 1800 and not snapshot["settlements"]


def test_refresh_observation_keeps_original_budget_and_rates(tmp_path):
    store, spec, _, _, _ = prepared(tmp_path)
    updated = copy.deepcopy(PRICES)
    for row in updated.values():
        row["observed_at_utc"] = "2026-10-24T15:00:00.000000Z"
        row["stale_after_utc"] = "2026-10-25T15:00:00.000000Z"
    assert prepare(ROOT, store, updated) == spec
    assert store.lookup("pricing-refresh/" + digest(updated)) == updated
    updated[spec.inner_model]["input_microusd_per_mtok"] += 1
    with pytest.raises(ValueError, match="FROZEN_PRICING"):
        prepare(ROOT, store, updated)


@pytest.mark.parametrize(
    "field,value,error",
    [
        ("public_pass", False, "PUBLIC_VERDICT"),
        ("private_pass", True, "PRIVATE_VERDICT"),
        ("cost", 0, "TRIAL_COST"),
        ("checker", digest("foreign-checker"), "EVALUATION_BINDING"),
        ("parent", digest("foreign-parent"), "EVALUATION_BINDING"),
    ],
)
def test_resigned_false_evaluation_still_fails_independent_replay(
    tmp_path, monkeypatch, field, value, error
):
    store, spec, candidate, _, evaluator = prepared(tmp_path)
    row = evaluator.evaluate(candidate, panel="selection", phase="discovery", occurrence="tamper")[
        0
    ]
    forged = {**row.to_dict(), field: value}
    if field == "private_pass":
        forged["status"] = "HOST_ACCEPTED"
    original = store.get
    # Bypass the outer hash check deliberately: semantic replay must still reject.
    monkeypatch.setattr(
        store, "get", lambda key: canonical(forged) if key == row.receipt_id else original(key)
    )
    with pytest.raises(ValueError, match=error):
        replay(ROOT, store)


def test_frozen_source_rejects_checker_substitution(tmp_path, monkeypatch):
    store, *_ = prepared(tmp_path)
    original = source_manifest(ROOT)
    original["omega_engine_woland/infrastructure/research/harness_tasks.py"] = digest("substituted")
    monkeypatch.setattr(
        "omega_engine_woland.infrastructure.research.harness_protocol.source_manifest",
        lambda _: original,
    )
    with pytest.raises(ValueError, match="FROZEN_SOURCE"):
        replay(ROOT, store)




def test_loop_reenters_only_selected_bytes_and_resumes(tmp_path):
    store = HarnessStore(tmp_path)
    spec = fixture_spec()
    root = reference(spec.source)
    store.retain(root)
    proposals, lineages = [], []

    class Evaluator:
        def evaluate(self, candidate, *, occurrence, **kwargs):
            result = tuple(
                replace(
                    receipt(spec, candidate, "discovery", family, candidate != root),
                    occurrence=occurrence + "/" + family,
                )
                for family in ("repair", "certificate", "workflow")
            )
            for row in result:
                store.put(canonical(row.to_dict()))
            return result

    class Proposer:
        def propose(self, incumbent, **kwargs):
            proposals.append(incumbent.candidate_id)
            candidate = replace(
                incumbent, parent=incumbent.candidate_id, mutation="proposal-" + str(len(proposals))
            )
            store.retain(candidate)
            return candidate

    class Genealogy:
        def record_lineage(self, *args):
            lineages.append(args)
            return Ok(digest(args))

    loop = HarnessCampaign(
        spec=spec,
        store=store,
        evaluator=Evaluator(),
        proposer=Proposer(),
        select=decide,
        controls=lambda _: True,
        genealogy=Genealogy(),
    )
    final = loop.trajectory(root, name="trajectory", steps=2)
    assert final != root and proposals == [root.candidate_id, final.candidate_id]
    assert loop.trajectory(root, name="trajectory", steps=2) == final
    assert len(proposals) == 2 and len(lineages) == 4


def test_budget_refusal_is_not_a_rejected_rewrite(tmp_path):
    store = HarnessStore(tmp_path)
    spec = fixture_spec()
    root = reference(spec.source)

    class Proposer:
        def propose(self, *args, **kwargs):
            raise ProviderError("phase budget exhausted")

    class Evaluator:
        def evaluate(self, *args, **kwargs):
            return ()

    loop = HarnessCampaign(
        spec=spec,
        store=store,
        evaluator=Evaluator(),
        proposer=Proposer(),
        select=decide,
        controls=lambda _: True,
        genealogy=None,
    )
    with pytest.raises(ProviderError, match="budget"):
        loop.trajectory(root, name="budget-test", steps=2)
    assert store.lookup("budget-test/step-0/rejected") is None


def test_container_surface_does_not_mount_private_state_or_forward_credentials(monkeypatch):
    from omega_engine_operating_system.adapters.research_container import RootlessContainerRunner

    monkeypatch.setenv("ANTHROPIC_API_KEY", "fixture-secret-never-forward")
    runner = RootlessContainerRunner("sha256:" + "1" * 64)
    args = runner.argv("/temporary/public", "candidate")
    assert "--network=none" in args and "--read-only" in args and "--pids-limit=32" in args
    assert "--memory=256m" in args and "--cpus=1" in args and "--timeout=20" in args
    assert "ANTHROPIC_API_KEY" not in runner.env
    assert len([a for a in args if "type=bind" in a]) == 1
    for path in ("../checker.py", "/private/checker.py", "input.json"):
        with pytest.raises(ValueError, match="PATH"):
            runner.execute({"entrypoint.py": "pass", path: "pass"}, {})


def test_outer_context_keeps_root_champion_and_own_recent_attempts(tmp_path):
    from omega_engine_pfp.infrastructure.adapters.harness_provider import ModelCall
    from omega_engine_woland.domain.providers.types import CandidateRequest, DecodingParamsV1
    from omega_engine_woland.infrastructure.providers.anthropic_messages import build_anthropic_body
    from omega_engine_woland.infrastructure.research.harness_evaluator import HarnessProposer

    store = HarnessStore(tmp_path)
    spec = fixture_spec()
    root = reference(spec.source)
    child = replace(root, parent=root.candidate_id, mutation="first")
    for c in (root, child):
        store.retain(c)
    own = store.record("discovery/trajectory-0/step-0/rejected", {"reason": "control"})
    store.record("discovery/trajectory-1/step-0/rejected", {"reason": "foreign"})
    evidence = tuple(receipt(spec, child, "discovery", "t" + str(i), False) for i in range(6))

    class Provider:
        def call(self, system, user, **kwargs):
            request = json.loads(user)
            assert request["root"] == root.candidate_id
            assert request["champion"] == child.candidate_id and request["recent_attempts"] == [own]
            assert len(request["feedback"]) == 6
            body = build_anthropic_body(
                CandidateRequest(
                    system, user, decoding=DecodingParamsV1(thinking="adaptive", effort="high")
                ),
                model=spec.outer_model,
                max_tokens=3000,
            )
            assert len(json.dumps(body, ensure_ascii=False).encode()) + 1024 <= 8000
            content = json.dumps(
                {
                    "diagnosis": "Preserve the working interfaces",
                    "strategy": "conservative",
                    "mutation": "second",
                    "files": dict(child.files),
                }
            )
            return ModelCall(content, "PROVIDER_COMPLETED", 0, 1, 1, store.put(content.encode()))

    result = HarnessProposer(Provider(), store).propose(
        child,
        occurrence="discovery/trajectory-0/step-1/rewrite",
        evidence=evidence,
        phase="discovery",
    )
    assert result.parent == child.candidate_id
    files = dict(child.files)
    files["prompt.txt"] += "x" * 2000
    with pytest.raises(ValueError, match="REENTRY_CONTEXT"):
        replace(child, files=tuple(sorted(files.items())))
