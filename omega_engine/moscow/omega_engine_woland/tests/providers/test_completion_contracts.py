"""Regression invariants from the 79fd9db provider review; real native arithmetic.

HTTP peers are bounded loopback fixtures with synthetic credentials. A fixture
liability declaration is deliberately not evidence of a vendor billing cap.
"""

import ast
import json
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest

from omega_engine_operations.domain.rop.result import Err
from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.attempt import RetryClass
from omega_engine_woland.domain.providers.budget import BudgetController, GatewayPolicy, PriceTable
from omega_engine_woland.domain.providers.model_registry import ModelRegistry
from omega_engine_woland.domain.providers.types import (
    BudgetEnforcementUnavailable,
    BudgetExceeded,
    CandidateRequest,
    CandidateResponse,
    ChatMessage,
    DecodingParamsV1,
    ModelNotAllowed,
    Provider,
    ProviderConfigError,
    ProviderError,
    ReplyTooLarge,
)
from omega_engine_woland.infrastructure.providers.anthropic_messages import (
    AnthropicTransport,
    build_anthropic_body,
    parse_anthropic_response,
)
from omega_engine_woland.infrastructure.providers.budget_ledger import SqliteBudgetLedger
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.infrastructure.providers.generation_reconciler import GenerationReconciler
from omega_engine_woland.infrastructure.providers.llm_gateway import LlmGateway
from omega_engine_woland.infrastructure.providers.ollama_local import (
    OllamaNotRunning,
    require_ollama_running,
)
from omega_engine_woland.infrastructure.providers.openai_compat import (
    OpenAiCompatTransport,
    observe_openai_compat_usage,
    parse_openai_compat_response,
)
from omega_engine_woland.infrastructure.providers.rust_budget import RustBudgetRuntime
from omega_engine_woland.infrastructure.providers.wire import decode_reply

MODEL = "openai/gpt-4o-mini"
AT = "2026-10-10T12:00:00.000000Z"
ROOT = Path(__file__).resolve().parents[2]


def policy(budget, max_tokens=1):
    return GatewayPolicy(PriceTable.builtin(), budget, max_tokens, pricing_clock=lambda: AT)


def good_reply(**extra):
    return {"id": "generation-a", "model": MODEL, "choices": [{"message": {"content": "ok"}}],
            "usage": {"prompt_tokens": 1, "completion_tokens": 1}, **extra}


@pytest.fixture
def server():
    state = {"requests": [], "status": 200, "body": json.dumps(good_reply()).encode(), "delay": 0}
    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            state["requests"].append(json.loads(self.rfile.read(int(self.headers["Content-Length"]))))
            time.sleep(state["delay"])
            self.send_response(state["status"])
            self.send_header("Content-Length", str(len(state["body"])))
            self.end_headers()
            try:
                self.wfile.write(state["body"])
            except (BrokenPipeError, ConnectionResetError, OSError):
                pass
        def log_message(self, *args):
            pass
    httpd = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    thread = threading.Thread(target=httpd.serve_forever, daemon=True)
    thread.start()
    state["url"] = f"http://127.0.0.1:{httpd.server_port}"
    yield state
    httpd.shutdown()
    httpd.server_close()
    thread.join()


class LoopbackLiabilityTransport(OpenAiCompatTransport):
    """Trusted fixture contract: its local peer cannot charge a vendor account."""
    provenance = "loopback-fixture"
    def maximum_liability(self, *args):
        return 1_000


def gateway(server, budget=None, transport_class=LoopbackLiabilityTransport):
    budget = budget if budget is not None else BudgetController(10_000)
    transport = transport_class(Provider.OPENROUTER, api_key="synthetic-only", base_url=server["url"], max_tokens=2048)
    return OearsLlmGateway(ModelAllowlist.builtin(), policy(budget), transport, Provider.OPENROUTER, MODEL)


def loopback_request(user="u"):
    from omega_engine_pfp.infrastructure.task_turn import prepare_task_turn

    turn = prepare_task_turn(
        system="Exercise the local provider fixture.", user=user,
        task_id="provider-completion-fixture", attempt_id="request-1",
    )
    return CandidateRequest(system=turn.prompt.system, user=turn.prompt.user)


@pytest.mark.parametrize("value", ["false", "true", 0, 1, [], [1], None])
def test_registry_loader_does_not_coerce_policy_boolean(value):
    row = dict(provider="openrouter", model_id="small", total_parameters=1,
               open_weights=value, architecture="dense", source="synthetic")
    with pytest.raises(TypeError, match="bool"):
        ModelRegistry.from_dict([row])


@pytest.mark.parametrize("field", ["input_tokens", "output_tokens"])
@pytest.mark.parametrize("value", [-1, True, 1.5, "1", None])
def test_candidate_usage_is_exact(field, value):
    with pytest.raises(ProviderError):
        CandidateResponse("ok", "m", "p", **{field: value})


@pytest.mark.parametrize("cost", [-1, True, float("nan"), float("inf"), "0.1"])
def test_candidate_cost_is_finite_nonnegative(cost):
    with pytest.raises(ProviderError):
        CandidateResponse("ok", "m", "p", cost_usd=cost)


@pytest.mark.parametrize("payload", [{}, {"choices": []}, {"error": {}},
    {"choices": [None]}, {"choices": [{"message": {"content": 1}}]}])
def test_openai_errors_are_not_candidates(payload):
    with pytest.raises(ProviderError):
        parse_openai_compat_response(payload, provider=Provider.OPENROUTER, fallback_model=MODEL)


@pytest.mark.parametrize("served", ["gpt-4o-mini", "gpt-4o-mini-2024-07-18"])
def test_openai_model_alias_binds_documented_snapshot(served):
    requested = "gpt-4o-mini"
    payload = good_reply(model=served)
    candidate = parse_openai_compat_response(
        payload, provider=Provider.OPENAI, fallback_model=requested
    )
    observation = observe_openai_compat_usage(
        payload, provider=Provider.OPENAI, model=requested, transport="fixture"
    )
    assert candidate.model == observation.model == requested
    assert payload["model"] == served


def test_openai_model_alias_does_not_bind_unlisted_snapshot():
    requested, served = "gpt-4o-mini", "gpt-4o-mini-2099-01-01"
    payload = good_reply(model=served)
    candidate = parse_openai_compat_response(
        payload, provider=Provider.OPENAI, fallback_model=requested
    )
    assert candidate.model == served
    with pytest.raises(ProviderError, match="deployment identity unavailable"):
        observe_openai_compat_usage(
            payload, provider=Provider.OPENAI, model=requested, transport="fixture"
        )


@pytest.mark.parametrize("payload", [{}, {"type": "error", "error": {}}, {"content": []}])
def test_anthropic_errors_are_not_candidates(payload):
    with pytest.raises(ProviderError):
        parse_anthropic_response(payload)


@pytest.mark.parametrize("raw", [b'{"a":1,"a":2}', b'{"a":NaN}', b'{"a":1e999}', b'\xff'])
def test_shared_decoder_is_strict(raw):
    with pytest.raises(ProviderError):
        decode_reply(raw)


def test_anthropic_preserves_messages_and_refuses_conflicting_representation():
    request = CandidateRequest(messages=(ChatMessage("system", "rule"), ChatMessage("user", "do not discard this")))
    body = build_anthropic_body(request)
    assert body["system"] == "rule"
    assert body["messages"] == [{"role": "user", "content": "do not discard this"}]
    with pytest.raises(ProviderConfigError):
        CandidateRequest(messages=request.messages, user="x" * 65_537)


def test_decoding_mappings_are_deeply_frozen():
    schema = {"json_schema": {"schema": {"enum": ["a"]}}}
    request = CandidateRequest(user="u", decoding=DecodingParamsV1(response_format=schema))
    schema["json_schema"]["schema"]["enum"].append("b")
    assert request.decoding.response_format["json_schema"]["schema"]["enum"] == ("a",)
    with pytest.raises(TypeError):
        request.decoding.response_format["x"] = 1


@pytest.mark.parametrize("balance", [0, 1, 10_000])
def test_live_unbounded_liability_never_reaches_http(server, balance):
    gw = gateway(server, BudgetController(balance), OpenAiCompatTransport)
    result = gw.complete_result(CandidateRequest(user="u"))
    assert isinstance(result, Err) and result.error.code == "BUDGET_ENFORCEMENT_UNAVAILABLE"
    assert server["requests"] == []
    assert gw.policy.budget.spent_microusd == 0


def test_native_reservation_blocks_insufficient_balance_before_http(server):
    gw = gateway(server, BudgetController(1))
    with pytest.raises(BudgetExceeded):
        gw.complete(CandidateRequest(user="u"))
    assert server["requests"] == []


def test_admitted_output_ceiling_and_reported_cost_are_bound(server):
    server["body"] = json.dumps(good_reply(usage={"cost": 0.123, "prompt_tokens": 1, "completion_tokens": 1})).encode()
    gw = gateway(server)
    result = gw.complete_result(loopback_request())
    assert result.is_ok
    assert server["requests"][0]["max_tokens"] == 1
    assert result.value.candidate.cost_usd == 0.123
    assert result.value.admitted.receipt.cost_microusd == 1000
    assert result.value.admitted.estimated_microusd != 123_000
    with pytest.raises(ProviderError, match="exceeds admitted"):
        gw.policy.budget.settle_once("generation-a", 123_000, attempt_id=result.value.admitted.attempt_id, precharge_microusd=1000)


def test_central_facade_has_no_postdispatch_budget_path(server, tmp_path):
    from omega_engine_pfp.infrastructure.estimated_gateway import DurableRunGateway
    accounted = DurableRunGateway(gateway(server, BudgetController(1), OpenAiCompatTransport),
        accounting_path=tmp_path / "facade.sqlite3", run_id="no-liability-fixture",
        objective_sha256="a" * 64, max_calls=1)
    central = LlmGateway(model=MODEL, gateway=accounted, max_tokens=1)
    with pytest.raises(BudgetEnforcementUnavailable):
        central.complete("s", "u")
    assert server["requests"] == []


@pytest.mark.parametrize("payload", [b'{}', b'{"error":{"message":"opaque"}}', b'{"choices":[],"choices":[]}'])
def test_real_http_malformed_success_stays_pending_and_never_retries(server, payload):
    server["body"] = payload
    gw = gateway(server)
    result = gw.complete_result(loopback_request())
    assert result.is_err
    assert result.error.retry == RetryClass.TERMINAL
    assert len(server["requests"]) == 1
    assert gw.policy.budget.spent_microusd == 1000
    assert gw.policy.budget.attempt(result.error.attempt_id)["state"] == "OutcomeUnknown"


@pytest.mark.parametrize("status", [401, 429, 500])
def test_real_http_errors_are_redacted_and_do_not_fallback(server, status):
    server.update(status=status, body=b'{"error":"synthetic-secret-do-not-echo"}')
    gw = gateway(server)
    result = gw.complete_result(loopback_request())
    assert result.error.code == f"PROVIDER_HTTP_{status}"
    assert "secret" not in str(result.error.cause)
    assert len(server["requests"]) == 1
    assert gw.policy.budget.spent_microusd == 1000


@pytest.mark.parametrize("status", [200, 429])
def test_real_http_bounds_success_and_error_bodies(server, status):
    from omega_engine_governance.domain.ingress.limits import MAX_PROVIDER_REPLY_BYTES
    server.update(status=status, body=b" " * (MAX_PROVIDER_REPLY_BYTES + 2))
    with pytest.raises(ReplyTooLarge):
        gateway(server).complete(loopback_request())
    assert len(server["requests"]) == 1


def test_timeout_retains_reservation_and_ambiguous_attempt(server):
    server["delay"] = 0.15
    gw = gateway(server)
    gw.transport.timeout = 0.02
    result = gw.complete_result(loopback_request())
    assert result.error.retry == RetryClass.OUTCOME_UNKNOWN
    assert gw.policy.budget.spent_microusd == 1000
    assert gw.policy.budget.attempt(result.error.attempt_id)["state"] == "OutcomeUnknown"


def test_anthropic_real_loopback_codec(server):
    server["body"] = json.dumps({"id": "msg-a", "content": [{"type": "text", "text": "answer"}], "usage": {}}).encode()
    gw = OearsLlmGateway(ModelAllowlist.empty().allow(Provider.ANTHROPIC, "model"), None,
        AnthropicTransport(api_key="synthetic-only", base_url=server["url"]), Provider.ANTHROPIC, "model")
    request = loopback_request("retain")
    candidate, receipt = gw.complete(request)
    assert candidate.content == "answer" and receipt is None
    assert server["requests"][0]["system"] == request.system
    assert server["requests"][0]["messages"] == [{"role": "user", "content": request.user}]


@pytest.mark.parametrize("cost", [None, "bad", "NaN", "Infinity", "-0.001", True])
def test_invalid_cost_is_unresolved_and_never_debited(cost):
    budget = BudgetController(10_000)
    result = GenerationReconciler(budget).reconcile({"data": {"id": "gen-a", "total_cost": cost}})
    assert result.status == "UNRECONCILED" and result.cost_microusd is None
    assert budget.spent_microusd == 0


def test_zero_cost_is_known_and_wrong_generation_is_unresolved():
    budget = BudgetController(10_000)
    reconciler = GenerationReconciler(budget, lambda _: {"data": {"id": "gen-b", "total_cost": "0"}})
    result = reconciler.reconcile_generation("gen-a", precharge_micro_usd=0)
    assert result.status == "UNRECONCILED" and budget.spent_microusd == 0
    result = reconciler.reconcile({"data": {"id": "gen-b", "total_cost": "0"}})
    assert result.status == "RECONCILED" and result.cost_microusd == 0


def test_durable_native_settlement_is_bound_idempotent_and_atomic_after_restart(server, tmp_path):
    path = tmp_path / "budget.db"
    budget = BudgetController(10_000, ledger=SqliteBudgetLedger(path, budget_id="session-a"))
    completed = gateway(server, budget).complete_result(loopback_request()).value
    attempt_id = completed.admitted.attempt_id
    assert budget.attempt(attempt_id)["request_digest"] == completed.admitted.request_digest
    assert budget.spent_microusd == 1000
    restarted = BudgetController(10_000, ledger=SqliteBudgetLedger(path, budget_id="session-a"))
    payload = {"data": {"id": "generation-a", "total_cost": "0.0001"}}
    first = GenerationReconciler(restarted).reconcile(payload, attempt_id=attempt_id, precharge_micro_usd=1000)
    assert first.cost_microusd == 100 and first.delta_micro_usd == -900
    again = GenerationReconciler(BudgetController(10_000, ledger=SqliteBudgetLedger(path, budget_id="session-a")))
    assert again.reconcile(payload, attempt_id=attempt_id, precharge_micro_usd=1000) == first
    assert restarted.spent_microusd == 100
    assert restarted.attempt(attempt_id)["state"] == "Settled"
    with pytest.raises(ProviderError):
        again.reconcile({"data": {"id": "generation-a", "total_cost": "0.0002"}}, attempt_id=attempt_id, precharge_micro_usd=1000)
    assert restarted.spent_microusd == 100


def test_concurrent_native_reservations_respect_one_durable_limit(tmp_path):
    ledger = SqliteBudgetLedger(tmp_path / "budget.db", budget_id="shared")
    def debit(_):
        try:
            BudgetController(1000, ledger=ledger).debit_microusd(100)
            return True
        except BudgetExceeded:
            return False
    with ThreadPoolExecutor(max_workers=8) as pool:
        assert sum(pool.map(debit, range(20))) == 10
    assert BudgetController(1000, ledger=ledger).spent_microusd == 1000


def test_sqlite_balance_preserves_exact_integers_on_both_sides_of_its_integer_limit(tmp_path):
    path = tmp_path / "budget.db"
    for limit in ((1 << 63) - 1, 1 << 64):
        ledger = SqliteBudgetLedger(path, budget_id=str(limit))
        controller = BudgetController(limit, ledger=ledger)
        assert controller.debit_microusd(limit - 1) == limit - 1
        with pytest.raises(BudgetExceeded) as raised:
            controller.debit_microusd(2)
        assert raised.value.requested == limit + 1
        reopened = BudgetController(limit, ledger=SqliteBudgetLedger(path, budget_id=str(limit)))
        assert reopened.debit_microusd(1) == limit
        assert reopened.remaining_microusd == 0


def test_sqlite_ledger_releases_initializer_and_transaction_connections(tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure.providers import budget_ledger

    original_connect = budget_ledger.sqlite3.connect
    connections, closed = [], []

    class ObservedConnection(budget_ledger.sqlite3.Connection):
        def close(self):
            closed.append(self)
            super().close()

    def connect(*args, **kwargs):
        connection = original_connect(*args, factory=ObservedConnection, **kwargs)
        connections.append(connection)
        return connection

    monkeypatch.setattr(budget_ledger.sqlite3, "connect", connect)
    path = tmp_path / "run.sqlite3"
    try:
        ledger = SqliteBudgetLedger(path, budget_id="run-a")
        assert closed == connections and len(connections) == 1
        with ledger.transaction(50_000) as state:
            state["spent"] = 100
        assert closed == connections and len(connections) == 2
        with pytest.raises(RuntimeError, match="rollback"):
            with ledger.transaction(50_000):
                raise RuntimeError("rollback")
        assert closed == connections and len(connections) == 3
        renamed = path.with_name("renamed.sqlite3")
        path.rename(renamed)
        renamed.unlink()
        assert not path.exists() and not renamed.exists()
    finally:
        for connection in connections:
            connection.close()


@pytest.mark.parametrize("failure", [ModelNotAllowed("terminal"), RuntimeError("bug"), KeyboardInterrupt()])
def test_central_facade_never_retries_terminal_programming_or_cancellation(server, tmp_path, failure):
    from omega_engine_pfp.infrastructure.estimated_gateway import DurableRunGateway
    calls = []
    class Failing(LoopbackLiabilityTransport):
        def dispatch(self, admitted):
            calls.append(admitted.model)
            raise failure
    accounted = DurableRunGateway(gateway(server, transport_class=Failing),
        accounting_path=tmp_path / "facade.sqlite3", run_id="no-retry-fixture",
        objective_sha256="a" * 64, max_calls=2)
    central = LlmGateway(gateway=accounted, max_tokens=1,
        fallback_models=(MODEL, "deepseek/deepseek-v4-flash"))
    with pytest.raises(type(failure)) as captured:
        central.complete("s", "u")
    assert captured.value is failure
    assert calls == [MODEL]
    assert central.last_turn["attempted"] and central.last_turn["cost_usd"] is None


def test_configured_default_and_live_pricing_clock_are_used():
    gw = OearsLlmGateway.builtin()
    gw.default_model = "configured"
    gw.allowlist = gw.allowlist.allow(Provider.FIXTURE, "configured")
    from omega_engine_woland.domain.providers.budget import fixture_pricing_observation
    gw.policy.prices = gw.policy.prices.with_observation(fixture_pricing_observation("configured", 1, 1))
    assert gw.complete(CandidateRequest(user="u"))[0].model == "configured"
    custom = OearsLlmGateway.builtin(transport=lambda *a: b"{}")
    assert custom.policy._pricing_clock()[:10] != "2026-08-21"


@pytest.mark.parametrize("names,want", [([], "qwen:small"), (["qwen:large"], "qwen:small"), (["qwen2:small"], "qwen:small")])
def test_ollama_model_presence_is_exact(names, want):
    with pytest.raises(OllamaNotRunning):
        require_ollama_running(require_model=want, get_json=lambda *a: {"models": [{"name": n} for n in names]})


def test_domain_has_no_concrete_io_or_infrastructure_dependencies():
    for path in (ROOT / "omega_engine_woland/domain/providers").glob("*.py"):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                names = [n.name for n in node.names] if isinstance(node, ast.Import) else [node.module or ""]
                if isinstance(node, ast.ImportFrom) and node.level:
                    package = path.relative_to(ROOT).parts[:-1]
                    base = package[:len(package) - node.level + 1]
                    names = [".".join((*base, node.module or "", n.name)) for n in node.names]
                for name in names:
                    assert not any(p in name.split(".") for p in ("infrastructure", "adapters", "pathlib", "subprocess")), (path, name)
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                assert node.func.id != "open", path


@pytest.mark.parametrize("response", [None, {"success": True, "result": {}},
    {"success": True, "result": {"refusal": None, "outcome": None}},
    {"success": True, "result": {"refusal": None, "outcome": {}}},
    {"success": True, "result": {"refusal": None, "outcome": {"spent_microusd": True, "remaining_microusd": 1}}},
    {"success": True, "result": {"refusal": {"code": 1, "message": "invalid"}}}])
def test_native_adapter_refuses_missing_or_malformed_protocol(response):
    from omega_engine_operations.domain.rop.result import Ok
    class Host:
        def invoke_runtime(self, *a):
            return Ok(response)
    with pytest.raises(ProviderConfigError):
        RustBudgetRuntime(Host()).invoke("state")


def test_native_refusal_keeps_its_stable_code_without_native_details():
    from omega_engine_operations.domain.rop.result import Refusal
    class Host:
        def invoke_runtime(self, *a):
            return Err(Refusal("HOST_BINARY_NOT_FOUND", "opaque private path"))
    with pytest.raises(ProviderConfigError) as caught:
        RustBudgetRuntime(Host()).invoke("state")
    assert caught.value.code == "HOST_BINARY_NOT_FOUND"
    assert "private" not in str(caught.value)


def test_pricing_value_construction_does_not_invoke_native_or_filesystem(monkeypatch):
    from omega_engine_woland.domain.providers import budget as module
    def no_native(*args, **kwargs):
        raise AssertionError("value construction invoked the host")
    monkeypatch.setattr(module, "_native", no_native)
    table = PriceTable.builtin()
    assert table._rows[MODEL][0].observation_digest.startswith("sha256:")


def test_duplicate_generation_settlement_never_debits_twice():
    budget = BudgetController(10_000)
    payload = {"data": {"id": "generation-a", "total_cost": "0.001"}}
    GenerationReconciler(budget).reconcile(payload)
    GenerationReconciler(budget).reconcile(payload)
    assert budget.spent_microusd == 1000


def test_reply_model_must_match_admitted_deployment(server):
    server["body"] = json.dumps(good_reply(model="different-model")).encode()
    gw = gateway(server)
    result = gw.complete_result(loopback_request())
    assert result.is_err and "deployment" in str(result.error.cause)
    assert gw.policy.budget.spent_microusd == 1000


def test_anthropic_thinking_metadata_alone_is_not_a_text_completion():
    with pytest.raises(ProviderError, match="no text content"):
        parse_anthropic_response({"content": [{"type": "thinking", "thinking": "metadata"}]})


def test_allowlist_refuses_even_priced_deployment_before_http(server):
    gw = gateway(server)
    gw.allowlist = ModelAllowlist.empty()
    with pytest.raises(ModelNotAllowed):
        gw.complete(CandidateRequest(user="u"))
    assert server["requests"] == [] and gw.policy.budget.spent_microusd == 0
