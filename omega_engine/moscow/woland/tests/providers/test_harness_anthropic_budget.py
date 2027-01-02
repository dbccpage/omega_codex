import json
from concurrent.futures import ThreadPoolExecutor

import pytest

from omega_engine.moscow.operads.domain.autopoiesis.learning import digest
from omega_engine.moscow.operads.domain.autopoiesis.research import ExperimentSpecV1
from omega_engine_pfp.infrastructure.adapters.harness_budget import HarnessBudgetLedger
from omega_engine_pfp.infrastructure.adapters.harness_provider import HarnessProvider
from omega_engine_woland.domain.providers.budget import (
    BudgetController,
    PriceQuoteV1,
    ModelPricingObservationV1,
)
from omega_engine_woland.domain.providers.types import (
    CandidateRequest,
    DecodingParamsV1,
    Provider,
    ProviderError,
)
from omega_engine_woland.infrastructure.providers.anthropic_messages import (
    AnthropicTransport,
    build_anthropic_body,
    observe_anthropic_usage,
)
from omega_engine_woland.infrastructure.research.harness_store import HarnessStore

from omega_engine_woland.tests.research.harness_fixtures import pricing_fixture

PRICES = pricing_fixture()


def spec():
    return ExperimentSpecV1(
        "accounting-test",
        digest("source"),
        digest("checker"),
        digest("split"),
        "accounting-test",
        digest("config"),
    )


def test_direct_anthropic_liability_and_capabilities():
    transport = AnthropicTransport(api_key="fixture")
    for model, maximum, expected in (
        ("claude-haiku-5-5", 2000, 1800),
        ("claude-sonnet-5-5", 3000, 46000),
    ):
        quote = PriceQuoteV1(ModelPricingObservationV1(**PRICES[model]), 1)
        request = CandidateRequest(
            "system", "task", decoding=DecodingParamsV1(thinking="adaptive", effort="medium")
        )
        assert (
            transport.maximum_liability(Provider.ANTHROPIC, model, request, maximum, quote)
            == expected
        )
        with pytest.raises(ProviderError, match="INPUT_BOUND"):
            transport.maximum_liability(
                Provider.ANTHROPIC, model, CandidateRequest("x" * 8000, "task"), maximum, quote
            )
        with pytest.raises(ProviderError, match="SAMPLING"):
            build_anthropic_body(
                CandidateRequest("system", "task", decoding=DecodingParamsV1(temperature=0)),
                model=model,
            )


def test_missing_cache_or_boolean_usage_is_never_zero_cost():
    data = {
        "id": "msg_fixture",
        "model": "claude-haiku-5-5",
        "usage": {"input_tokens": 2, "output_tokens": 1},
    }
    assert observe_anthropic_usage(data, model=data["model"]).input_tokens == 2
    for usage in (
        {"output_tokens": 1},
        {"input_tokens": True, "output_tokens": 1},
        {"input_tokens": 1, "output_tokens": 1, "cache_read_input_tokens": 1},
    ):
        with pytest.raises(ProviderError):
            observe_anthropic_usage({**data, "usage": usage}, model=data["model"])


def test_atomic_concurrency_restart_and_phase_reservations(tmp_path):
    ledger = HarnessBudgetLedger(tmp_path / "budget.db", spec=spec(), phase="preflight")
    controller = BudgetController(40_000_000, ledger=ledger, reservation_guard=ledger.guard)
    observation = ModelPricingObservationV1(**PRICES["claude-haiku-5-5"])

    def reserve(index):
        try:
            controller.reserve(
                {
                    "attempt_id": str(index),
                    "provider": "anthropic",
                    "model": observation.model_deployment_id,
                },
                PriceQuoteV1(observation, 500_000),
            )
            return True
        except ProviderError:
            return False

    with ThreadPoolExecutor(max_workers=4) as pool:
        assert sum(pool.map(reserve, range(4))) == 2
    assert controller.spent_microusd == 1_000_000
    attempt = controller.pending_attempts()[0]["attempt_id"]
    controller.record_attempt(attempt, "Dispatched")
    controller.record_attempt(attempt, "OutcomeUnknown")
    reopened = HarnessBudgetLedger(tmp_path / "budget.db", spec=spec(), phase="discovery")
    resumed = BudgetController(40_000_000, ledger=reopened, reservation_guard=reopened.guard)
    with pytest.raises(ProviderError, match="UNRECONCILED"):
        resumed.reserve(
            {"attempt_id": "new", "model": observation.model_deployment_id},
            PriceQuoteV1(observation, 1),
        )
    assert resumed.spent_microusd == 1_000_000
    foreign = ExperimentSpecV1(
        "foreign", digest("source"), digest("checker"), digest("split"), "foreign", digest("config")
    )
    with pytest.raises(ValueError, match="ORIGINAL"):
        HarnessBudgetLedger(tmp_path / "budget.db", spec=foreign, phase="preflight")


def test_malformed_answer_still_settles_observed_usage(tmp_path):
    class FakeTransport(AnthropicTransport):
        provenance = "fixture"

        def dispatch(self, admitted):
            return json.dumps(
                {
                    "id": "msg_test",
                    "model": admitted.model,
                    "content": [{"type": "text", "text": 42}],
                    "usage": {"input_tokens": 10, "output_tokens": 5},
                }
            ).encode()

    store = HarnessStore(tmp_path)
    provider = HarnessProvider(
        spec=spec(),
        store=store,
        prices=PRICES,
        transport=FakeTransport(api_key="fixture"),
        clock=lambda: "2026-10-23T15:00:00.000000Z",
    )
    call = provider.call("system", "task", role="inner", phase="preflight", occurrence="malformed")
    assert call.status == "TYPED_REFUSAL" and call.cost == 4
    state = HarnessBudgetLedger(
        tmp_path / "budget.sqlite", spec=spec(), phase="preflight"
    ).snapshot()
    assert state["spent"] == 4 and all(a["state"] == "Settled" for a in state["attempts"].values())


def test_http_failure_with_usage_is_settled_without_success_credit(tmp_path):
    from omega_engine_woland.domain.providers.attempt import TransportFailure

    class FailedTransport(AnthropicTransport):
        provenance = "fixture"

        def dispatch(self, admitted):
            raw = json.dumps(
                {
                    "id": "msg_http_failure",
                    "model": admitted.model,
                    "content": [{"type": "text", "text": "{}"}],
                    "usage": {"input_tokens": 10, "output_tokens": 5},
                }
            ).encode()
            raise TransportFailure("PROVIDER_HTTP_500", reply_bytes=raw, http_status=500)

    store = HarnessStore(tmp_path)
    provider = HarnessProvider(
        spec=spec(),
        store=store,
        prices=PRICES,
        transport=FailedTransport(api_key="fixture"),
        clock=lambda: "2026-10-23T15:00:00.000000Z",
    )
    call = provider.call("system", "task", role="inner", phase="preflight", occurrence="http")
    assert call.status == "TYPED_REFUSAL" and call.content == "" and call.cost == 4
    assert store.lookup("http/transport-failure")["code"] == "PROVIDER_HTTP_500"
    state = HarnessBudgetLedger(
        tmp_path / "budget.sqlite", spec=spec(), phase="preflight"
    ).snapshot()
    assert state["spent"] == 4 and all(a["state"] == "Settled" for a in state["attempts"].values())


def test_phase_cap_survives_settlement_and_reopen(tmp_path):
    ledger = HarnessBudgetLedger(tmp_path / "budget.db", spec=spec(), phase="preflight")
    controller = BudgetController(40_000_000, ledger=ledger, reservation_guard=ledger.guard)
    observation = ModelPricingObservationV1(**PRICES["claude-haiku-5-5"])
    controller.reserve(
        {"attempt_id": "full", "provider": "anthropic", "model": observation.model_deployment_id},
        PriceQuoteV1(observation, 2_000_000),
    )
    controller.record_attempt("full", "Dispatched")
    controller.record_attempt("full", "CompletedPendingSettlement", generation_id="full-generation")
    controller.settle_once(
        "full-generation",
        2_000_000,
        provider="anthropic",
        attempt_id="full",
        precharge_microusd=2_000_000,
    )
    reopened = HarnessBudgetLedger(tmp_path / "budget.db", spec=spec(), phase="preflight")
    controller = BudgetController(40_000_000, ledger=reopened, reservation_guard=reopened.guard)
    with pytest.raises(ProviderError, match="PHASE"):
        controller.reserve(
            {
                "attempt_id": "overflow",
                "provider": "anthropic",
                "model": observation.model_deployment_id,
            },
            PriceQuoteV1(observation, 1),
        )
    assert controller.spent_microusd == 2_000_000
