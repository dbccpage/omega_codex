"""Model registry: parameter ceilings come from a table, never from a model id. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

import pytest

from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.budget import (
    BUILTIN_OBSERVED_AT_UTC,
    PriceTable,
    PricingObservationUnavailable,
)
from omega_engine_woland.domain.providers.model_registry import (
    OPEN_WEIGHT_CEILING_PARAMETERS,
    ModelNotRegistered,
    ModelParameterCeilingRefused,
    ModelRegistry,
    ModelSpecV1,
)
from omega_engine_woland.domain.providers.types import Provider

LLAMA_70B = "meta-llama/llama-3.3-70b-instruct"
pytestmark = pytest.mark.usefixtures("native_budget_runtime")


@pytest.mark.parametrize(
    ("provider", "model"),
    [
        (Provider.OPENROUTER, LLAMA_70B),
        (Provider.OPENROUTER, "google/gemma-3-27b-it"),
        (Provider.OPENROUTER, "qwen/qwen3-30b-a3b"),
        (Provider.NVIDIA, "meta/llama-3.3-70b-instruct"),
        (Provider.LOCAL, "qwen2.5:0.5b"),
    ],
)
def test_open_weight_models_at_or_under_the_ceiling_are_admitted(provider, model):
    spec = ModelRegistry.builtin().admit_under_ceiling(provider, model)
    assert spec.total_parameters is not None
    assert spec.total_parameters <= OPEN_WEIGHT_CEILING_PARAMETERS


@pytest.mark.parametrize(
    ("provider", "model"),
    [
        (Provider.OPENROUTER, "qwen/qwen-2.5-72b-instruct"),
        (Provider.OPENROUTER, "qwen/qwen3-235b-a22b"),
        (Provider.OPENROUTER, "mistralai/mixtral-8x22b-instruct"),
        (Provider.OPENROUTER, "meta-llama/llama-4-maverick-17b-128e-instruct"),
        (Provider.NVIDIA, "deepseek-ai/deepseek-r1"),
    ],
)
def test_models_over_the_ceiling_by_total_parameters_are_refused(provider, model):
    with pytest.raises(ModelParameterCeilingRefused) as refused:
        ModelRegistry.builtin().admit_under_ceiling(provider, model)
    assert refused.value.code == "MODEL_OVER_PARAMETER_CEILING"


@pytest.mark.parametrize(
    "model",
    ["google/gemini-2.5-flash", "openai/gpt-4o-mini", "deepseek/deepseek-v4-flash"],
)
def test_models_of_undisclosed_size_are_refused(model):
    with pytest.raises(ModelParameterCeilingRefused) as refused:
        ModelRegistry.builtin().admit_under_ceiling(Provider.OPENROUTER, model)
    assert refused.value.code == "MODEL_SIZE_UNDISCLOSED"


def test_an_unregistered_id_is_refused_even_when_its_name_looks_small():
    with pytest.raises(ModelNotRegistered):
        ModelRegistry.builtin().admit_under_ceiling(Provider.OPENROUTER, "someone/tiny-7b-instruct")


def test_the_active_parameter_count_in_an_id_does_not_admit_a_large_moe():
    spec = ModelRegistry.builtin().spec(Provider.OPENROUTER, "qwen/qwen3-235b-a22b")
    assert spec.architecture == "moe"
    assert spec.total_parameters == 235_000_000_000


def test_every_builtin_allowlisted_model_has_a_registry_row():
    registry = ModelRegistry.builtin()
    for provider, model in ModelAllowlist.builtin().iter_pairs():
        if provider is Provider.FIXTURE:
            continue
        registry.spec(provider, model)


def test_no_openrouter_allowlist_entry_is_known_to_exceed_the_ceiling():
    registry = ModelRegistry.builtin()
    allowlist = ModelAllowlist.builtin()
    for model in allowlist.models_for(Provider.OPENROUTER):
        total = registry.spec(Provider.OPENROUTER, model).total_parameters
        assert total is None or total <= OPEN_WEIGHT_CEILING_PARAMETERS, model
    assert allowlist.contains(Provider.OPENROUTER, LLAMA_70B)


def test_llama_70b_is_priced_from_its_reconciled_receipts():
    table = PriceTable.builtin()
    observation = table.observation_at(LLAMA_70B, at_utc="2026-09-27T00:00:00.000000Z")
    assert observation.input_microusd_per_mtok == 100_000
    assert observation.output_microusd_per_mtok == 320_000
    # 1,288 prompt and 1,208 completion tokens were billed $0.00051536 on 2026-09-26.
    quote = table.quote(LLAMA_70B, 1_288, 1_208, at_utc="2026-09-27T00:00:00.000000Z")
    assert quote.cost_microusd == 516
    with pytest.raises(PricingObservationUnavailable):
        table.observation_at(LLAMA_70B, at_utc=BUILTIN_OBSERVED_AT_UTC)


def test_model_spec_rejects_inconsistent_rows_and_duck_types():
    with pytest.raises(ValueError):
        ModelSpecV1(Provider.OPENROUTER, "x", None, False, "dense", "src")
    with pytest.raises(ValueError):
        ModelSpecV1(Provider.OPENROUTER, "x", 7, True, "undisclosed", "src")
    with pytest.raises(ValueError):
        ModelSpecV1(Provider.OPENROUTER, "x", True, True, "dense", "src")

    @dataclass(frozen=True)
    class Duck:
        provider: Provider = Provider.OPENROUTER
        model_id: str = "x"
        total_parameters: int = 7
        open_weights: bool = True
        architecture: str = "dense"
        source: str = "src"

    spec = ModelSpecV1(Provider.OPENROUTER, "x", 7, True, "dense", "src")
    assert spec != Duck()
    assert spec == ModelSpecV1(Provider.OPENROUTER, "x", 7, True, "dense", "src")


def test_duplicate_registry_rows_are_refused():
    row = ModelSpecV1(Provider.OPENROUTER, "x", 7, True, "dense", "src")
    with pytest.raises(ValueError):
        ModelRegistry([row, row])
