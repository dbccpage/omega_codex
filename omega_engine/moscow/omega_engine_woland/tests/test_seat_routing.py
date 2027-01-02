"""Seat routing domain and loader: config invariants and budget admission. No live calls."""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_pfp.infrastructure.seat_transport.routing import (
    BudgetPolicy,
    RouteLeg,
    RoutingTable,
    SeatRoute,
    admit_spend,
    validate_table,
)
from omega_engine_woland.infrastructure.seat_routing_loader import (
    DEFAULT_CONFIG_PATH,
    load_routing,
    parse_routing,
)


def _leg(router: str, model: str, price_in: str = "1", price_out: str = "1") -> RouteLeg:
    return RouteLeg(router, model, Fraction(price_in), Fraction(price_out))


def _table(per_bout: int = 1_000_000, per_day: int = 10_000_000) -> RoutingTable:
    legs = (_leg("openrouter", "a/x"), _leg("openrouter", "b/y"), _leg("openrouter", "c/z"), _leg("openrouter", "d/w"))
    return RoutingTable(
        version="t",
        primary_router="openrouter",
        cheap_share_min=Fraction(1, 2),
        budget=BudgetPolicy(per_bout, per_day),
        seats=(
            SeatRoute("Koroviev", "strong", legs),
            SeatRoute("Begemot", "cheap", legs),
            SeatRoute("Hella", "deterministic"),
        ),
    )


# ---- shipped config -------------------------------------------------------


def test_shipped_config_validates_with_half_cheap_and_three_vendors():
    result = load_routing(DEFAULT_CONFIG_PATH)
    assert isinstance(result, Ok), result
    table, digest = result.value
    assert digest.startswith("sha256:")
    llm = [s for s in table.seats if s.calls_model]
    assert len(llm) == 18
    assert table.cheap_share() == Fraction(1, 2)
    assert table.budget.per_bout_microusd == 2_000_000 and table.budget.per_day_microusd == 5_000_000
    assert table.budget.tier_cap("strong") == 2_000_000 and table.budget.tier_cap("cheap") == 500_000
    assert table.budget.max_input_bytes_per_call == 200_000
    woland = table.seat("Woland").value
    assert woland.legs[0].model == "anthropic/claude-sonnet-5.5"
    assert len(woland.legs) == 3
    assert {leg.router for s in table.seats for leg in s.legs} == {"openrouter"}


def test_every_price_is_exact_fraction():
    table, _ = load_routing(DEFAULT_CONFIG_PATH).value
    for seat in table.seats:
        for leg in seat.legs:
            assert type(leg.input_microusd_per_token) is Fraction
            assert type(leg.output_microusd_per_token) is Fraction


# ---- validation refusals --------------------------------------------------


@pytest.mark.parametrize(
    "mutate, code",
    [
        (lambda t: replace(t, seats=t.seats[:1] + (replace(t.seats[1], tier="strong"),) + t.seats[2:]), "ROUTING_CHEAP_SHARE_BELOW_MIN"),
        (lambda t: replace(t, seats=(replace(t.seats[0], legs=t.seats[0].legs[:2]),) + t.seats[1:]), "ROUTING_TOO_FEW_MODELS"),
        (lambda t: replace(t, seats=(replace(t.seats[0], legs=(_leg("openrouter", "a/1"), _leg("openrouter", "a/2"), _leg("openrouter", "a/3"))),) + t.seats[1:]), "ROUTING_VENDOR_MONOCULTURE"),
        (lambda t: replace(t, seats=(replace(t.seats[0], legs=(_leg("anthropic", "q"),) + t.seats[0].legs),) + t.seats[1:]), "ROUTING_NON_PRIMARY_ROUTER"),
        (lambda t: replace(t, seats=t.seats + (t.seats[0],)), "ROUTING_SEAT_DUPLICATE"),
        (lambda t: replace(t, seats=t.seats[:2] + (replace(t.seats[2], legs=t.seats[0].legs),)), "ROUTING_NON_LLM_HAS_LEGS"),
        (lambda t: replace(t, seats=(replace(t.seats[0], tier="gold"),) + t.seats[1:]), "ROUTING_TIER_UNKNOWN"),
        (lambda t: replace(t, budget=BudgetPolicy(10, 5)), "ROUTING_BUDGET_INVALID"),
        (lambda t: replace(t, budget=BudgetPolicy(1.5, 5)), "ROUTING_BUDGET_INVALID"),
        (lambda t: replace(t, cheap_share_min=Fraction(3, 2)), "ROUTING_SHARE_INVALID"),
        (lambda t: replace(t, seats=(replace(t.seats[0], legs=(_leg("openrouter", "a/x", "-1"),) + t.seats[0].legs[1:]),) + t.seats[1:]), "ROUTING_PRICE_INVALID"),
    ],
)
def test_validation_refuses(mutate, code):
    result = validate_table(mutate(_table()))
    assert isinstance(result, Err) and result.error.code == code


def test_loader_refuses_unpriced_model_and_float_price():
    base = {
        "version": "t", "primary_router": "openrouter", "cheap_share_min": "1/2",
        "budget": {"per_bout_microusd": 1, "per_day_microusd": 2},
        "models": {"openrouter": {"a/x": {"in": 1.0, "out": "1"}}},
        "seats": {"S": {"tier": "cheap", "models": ["a/x"]}},
    }
    assert parse_routing(base).error.code == "ROUTING_PRICE_INVALID"
    base["seats"] = {"S": {"tier": "cheap", "models": ["nope/m"]}}
    assert parse_routing(base).error.code == "ROUTING_MODEL_UNPRICED"
    assert parse_routing([]).error.code == "ROUTING_CONFIG_INVALID"


def test_loader_refuses_missing_file(tmp_path):
    assert load_routing(tmp_path / "missing.yaml").error.code == "ROUTING_CONFIG_UNREADABLE"


# ---- budget ---------------------------------------------------------------


def test_admit_spend_is_exact_at_the_boundary():
    policy = BudgetPolicy(100, 1000)
    assert isinstance(admit_spend(spent_bout=40, spent_day=0, worst_case=60, policy=policy), Ok)
    assert admit_spend(spent_bout=40, spent_day=0, worst_case=61, policy=policy).error.code == "BUDGET_BOUT_EXCEEDED"
    assert admit_spend(spent_bout=0, spent_day=950, worst_case=51, policy=policy).error.code == "BUDGET_DAY_EXCEEDED"


def test_worst_case_rounds_up_to_integer_microusd():
    leg = _leg("openrouter", "a/x", "0.15", "0.47")
    assert leg.worst_case_microusd(10, 10) == 7  # 1.5 + 4.7 = 6.2 -> 7


# ---- loader error branches ------------------------------------------------


def _cfg(**over):
    base = {
        "version": "t", "primary_router": "openrouter", "cheap_share_min": "1/2",
        "budget": {"per_bout_microusd": 1, "per_day_microusd": 2},
        "models": {"openrouter": {"a/x": {"in": "1", "out": "1"}, "b/y": {"in": "1", "out": "1"}, "c/z": {"in": "1", "out": "1"}}},
        "seats": {"S": {"tier": "cheap", "models": ["a/x", "b/y", "c/z"]}},
    }
    base.update(over)
    return base


@pytest.mark.parametrize(
    "over, code",
    [
        ({"models": {"openrouter": {"a/x": {"in": "abc", "out": "1"}}}}, "ROUTING_PRICE_INVALID"),
        ({"models": {"openrouter": {"a/x": {"in": "1", "out": None}}}}, "ROUTING_PRICE_INVALID"),
        ({"models": {"openrouter": {"a/x": {"in": "1", "out": "1", "id_verified": "yes"}}}}, "ROUTING_CONFIG_INVALID"),
        ({"models": []}, "ROUTING_CONFIG_INVALID"),
        ({"cheap_share_min": "x"}, "ROUTING_SHARE_INVALID"),
        ({"seats": ["S"]}, "ROUTING_CONFIG_INVALID"),
        ({"seats": {"S": {"models": []}}}, "ROUTING_CONFIG_INVALID"),
        ({"seats": {"S": {"tier": "cheap", "models": ["a/x", "b/y", "nope/m"]}}}, "ROUTING_MODEL_UNPRICED"),
    ],
)
def test_loader_error_branches(over, code):
    assert parse_routing(_cfg(**over)).error.code == code


def test_loader_missing_key_and_bad_yaml(tmp_path):
    cfg = _cfg()
    del cfg["seats"]
    assert parse_routing(cfg).error.code == "ROUTING_CONFIG_INVALID"
    bad = tmp_path / "bad.yaml"
    bad.write_text("seats: [unclosed", encoding="utf-8")
    assert load_routing(bad).error.code == "ROUTING_CONFIG_INVALID"


def test_runtime_seat_ids_resolve_to_display_names():
    table, _ = load_routing(DEFAULT_CONFIG_PATH).value
    assert table.seat("seat_the_master").value.seat_id == "The Master"
    assert table.seat("seat_begemot").value.seat_id == "Begemot"
    assert table.seat("Yeshua Ha-Nozri").value is table.seat("seat_yeshua_ha_nozri").value
    assert table.seat("seat_nobody").error.code == "SEAT_ROUTE_MISSING"


def test_admission_reserve_must_be_positive_int_and_loads_from_config():
    table, _ = load_routing(DEFAULT_CONFIG_PATH).value
    assert table.budget.admission_reserve_output_tokens == 8192
    for bad in (0, -1, 1.5):
        result = validate_table(replace(table, budget=replace(table.budget, admission_reserve_output_tokens=bad)))
        assert isinstance(result, Err) and result.error.code == "ROUTING_BUDGET_INVALID"


@pytest.mark.parametrize(
    "budget",
    [
        {"tier_per_bout_microusd": (("gold", 1),)},
        {"tier_per_bout_microusd": (("cheap", 0),)},
        {"tier_per_bout_microusd": (("cheap", 10**12),)},
        {"max_input_bytes_per_call": 0},
        {"max_input_bytes_per_call": 1.5},
    ],
)
def test_tier_cap_and_input_limit_validation(budget):
    table, _ = load_routing(DEFAULT_CONFIG_PATH).value
    result = validate_table(replace(table, budget=replace(table.budget, **budget)))
    assert isinstance(result, Err) and result.error.code == "ROUTING_BUDGET_INVALID"


def test_tier_cap_admission_is_exact_at_the_boundary():
    policy = BudgetPolicy(1000, 5000, None, (("cheap", 100),), None)
    assert isinstance(admit_spend(spent_bout=0, spent_day=0, worst_case=60, policy=policy, tier="cheap", spent_tier=40), Ok)
    refused = admit_spend(spent_bout=0, spent_day=0, worst_case=61, policy=policy, tier="cheap", spent_tier=40)
    assert refused.error.code == "BUDGET_TIER_EXCEEDED"
    assert isinstance(admit_spend(spent_bout=0, spent_day=0, worst_case=900, policy=policy, tier="strong"), Ok)


def test_loader_rejects_non_mapping_tier_caps():
    cfg = _cfg(budget={"per_bout_microusd": 1, "per_day_microusd": 2, "tier_per_bout_microusd": [1]})
    assert parse_routing(cfg).error.code == "ROUTING_CONFIG_INVALID"
