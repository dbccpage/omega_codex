"""Freeze routing/gateway vectors from Python without invoking Rust or a network.

AuthorityEffect: None. All transport responses and ledger dates are fixtures.
"""

from __future__ import annotations

import copy
import dataclasses
import json
import tempfile
from fractions import Fraction
from pathlib import Path

import yaml

from omega_engine_operations.domain.rop.result import Err
from omega_engine_pfp.domain.value_objects.seat_turn import SeatTurnRequestV1
from omega_engine_pfp.infrastructure.openrouter_seat_gateway import (
    CallLedger,
    RoutedSeatExecutor,
    _parse,
    parse_machine_block,
)
from omega_engine_pfp.infrastructure.seat_transport.routing import (
    admit_spend,
    canonical_seat_key,
    validate_table,
)
from omega_engine_woland.infrastructure.seat_routing_loader import (
    DEFAULT_CONFIG_PATH,
    parse_routing,
)

ROOT = Path(__file__).resolve().parents[2]
GOOD = "Critique.\n```machine\nAUTHORITY_EFFECT=None\nRESIDUAL_COLOUR=Open\nDISPOSITION=CHALLENGE\nDDC_LETTER=R\n```\n"


def wire(value):
    if dataclasses.is_dataclass(value):
        return wire(dataclasses.asdict(value))
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, dict):
        return {k: wire(v) for k, v in value.items()}
    if isinstance(value, (list, tuple, bytes)):
        return [wire(v) for v in value]
    return value


def result(value):
    return {"error": value.error.to_dict()} if isinstance(value, Err) else {"ok": wire(value.value)}


def raw_reply(content=GOOD, cost="0.000123", finish="stop"):
    data = {
        "model": "reported/model",
        "choices": [{"message": {"content": content}, "finish_reason": finish}],
        "usage": {"prompt_tokens": 100, "completion_tokens": 50},
    }
    raw = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    if cost is not None:
        raw = raw[:-2] + ',"cost":' + cost + "}}"
    return raw.encode("utf-8")


def main():
    rows = []
    cfg = yaml.safe_load(DEFAULT_CONFIG_PATH.read_bytes())

    def parse_case(data):
        rows.append(
            {
                "op": "parse_routing",
                "data": data,
                "data_json": json.dumps(data, ensure_ascii=False),
                "expected": result(parse_routing(data)),
            }
        )

    parse_case(cfg)
    for data in ([], {k: v for k, v in cfg.items() if k != "seats"}):
        parse_case(data)
    for patch in (
        {"models": []},
        {"budget": []},
        {"seats": []},
        {"cheap_share_min": "bad"},
        {"cheap_share_min": "3/2"},
        {"budget": {"per_bout_microusd": True, "per_day_microusd": 5}},
        {"budget": {"per_bout_microusd": 6, "per_day_microusd": 5}},
        {"budget": {"per_bout_microusd": 1, "per_day_microusd": 5, "tier_per_bout_microusd": []}},
        {"budget": {"per_bout_microusd": 1, "per_day_microusd": 5, "max_input_bytes_per_call": 0}},
        {"seats": {"missing": {}}},
    ):
        parse_case({**cfg, **patch})
    for change in (
        "unpriced",
        "float_price",
        "bad_price",
        "negative_price",
        "id_verified",
        "few_models",
        "vendor",
        "duplicate",
        "unknown_tier",
        "non_llm",
        "cheap_share",
        "empty_key",
        "ratio_price",
        "all_deterministic",
        "optional_bool",
        "tier_cap_bool",
    ):
        data = copy.deepcopy(cfg)
        seat = data["seats"]["Woland"]
        model = seat["models"][0]
        if change == "unpriced":
            seat["models"][0] = "missing/model"
        elif change == "float_price":
            data["models"]["openrouter"][model]["in"] = 0.5
        elif change == "bad_price":
            data["models"]["openrouter"][model]["out"] = "nonsense"
        elif change == "negative_price":
            data["models"]["openrouter"][model]["in"] = "-1"
        elif change == "id_verified":
            data["models"]["openrouter"][model]["id_verified"] = "yes"
        elif change == "few_models":
            seat["models"] = seat["models"][:2]
        elif change == "vendor":
            seat["models"] = [model, model, model]
        elif change == "duplicate":
            data["seats"]["seat_woland"] = copy.deepcopy(seat)
        elif change == "unknown_tier":
            seat["tier"] = "gold"
        elif change == "non_llm":
            seat["tier"] = "deterministic"
        elif change == "cheap_share":
            data["seats"]["Begemot"]["tier"] = "strong"
        elif change == "empty_key":
            data["seats"]["日本"] = data["seats"].pop("Woland")
        elif change == "ratio_price":
            data["models"]["openrouter"][model]["in"] = "1/3"
        elif change == "all_deterministic":
            data["cheap_share_min"] = "0"
            for value in data["seats"].values():
                value["tier"], value["models"] = "deterministic", []
        elif change == "optional_bool":
            data["budget"]["max_input_bytes_per_call"] = True
        elif change == "tier_cap_bool":
            data["budget"]["tier_per_bout_microusd"]["cheap"] = True
        parse_case(data)
    table = parse_routing(cfg).value
    # Every-leg rule is a domain check; the YAML loader deliberately has no fallback-router shape.
    for change in ("router", "vendor", "reserve", "tier_cap"):
        t = table
        if change == "router":
            s = dataclasses.replace(
                t.seats[0],
                legs=(dataclasses.replace(t.seats[0].legs[0], router="other"),)
                + t.seats[0].legs[1:],
            )
            t = dataclasses.replace(t, seats=(s,) + t.seats[1:])
        elif change == "vendor":
            legs = tuple(
                dataclasses.replace(leg, model=f"same/{i}") for i, leg in enumerate(t.seats[0].legs)
            )
            t = dataclasses.replace(
                t, seats=(dataclasses.replace(t.seats[0], legs=legs),) + t.seats[1:]
            )
        elif change == "reserve":
            t = dataclasses.replace(
                t, budget=dataclasses.replace(t.budget, admission_reserve_output_tokens=0)
            )
        elif change == "tier_cap":
            t = dataclasses.replace(
                t, budget=dataclasses.replace(t.budget, tier_per_bout_microusd=(("gold", 1),))
            )
        rows.append(
            {"op": "validate_table", "table": wire(t), "expected": result(validate_table(t))}
        )
    for values in (
        {"spent_bout": 0, "spent_day": 0, "worst_case": 500000, "tier": "cheap", "spent_tier": 0},
        {"spent_bout": 0, "spent_day": 0, "worst_case": 500001, "tier": "cheap", "spent_tier": 0},
        {"spent_bout": 1999999, "spent_day": 0, "worst_case": 2},
        {"spent_bout": 0, "spent_day": 4999999, "worst_case": 2},
    ):
        rows.append(
            {
                "op": "admit_spend",
                "policy": wire(table.budget),
                "values": values,
                "expected": result(admit_spend(policy=table.budget, **values)),
            }
        )
    for seat in (
        "seat_the_master",
        "Yeshua Ha-Nozri",
        "seat_begemot",
        "seat_nobody",
        "",
        "!!!",
        "日本",
        "ß",
        "seat_\u017fthe_master",
    ):
        rows.append(
            {
                "op": "seat",
                "table": wire(table),
                "seat_id": seat,
                "expected": result(table.seat(seat)),
            }
        )
        rows.append(
            {"op": "canonical_seat_key", "seat_id": seat, "expected": canonical_seat_key(seat)}
        )
    # Full casefold differs from lowercase for a finite set that can yield ASCII.
    # Non-ASCII-only folds all collapse to separators in this routing profile.
    folds = {
        chr(n): chr(n).casefold()
        for n in range(128, 0x110000)
        if any("a" <= c <= "z" or "0" <= c <= "9" for c in chr(n).casefold())
    }
    for seat in folds:
        rows.append(
            {"op": "canonical_seat_key", "seat_id": seat, "expected": canonical_seat_key(seat)}
        )
    (
        ROOT / "omega_engine/crates_rs/tests/omega_woland/fixtures/python_ascii_casefold_v1.json"
    ).write_text(json.dumps(folds, ensure_ascii=True, indent=2) + "\n", encoding="utf-8")
    leg = table.seat("Begemot").value.legs[1]
    for counts in ((10, 10), (0, 0), (10**60 + 1, 10**60)):
        rows.append(
            {
                "op": "cost",
                "leg": wire(leg),
                "input_tokens": counts[0],
                "output_tokens": counts[1],
                "expected": leg.cost_microusd(*counts),
            }
        )
    for text in (
        GOOD,
        "none",
        GOOD + GOOD,
        GOOD.replace("RESIDUAL_COLOUR=Open\n", ""),
        GOOD.replace("Open", "Bogus"),
        GOOD.replace("None", "Sovereign"),
        GOOD.replace("\nAUTHORITY", "\r\nAUTHORITY"),
    ):
        rows.append({"op": "machine", "text": text, "expected": result(parse_machine_block(text))})
    for content, cost, finish in (
        (GOOD, "0.00012300000000000001", "stop"),
        ("none", None, "length"),
        (GOOD, "-0.1", "stop"),
        (GOOD, "true", "stop"),
        (GOOD, '"0.1"', "stop"),
        (None, None, "stop"),
        ("", None, "content_filter"),
    ):
        raw = raw_reply(content, cost, finish)
        rows.append(
            {
                "op": "parse_reply",
                "leg": wire(leg),
                "raw": list(raw),
                "expected": wire(_parse(leg, raw)),
            }
        )
    raw = b'{"choices":[]}'
    rows.append(
        {
            "op": "parse_reply",
            "leg": wire(leg),
            "raw": list(raw),
            "expected": wire(_parse(leg, raw)),
        }
    )
    with tempfile.TemporaryDirectory() as temp:
        for case in (
            "ok",
            "malformed",
            "authority",
            "fallback",
            "unconfigured",
            "bout",
            "day",
            "tier",
            "input",
            "reserve_overshoot",
            "negative_tokens",
            "huge_receipt",
            "operator",
            "non_model",
            "invalid_json",
        ):
            t = table
            if case == "bout":
                t = dataclasses.replace(
                    t,
                    budget=dataclasses.replace(
                        t.budget, per_bout_microusd=10, tier_per_bout_microusd=()
                    ),
                )
            if case == "tier":
                t = dataclasses.replace(
                    t, budget=dataclasses.replace(t.budget, tier_per_bout_microusd=(("cheap", 10),))
                )
            if case == "input":
                t = dataclasses.replace(
                    t, budget=dataclasses.replace(t.budget, max_input_bytes_per_call=1)
                )
            if case == "reserve_overshoot":
                t = dataclasses.replace(
                    t,
                    budget=dataclasses.replace(
                        t.budget,
                        per_bout_microusd=1000,
                        admission_reserve_output_tokens=1,
                        tier_per_bout_microusd=(),
                    ),
                )
            ledger = CallLedger(Path(temp) / (case + ".jsonl"))
            prior = [{"day": "2026-10-04", "cost_microusd": 4999999}] if case == "day" else []
            for item in prior:
                ledger.append(item)
            attempts = []
            responses = (
                ["timeout", "timeout", raw_reply()]
                if case == "fallback"
                else [
                    raw_reply(
                        "none"
                        if case == "malformed"
                        else GOOD.replace("None", "Sovereign")
                        if case == "authority"
                        else GOOD,
                        "0.002" if case == "reserve_overshoot" else "0.000123",
                    )
                ]
            )
            if case == "negative_tokens":
                responses = [raw_reply().replace(b'"prompt_tokens":100', b'"prompt_tokens":-1')]
            if case == "huge_receipt":
                responses = [raw_reply(cost=str(10**54))]
            if case == "invalid_json":
                responses = [b"not json"]

            def stub(model, request, cap):
                response = responses[min(len(attempts), len(responses) - 1)]
                attempts.append(
                    {
                        "model": model,
                        "system": request.system,
                        "user": request.user,
                        "max_tokens": cap,
                    }
                )
                if response == "timeout":
                    raise TimeoutError("fixture")
                return response

            executor = RoutedSeatExecutor(
                table=t,
                config_digest="sha256:fixture-config",
                transports={} if case == "unconfigured" else {"openrouter": stub},
                ledger=ledger,
                bout_id="fixture-bout",
                clock=lambda: 0.0,
                today=lambda: "2026-10-04",
            )
            req = SeatTurnRequestV1(
                "s1", "seat_begemot", "judge this", candidate_id="c1", context_bytes=b"\xffcontext"
            )
            if case == "operator":
                req = dataclasses.replace(req, cognitive_operator="judge")
            if case == "non_model":
                req = dataclasses.replace(req, seat_id="seat_hella")
            outcome = result(executor._execute_legacy_fixture(req))
            records = (
                [json.loads(line) for line in ledger.path.read_text(encoding="utf-8").splitlines()]
                if ledger.path.exists()
                else []
            )
            rows.append(
                {
                    "op": "gateway",
                    "case": case,
                    "table": wire(t),
                    "request": wire(req),
                    "prior": prior,
                    "responses": [r if isinstance(r, str) else list(r) for r in responses],
                    "configured": case != "unconfigured",
                    "expected": {
                        "result": outcome,
                        "ledger": records,
                        "attempts": attempts,
                        "spent_bout": executor.spent_bout,
                        "spent_tier": executor.spent_tier,
                    },
                }
            )
    path = ROOT / "omega_engine/crates_rs/tests/omega_woland/fixtures/python_routing_v1.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((json.dumps(rows, ensure_ascii=False, indent=2) + "\n").encode("utf-8"))
    print(f"Frozen {len(rows)} routing and stub gateway vectors.")


if __name__ == "__main__":
    main()
