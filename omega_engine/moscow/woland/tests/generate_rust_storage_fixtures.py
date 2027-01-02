"""Freeze disk-ledger/config bytes and exact arithmetic from Python oracles.

AuthorityEffect: None. Only temporary files and public fixture data are used.
OS-specific exception text is outside the portable loader fixture contract.
"""

from __future__ import annotations

import dataclasses
import json
import tempfile
from fractions import Fraction
from pathlib import Path

from omega_engine_operations.domain.rop.result import Err
from omega_engine_pfp.infrastructure.openrouter_seat_gateway import CallLedger
from omega_engine_woland.infrastructure.seat_routing_loader import DEFAULT_CONFIG_PATH, load_routing


def wire(value):
    if dataclasses.is_dataclass(value):
        return wire(dataclasses.asdict(value))
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, dict):
        return {k: wire(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [wire(v) for v in value]
    return value


def main():
    rows = []
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        cases = [
            [],
            [{"day": "2026-10-04", "cost_microusd": 5, "seat": "é λ"}],
            [{"day": "2026-10-04", "cost_microusd": 10**60 + 1}],
        ]
        for cost in (True, 1.5, "7", None, -2):
            cases.append(
                [
                    {"day": "2026-10-04", "cost_microusd": 5},
                    {"day": "2026-10-04", "cost_microusd": cost},
                ]
            )
        cases.append([{"day": "2026-10-05", "cost_microusd": 99}, {"cost_microusd": 99}])
        for index, records in enumerate(cases):
            ledger = CallLedger(root / f"ledger-{index}.jsonl")
            for record in records:
                ledger.append(record)
            rows.append(
                {
                    "op": "ledger",
                    "records": records,
                    "day": "2026-10-04",
                    "expected": {
                        "raw_hex": ledger.path.read_bytes().hex() if ledger.path.exists() else "",
                        "spent": ledger.spent_on("2026-10-04"),
                    },
                }
            )
        for name, raw in (
            ("valid", DEFAULT_CONFIG_PATH.read_bytes()),
            ("invalid_yaml", b"seats: [\n"),
            ("invalid_utf8", b"\xff"),
            ("wrong_shape", b"[]\n"),
            ("missing", None),
        ):
            path = root / f"config-{name}.yaml"
            if raw is not None:
                path.write_bytes(raw)
            result = load_routing(path)
            expected = (
                {"code": result.error.code}
                if isinstance(result, Err)
                else {"ok": wire(result.value)}
            )
            rows.append(
                {
                    "op": "load_routing",
                    "raw_hex": raw.hex() if raw is not None else None,
                    "expected": expected,
                }
            )
    for raw in (
        "0",
        "-1/2",
        "1/3",
        "1.25",
        "1e3",
        "-1.25e-3",
        ".5",
        "-0.5",
        " 2 / 3 ",
        "1/0",
        "bogus",
        "1.2.3",
    ):
        try:
            expected = str(Fraction(raw))
        except (ValueError, ZeroDivisionError):
            expected = None
        rows.append({"op": "rational", "raw": raw, "expected": expected})
    for text in ("", "quote'", "both'\"", "back\\slash", "\n\r\t\x01\x7f\x85", "é λ"):
        rows.append({"op": "repr", "text": text, "expected": repr(text)})
    path = (
        Path(__file__).resolve().parents[2]
        / "omega_engine/crates_rs/tests/omega_woland/fixtures/python_storage_v1.json"
    )
    path.write_text(json.dumps(rows, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Frozen {len(rows)} storage/exact vectors from unchanged Python oracles.")


if __name__ == "__main__":
    main()
