"""Historical fixture encoding helpers; functional regeneration is retired.

The checked-in independent vectors remain unchanged as test data. Regenerating
Phi1 or Gamma2 requires a canonical Rust-backed adapter. This module refuses
before writing or presenting a Python recalculation as a verified check.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DEFAULT = ROOT / "omega_engine/crates_rs/tests/omega_functional/fixtures/functional_factory_vectors.json"


def wire_integer(value: int) -> list:
    """num-bigint serde: sign and little-endian base-2**32 magnitude digits."""
    sign = (value > 0) - (value < 0)
    magnitude, digits = abs(value), []
    while magnitude:
        digits.append(magnitude & 0xFFFFFFFF)
        magnitude >>= 32
    return [sign, digits]


def wire_rational(value: int | Fraction) -> list:
    value = Fraction(value)
    return [wire_integer(value.numerator), wire_integer(value.denominator)]


def vector(values) -> list:
    return [wire_rational(value) for value in values]


def matrix(rows) -> list:
    return [vector(row) for row in rows]


def compact(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), allow_nan=False).encode("utf-8")


def commitment(domain: str, value) -> list[int]:
    label, payload = domain.encode("utf-8"), compact(value)
    framed = (b"omega.functional.v1\x00" + len(label).to_bytes(8, "little") + label
              + len(payload).to_bytes(8, "little") + payload)
    return list(hashlib.sha256(framed).digest())


def record(name, input_value, configuration, value, witnesses, certificates) -> dict:
    result = {
        "schema": "omega.functional.measurement.v1",
        "functional_id": name,
        "functional_version": 1,
        "input_hash": commitment("input", input_value),
        "config_hash": commitment(name + "-config", configuration),
        "output_hash": [0] * 32,
        "values": vector([value]),
        "witness_refs": witnesses,
        "certificate_refs": certificates,
        "solver_refs": [],
        "observable_refs": [],
        "range_behavior": "UnboundedAllowed",
        "authority_effect": "None",
    }
    fields = {key: result[key] for key in sorted(result) if key != "output_hash"}
    result["output_hash"] = commitment("output", fields)
    return result


def generate() -> dict:
    # Independent bound: min_a 2|3-a|+3|-4| = 12, attained at a=3.
    # The dual (0,-3) annihilates B and has weighted dual norm at most one.
    """Refuse off-boundary regeneration; the checked-in vectors are historical data."""
    raise RuntimeError(
        "RUST_FUNCTIONAL_REQUIRED: functional factory vector generation requires "
        "an adapter backed by omega_engine/crates_rs/omega_functional/src"
    )


def render() -> bytes:
    return (json.dumps(generate(), ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    try:
        expected = render()
    except RuntimeError as error:
        parser.exit(2, f"{error}\n")
    if args.check:
        if not args.output.is_file() or args.output.read_bytes() != expected:
            parser.exit(1, "functional factory independent vectors are missing or stale\n")
        print("functional factory independent vectors: exact match")
    else:
        args.output.write_bytes(expected)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
