"""Later acceptance: source truthiness and seeded float JSON fingerprints."""

from __future__ import annotations

import hashlib
import json
import struct
from pathlib import Path


def main() -> None:
    root = next(p for p in Path(__file__).resolve().parents if (p / ".git").exists())
    state = 480
    digest = hashlib.sha256()
    count = 262144
    for _ in range(count):
        state = (state * 6364136223846793005 + 1442695040888963407) % 2**64
        raw = state.to_bytes(8, "big")
        number = struct.unpack("!d", raw)[0]
        digest.update(raw)
        digest.update(json.dumps(number, ensure_ascii=False, indent=2).encode())
        digest.update(b"\x00")
    raws = [
        "null",
        "true",
        "false",
        "0",
        "-0",
        "1",
        "-1",
        str(2**512),
        "0.0",
        "-0.0",
        "1.0",
        "-1.0",
        "1e999",
        "-1e999",
        '""',
        '"text"',
        '"\\u0000"',
        "[]",
        "[null]",
        "{}",
        '{"key":null}',
    ]
    payload = {
        "schema": "omega.woland.python-novella-acceptance.v1",
        "freeze": "after-native-implementation",
        "truthiness": [{"input_json": raw, "output": bool(json.loads(raw))} for raw in raws],
        "float_stream": {"seed": 480, "count": count, "sha256": digest.hexdigest()},
        "float_special": [
            {"bits": "7ff8000000000000", "output": "NaN"},
            {"bits": "fff8000000000000", "output": "NaN"},
            {"bits": "7ff0000000000000", "output": "Infinity"},
            {"bits": "fff0000000000000", "output": "-Infinity"},
        ],
    }
    path = (
        root
        / "omega_engine/crates_rs/tests/omega_woland/fixtures/python_novella_acceptance_v1.json"
    )
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(
        f"Later acceptance: {len(raws)} truthiness cases, four special floats and {count} seeded float samples; sha256={hashlib.sha256(path.read_bytes()).hexdigest()}"
    )


if __name__ == "__main__":
    main()
