"""Write or check tower_python_reference.json from the Python tower modules.

    python3 src/normal_forms/tests/data/tower_python_reference.py [--check]

The packet texts are read from the JSON file; every other field is recomputed.
"""

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[4] / "atlas/ANA-010-NORMAL-FORMS/code/python"))

from normal_forms.tower import grammar, parser  # noqa: E402

DATA = HERE.with_suffix(".json")


def failure(error: Exception) -> dict:
    out = {"class": type(error).__name__, "text": str(error)}
    if hasattr(error, "position"):
        out |= {"position": error.position, "reason": error.reason}
    return out


def attempt(call, *args):
    try:
        return call(*args)
    except ValueError as error:
        return failure(error)


def active(module, packet) -> list:
    return [attempt(module.is_active_at_level, packet, level) for level in range(3)]


def record(text: str) -> dict:
    out = {"text": text}
    for name, module, parse, serialize in (
        ("grammar", grammar, grammar.parse, grammar.serialize),
        ("parser", parser, parser.parse_packet, parser.serialize_packet),
    ):
        packet = attempt(parse, text)
        if isinstance(packet, dict):
            out[name] = {"err": packet}
            continue
        out[name] = {"ok": serialize(packet)}
        out[f"{name}_active"] = active(module, packet)
        if module is parser:
            result = attempt(parser.validate_packet_semantics, packet)
            out["semantics"] = result if isinstance(result, dict) else "ok"
    return out


def main() -> int:
    old = DATA.read_text(encoding="utf-8")
    cases = [record(case["text"]) for case in json.loads(old)]
    new = "[\n" + ",\n".join(json.dumps(c, ensure_ascii=True) for c in cases) + "\n]\n"
    if "--check" in sys.argv:
        print("match" if new == old else "differs")
        return new != old
    DATA.write_text(new, encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
