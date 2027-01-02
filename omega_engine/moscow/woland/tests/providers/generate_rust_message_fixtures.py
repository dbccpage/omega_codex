"""Freeze provider message construction before tightening native message ingress."""

from __future__ import annotations

import dataclasses
import json
from pathlib import Path

from omega_engine_woland.domain.providers.types import ChatMessage


def main():
    rows = []
    for role, content in (
        ("system", "system prompt"),
        ("user", ""),
        ("assistant", "é e\u0301\r\nλ"),
        (" ", "whitespace role is nonempty"),
        ("custom-role", "source allows arbitrary role strings"),
        ("λ", "unicode role"),
        ("", "empty role must refuse"),
        (None, "no role"),
        (True, "boolean role"),
        (7, "integer role"),
        ("user", None),
        ("user", True),
        ("user", 7),
        (True, 7),
    ):
        try:
            expected = {"ok": dataclasses.asdict(ChatMessage(role, content))}
        except (TypeError, ValueError) as exc:
            expected = {"error": str(exc)}
        rows.append({"input": {"role": role, "content": content}, "expected": expected})
    path = (
        Path(__file__).resolve().parents[2]
        / "omega_engine/crates_rs/tests/omega_woland/providers/fixtures/python_message_v1.json"
    )
    path.write_text(json.dumps(rows, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Frozen {len(rows)} provider message constructor vectors before the native change.")


if __name__ == "__main__":
    main()
