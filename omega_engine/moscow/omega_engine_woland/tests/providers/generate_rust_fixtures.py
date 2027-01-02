"""Freeze public test inputs against the unchanged Python provider oracles.

Run explicitly from the repository root. AuthorityEffect: None.
No native implementation is invoked and no network or real credentials are used.
"""

from __future__ import annotations

import dataclasses
import json
import tempfile
from pathlib import Path

from omega_engine_operations.domain.rop.result import Err
from omega_engine_pfp.domain.value_objects.seat_turn import SeatTurnReplyV1, SeatTurnRequestV1
from omega_engine_woland.domain.providers.types import (
    CandidateRequest,
    ChatMessage,
    DecodingParamsV1,
    ReplyTooLarge,
    check_reply_bytes,
)
from omega_engine_woland.infrastructure.providers.credential_source import parse_env_text
from omega_engine_woland.infrastructure.providers.openai_compat import build_openai_compat_body
from omega_engine_woland.infrastructure.providers.openrouter_transport import resolve_openrouter_key

ROOT = Path(__file__).resolve().parents[2]


def write(crate: str, name: str, rows: list[dict], fixture_dir: Path | None = None) -> None:
    path = (fixture_dir or ROOT / "omega_engine" / "crates_rs" / crate / "tests" / "fixtures") / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(
        (json.dumps(rows, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode("utf-8")
    )


def main() -> None:
    rows = []
    for text in (
        "# public fixture\nexport A=1\nB='two'\nC=\"three\"\nignore\n",
        "A=first\r\nA=last\nEMPTY=\n",
        "\u001cA=x\u001dB=y\u001eC=z\u2028D=d\u2029E=e\u0085F=f",
    ):
        rows.append({"op": "parse_env", "text": text, "expected": parse_env_text(text)})
    with tempfile.TemporaryDirectory() as temp:
        for raw, env in (
            (None, {}),
            (None, {"OPENROUTER_API_KEY": " fixture-env "}),
            (
                b"\xef\xbb\xbfOPENROUTER_API_KEY='fixture-file'\n",
                {"OPENROUTER_API_KEY": "fixture-env"},
            ),
            (b"OTHER=x\n", {"OPENROUTER_API_KEY": "fixture-env"}),
            (b"OPENROUTER_API_KEY=' '\n", {}),
            (b"\xff", {"OPENROUTER_API_KEY": "fixture-env"}),
        ):
            path = Path(temp) / "explicit.env"
            if raw is not None:
                path.write_bytes(raw)
            result = resolve_openrouter_key(path if raw is not None else None, env)
            expected = (
                {"code": result.error.code} if isinstance(result, Err) else {"key": result.value}
            )
            rows.append(
                {
                    "op": "resolve_key",
                    "file": None if raw is None else list(raw),
                    "environ": env,
                    "expected": expected,
                }
            )
    for request, model, cap in (
        (CandidateRequest(system="system", user="é\r\nλ"), "a/x", 65536),
        (CandidateRequest(messages=(ChatMessage("user", "only"),)), "a/x", 1),
        (
            CandidateRequest(
                decoding=DecodingParamsV1(
                    seed=42,
                    temperature=0.25,
                    top_p=0.75,
                    response_format={"type": "json_object"},
                    logit_bias={"3": -1},
                    grammar="public",
                    allow_fallbacks=True,
                )
            ),
            "a/x",
            64,
        ),
        (CandidateRequest(decoding=DecodingParamsV1()), "a/x", 7),
        (CandidateRequest(), " ", 1),
        (CandidateRequest(), "a/x", 0),
    ):
        try:
            expected = build_openai_compat_body(request, model=model, max_tokens=cap)
            expected["usage"] = {"include": True}
        except ValueError as exc:
            expected = {"error": type(exc).__name__, "message": str(exc)}
        rows.append(
            {
                "op": "body",
                "request": dataclasses.asdict(request),
                "model": model,
                "max_tokens": cap,
                "expected": expected,
            }
        )
    for raw, limit in ((b"{}", 2), (b"123456789-extra-tail", 8), (b"\xff", 0)):
        try:
            check_reply_bytes(raw, limit=limit)
            expected = None
        except ReplyTooLarge as exc:
            expected = dataclasses.asdict(exc.receipt)
        rows.append({"op": "reply_bound", "raw": list(raw), "limit": limit, "expected": expected})
    write("omega_providers", "python_provider_v1.json", rows)
    rows = []
    for req in (
        SeatTurnRequestV1("scene", "seat", "prompt"),
        SeatTurnRequestV1(
            "λ\r\n",
            "The Master",
            "é e\u0301 😀\u2028",
            candidate_id="candidate",
            round_index=3,
            context_bytes=b"\x00\xff\xef\xbb\xbf",
        ),
        SeatTurnRequestV1(
            "s", "seat_begemot", "", cognitive_operator="E", role_kind="code", round_index=-1
        ),
    ):
        inp = dataclasses.asdict(req)
        inp["context_bytes"] = list(req.context_bytes)
        rows.append({"op": "request_digest", "request": inp, "expected": req.request_digest()})
    for reply in (
        SeatTurnReplyV1("text", {}),
        SeatTurnReplyV1(
            "text",
            {"a": "b"},
            model="a/x",
            provider="openrouter",
            parameters={"cap": 65536, "reported": None},
            usage={"input_tokens": 2, "output_tokens": 3},
            request_digest="sha256:public-fixture",
        ),
    ):
        inp = dataclasses.asdict(reply)
        inp["raw_bytes"] = list(reply.raw_bytes)
        rows.append({"op": "reply_provenance", "reply": inp, "expected": reply.provenance()})
    for changes in (
        {"model": ""},
        {"provider": " "},
        {"request_digest": " "},
        {"usage": {"input_tokens": -1}},
        {"usage": {"input_tokens": True}},
        {"usage": {"input_tokens": 1.5}},
        {"usage": {"input_tokens": "7"}},
        {"usage": {"input_tokens": 10**60 + 1}},
    ):
        inp = {**dataclasses.asdict(SeatTurnReplyV1("text", {})), **changes, "raw_bytes": []}
        try:
            reply = SeatTurnReplyV1(**{**inp, "raw_bytes": b""})
            expected = {"ok": True}
        except TypeError as exc:
            expected = {"error": str(exc)}
        rows.append({"op": "reply_validate", "reply": inp, "expected": expected})
    reply = SeatTurnReplyV1("text", {})
    req = SeatTurnRequestV1("scene", "seat", "prompt")
    rows.append(
        {
            "op": "request_partial",
            "request": {"scene_id": "scene", "seat_id": "seat", "prompt_text": "prompt"},
            "expected": req.request_digest(),
        }
    )
    rows.append(
        {
            "op": "reply_partial",
            "reply": {"reply_text": "text", "machine_fields": {}},
            "expected": {**dataclasses.asdict(reply), "raw_bytes": []},
        }
    )
    write(
        "omega_woland",
        "python_seat_ports_v1.json",
        rows,
        ROOT / "omega_engine" / "crates_rs" / "tests" / "omega_woland" / "stage" / "fixtures",
    )
    print(
        f"Frozen 18 provider vectors and {len(rows)} stage vectors from Python; no network calls."
    )


if __name__ == "__main__":
    main()
