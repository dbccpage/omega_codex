"""Symbol Game / PFP template runner for Sakana Fugu Ultra v2 (and 8B mining providers)."""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from pathlib import Path
from typing import Any

import yaml
from jsonschema import validators
from dotenv import load_dotenv
from openai import APITimeoutError, OpenAI, RateLimitError

try:
    from fugu import pfp_record_builder
except ImportError:
    import pfp_record_builder

FUGU_DIR = Path(__file__).resolve().parent
REPO_ROOT = FUGU_DIR.parent
RUNS_DIR = FUGU_DIR / "runs"
PFP_DATA_DIR = REPO_ROOT / "experiments" / "pfp" / "pfp_data"

PROVIDER_CONFIGS: dict[str, dict[str, str]] = {
    "sakana": {
        "base_url": "https://api.sakana.ai/v1",
        "env_key": "FUGU_API_KEY",
        "fallback_env_key": "SAKANA_API_KEY",
        "api_mode": "responses",
    },
    "openai": {
        "base_url": "https://api.openai.com/v1",
        "env_key": "OPENAI_API_KEY",
        "fallback_env_key": "",
        "api_mode": "responses",
    },
    "nvidia": {
        "base_url": "https://integrate.api.nvidia.com/v1",
        "env_key": "NVIDIA_API_KEY",
        "fallback_env_key": "",
        "api_mode": "chat",
    },
    "groq": {
        "base_url": "https://api.groq.com/openai/v1",
        "env_key": "GROQ_API_KEY",
        "fallback_env_key": "",
        "api_mode": "chat",
    },
    "cerebras": {
        "base_url": "https://api.cerebras.ai/v1",
        "env_key": "CEREBRAS_API_KEY",
        "fallback_env_key": "",
        "api_mode": "chat",
    },
    "openrouter": {
        "base_url": "https://openrouter.ai/api/v1",
        "env_key": "OPENROUTER_API_KEY",
        "fallback_env_key": "",
        "api_mode": "chat",
    },
}


def load_env() -> None:
    """Load repository .env file if present."""
    env_path = REPO_ROOT / ".env"
    if env_path.is_file():
        load_dotenv(env_path)
    else:
        load_dotenv()


def resolve_api_key(provider: str) -> str:
    """Resolve API key for the selected provider without printing secrets."""
    load_env()
    cfg = PROVIDER_CONFIGS[provider]
    key = os.environ.get(cfg["env_key"], "")
    if not key and cfg["fallback_env_key"]:
        key = os.environ.get(cfg["fallback_env_key"], "")
    if not key:
        raise RuntimeError(f"Missing API key in .env for provider '{provider}' ({cfg['env_key']}).")
    return key


def _to_serializable(obj: Any) -> Any:
    if obj is None:
        return None
    if hasattr(obj, "model_dump"):
        return obj.model_dump()
    if isinstance(obj, (dict, list, str, int, float, bool)):
        return obj
    return str(obj)


def build_messages_and_schema(packet_path: Path) -> tuple[dict[str, Any], str, str, dict[str, Any]]:
    """Load packet YAML + template YAML and assemble system prompt, user prompt, and schema."""
    packet = yaml.safe_load(packet_path.read_text(encoding="utf-8"))
    template_rel = packet.get("template", "templates/standard_base.yaml")
    template_path = (FUGU_DIR / template_rel).resolve()
    template = yaml.safe_load(template_path.read_text(encoding="utf-8"))

    sys_contract = template.get("system_contract", {})
    antibodies = list(template.get("default_antibody_injections", [])) + list(
        packet.get("antibody_injections", [])
    )

    sys_lines: list[str] = [
        f"Policy: {template.get('policy_id', 'SPK-001')} | AuthorityEffect: None",
        sys_contract.get("persona", "").strip(),
        "",
        "Core Rules:",
    ]
    for idx, rule in enumerate(sys_contract.get("core_rules", []), start=1):
        sys_lines.append(f"{idx}. {rule}")

    if packet.get("licensed_operators"):
        sys_lines.append("")
        sys_lines.append("Licensed Operators:")
        for op in packet["licensed_operators"]:
            sys_lines.append(f"- {op}")

    if antibodies:
        sys_lines.append("")
        sys_lines.append("Antibody Injections (Forbidden Decoys / Failure Modes):")
        for ab in antibodies:
            if isinstance(ab, dict):
                sys_lines.append(
                    f"- [{ab.get('id', 'AB')}] {ab.get('rule', ab.get('description', ''))}"
                )
            else:
                sys_lines.append(f"- {ab}")

    system_prompt = "\n".join(sys_lines).strip()

    user_block = packet.get("user_prompt", {})
    user_parts: list[str] = [f"Packet ID: {packet.get('packet_id', packet_path.stem)}"]
    if "operad_layers" in packet:
        user_parts.append("\nOperad Wireframe Layers:")
        user_parts.append(yaml.safe_dump(packet["operad_layers"], sort_keys=False).strip())
    if isinstance(user_block, dict):
        if user_block.get("seed_question"):
            user_parts.append("\nSeed Task:\n" + str(user_block["seed_question"]).strip())
        if user_block.get("extra_constraints"):
            user_parts.append(
                "\nAdditional Constraints:\n"
                + yaml.safe_dump(user_block["extra_constraints"], sort_keys=False).strip()
            )
    elif isinstance(user_block, str):
        user_parts.append("\nSeed Task:\n" + user_block.strip())

    user_prompt = "\n".join(user_parts).strip()
    schema_cfg = packet.get("response_schema") or template["response_schema"]
    return packet, system_prompt, user_prompt, schema_cfg


def dispatch_packet(
    system_prompt: str,
    user_prompt: str,
    schema_cfg: dict[str, Any],
    *,
    provider: str = "sakana",
    model: str = "fugu-ultra",
    effort: str = "xhigh",
    max_output_tokens: int | None = 128000,
    timeout: float = 3600.0,
    max_retries: int = 0,
) -> tuple[str, dict[str, Any], float]:
    """Send structured packet to Sakana (/v1/responses) or chat-completions provider."""
    api_key = resolve_api_key(provider)
    cfg = PROVIDER_CONFIGS[provider]
    client = OpenAI(
        base_url=cfg["base_url"],
        api_key=api_key,
        timeout=timeout,
        max_retries=max_retries,
    )

    started = time.perf_counter()
    if cfg["api_mode"] == "responses":
        kwargs: dict[str, Any] = {
            "model": model,
            "input": [
                {"role": "system", "content": system_prompt},
                {"role": "user", "content": user_prompt},
            ],
            "text": {
                "format": {
                    "type": "json_schema",
                    "name": schema_cfg["name"],
                    "schema": schema_cfg["schema"],
                    "strict": bool(schema_cfg.get("strict", True)),
                }
            },
        }
        if effort and effort != "none":
            kwargs["reasoning"] = {"effort": effort}
        if max_output_tokens is not None and max_output_tokens > 0:
            kwargs["max_output_tokens"] = max_output_tokens

        resp = client.responses.create(**kwargs)
        elapsed = time.perf_counter() - started
        raw_text = getattr(resp, "output_text", "") or ""
        usage = getattr(resp, "usage", None)
        meta = {
            "provider": provider,
            "response_id": getattr(resp, "id", None),
            "model": getattr(resp, "model", model),
            "requested_model": model,
            "reasoning_effort": effort,
            "max_output_tokens": max_output_tokens,
            "status": getattr(resp, "status", None),
            "elapsed_seconds": round(elapsed, 3),
            "elapsed_ms": round(elapsed * 1000.0, 2),
            "usage": _to_serializable(usage),
        }
        return raw_text, meta, elapsed

    # Chat completions mode (for 8B antibody mining on groq / cerebras / openrouter)
    schema_instruction = (
        "\n\nYou MUST output ONLY valid JSON conforming to this exact JSON Schema:\n"
        + json.dumps(schema_cfg["schema"], indent=2)
    )
    chat_kwargs: dict[str, Any] = {
        "model": model,
        "messages": [
            {"role": "system", "content": system_prompt + schema_instruction},
            {"role": "user", "content": user_prompt},
        ],
        "response_format": {"type": "json_object"},
        "temperature": 0.2,
    }
    if max_output_tokens is not None and max_output_tokens > 0:
        chat_kwargs["max_tokens"] = min(max_output_tokens, 8192)

    comp = client.chat.completions.create(**chat_kwargs)
    elapsed = time.perf_counter() - started
    raw_text = comp.choices[0].message.content or ""
    meta = {
        "provider": provider,
        "response_id": getattr(comp, "id", None),
        "model": getattr(comp, "model", model),
        "requested_model": model,
        "finish_reason": comp.choices[0].finish_reason,
        "elapsed_seconds": round(elapsed, 3),
        "elapsed_ms": round(elapsed * 1000.0, 2),
        "usage": _to_serializable(getattr(comp, "usage", None)),
    }
    return raw_text, meta, elapsed


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Run a PFP Symbol-Game packet.")
    parser.add_argument("--packet", type=Path, required=True, help="Path to packet YAML.")
    parser.add_argument("--name", type=str, default=None, help="Run output folder name.")
    parser.add_argument(
        "--provider",
        type=str,
        choices=tuple(PROVIDER_CONFIGS.keys()),
        default="openai",
        help="Target provider (default: openai; also supports sakana, nvidia, groq, openrouter).",
    )
    parser.add_argument("--model", type=str, default="gpt-6.2-sol", help="Model ID (default: gpt-6.2-sol).")
    parser.add_argument(
        "--effort",
        type=str,
        choices=("none", "low", "medium", "high", "xhigh", "max"),
        default="xhigh",
        help="Reasoning effort (default: xhigh; pass 'none' for non-reasoning models).",
    )
    parser.add_argument("--max-output-tokens", type=int, default=128000)
    parser.add_argument("--timeout", type=float, default=3600.0)
    parser.add_argument("--max-retries", type=int, default=0)
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    packet, system_prompt, user_prompt, schema_cfg = build_messages_and_schema(args.packet)
    run_name = args.name or packet.get("packet_id", args.packet.stem).lower()
    if not isinstance(run_name, str) or not run_name or run_name in (".", "..") or any(c in run_name for c in "/\\:"):
        raise ValueError("run name must be a single directory name")
    schema = schema_cfg["schema"]
    validator_class = validators.validator_for(schema)
    validator_class.check_schema(schema)
    validator = validator_class(schema)
    out_dir = RUNS_DIR / run_name
    RUNS_DIR.mkdir(parents=True, exist_ok=True)
    out_dir.mkdir(exist_ok=False)

    (out_dir / "rendered_prompt.json").write_text(
        json.dumps(
            {
                "packet_id": packet.get("packet_id"),
                "lineage": packet.get("lineage"),
                "system_prompt": system_prompt,
                "user_prompt": user_prompt,
                "response_schema": schema_cfg,
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    max_tokens = args.max_output_tokens if args.max_output_tokens > 0 else None
    print(
        f"Dispatching packet '{packet.get('packet_id')}' -> {args.provider}:{args.model} "
        f"(effort={args.effort}, max_output_tokens={max_tokens}, "
        f"timeout={args.timeout}s, max_retries={args.max_retries})...",
        flush=True,
    )
    try:
        raw_text, receipt, elapsed = dispatch_packet(
            system_prompt,
            user_prompt,
            schema_cfg,
            provider=args.provider,
            model=args.model,
            effort=args.effort,
            max_output_tokens=max_tokens,
            timeout=args.timeout,
            max_retries=args.max_retries,
        )
    except APITimeoutError as exc:
        receipt = {
            "provider": args.provider,
            "requested_model": args.model,
            "reasoning_effort": args.effort,
            "timeout_seconds": args.timeout,
            "status": "TIMEOUT",
            "message": str(exc),
        }
        (out_dir / "receipt.json").write_text(json.dumps(receipt, indent=2), encoding="utf-8")
        record = pfp_record_builder.build_symbol_game_record(out_dir, packet=packet)
        pfp_record_builder.write_combined_record(record, PFP_DATA_DIR / f"{run_name}.md")
        print(
            f"TIMEOUT after {args.timeout}s (receipt written to {out_dir / 'receipt.json'})",
            file=sys.stderr,
            flush=True,
        )
        return 3
    except RateLimitError as exc:
        body = getattr(exc, "body", None)
        err_info = body.get("error", {}) if isinstance(body, dict) else {}
        receipt = {
            "provider": args.provider,
            "requested_model": args.model,
            "status": "RATE_LIMITED",
            "http_status": 429,
            "message": err_info.get("message", str(exc)),
            "resets_at": err_info.get("resets_at"),
        }
        (out_dir / "receipt.json").write_text(json.dumps(receipt, indent=2), encoding="utf-8")
        record = pfp_record_builder.build_symbol_game_record(out_dir, packet=packet)
        pfp_record_builder.write_combined_record(record, PFP_DATA_DIR / f"{run_name}.md")
        print(
            f"RATE_LIMITED (429): {receipt['message']} (receipt written to {out_dir / 'receipt.json'})",
            file=sys.stderr,
            flush=True,
        )
        return 2

    (out_dir / "raw_output.txt").write_text(raw_text, encoding="utf-8")
    cleaned = raw_text.strip()
    if cleaned.startswith("```"):
        lines = cleaned.splitlines()
        if lines and lines[0].startswith("```"):
            lines = lines[1:]
        if lines and lines[-1].strip() == "```":
            lines = lines[:-1]
        cleaned = "\n".join(lines).strip()
    try:
        parsed = json.loads(cleaned)
        receipt["schema_json_parsed"] = True
        error = next(validator.iter_errors(parsed), None)
        receipt["schema_valid"] = error is None
        if error is not None:
            receipt["schema_error"] = error.message
    except json.JSONDecodeError as exc:
        receipt["schema_json_parsed"] = False
        receipt["json_decode_error"] = str(exc)
        receipt["schema_valid"] = False

    if PROVIDER_CONFIGS[args.provider]["api_mode"] == "responses":
        complete = receipt.get("status") == "completed"
    else:
        complete = receipt.get("finish_reason") == "stop"
    accepted = complete and receipt["schema_valid"]
    if accepted:
        (out_dir / "response.json").write_text(json.dumps(parsed, indent=2), encoding="utf-8")
    receipt["response_accepted"] = accepted
    (out_dir / "receipt.json").write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    record = pfp_record_builder.build_symbol_game_record(out_dir, packet=packet)
    pfp_record_builder.write_combined_record(record, PFP_DATA_DIR / f"{run_name}.md")
    if not accepted:
        print(f"Incomplete or invalid response; see {out_dir / 'receipt.json'}", file=sys.stderr)
        return 1
    print(f"Completed in {elapsed:.2f}s -> {out_dir}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
