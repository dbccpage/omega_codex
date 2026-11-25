"""Query OpenAI 6.2 / Codex or Sakana AI Fugu via the Responses API."""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from pathlib import Path
from typing import Any

from dotenv import load_dotenv
from openai import APITimeoutError, OpenAI, RateLimitError

try:
    from fugu import pfp_record_builder
except ImportError:
    import pfp_record_builder

SAKANA_BASE_URL = "https://api.sakana.ai/v1"
OPENAI_BASE_URL = "https://api.openai.com/v1"
DEFAULT_PROVIDER = "openai"
DEFAULT_MODEL = "gpt-6.2-sol"
DEFAULT_EFFORT = "xhigh"
DEFAULT_MAX_OUTPUT_TOKENS = 64000
DEFAULT_TIMEOUT_SECONDS = 3600.0
DEFAULT_MAX_RETRIES = 0

FUGU_DIR = Path(__file__).resolve().parent
REPO_ROOT = FUGU_DIR.parent
RESPONSES_DIR = FUGU_DIR / "responses"
PFP_DATA_DIR = REPO_ROOT / "experiments" / "pfp" / "pfp_data"


def load_api_key(provider: str = DEFAULT_PROVIDER) -> tuple[str, str]:
    """Load provider API key and base_url from .env / environment."""
    env_path = REPO_ROOT / ".env"
    if env_path.is_file():
        load_dotenv(env_path)
    else:
        load_dotenv()

    if provider == "openai":
        api_key = os.environ.get("OPENAI_API_KEY", "")
        if not api_key:
            raise RuntimeError("Missing OPENAI_API_KEY in .env or environment.")
        return api_key, OPENAI_BASE_URL

    api_key = os.environ.get("FUGU_API_KEY") or os.environ.get("SAKANA_API_KEY") or ""
    if not api_key:
        raise RuntimeError(
            "Missing API key: set FUGU_API_KEY or SAKANA_API_KEY in .env or environment."
        )
    return api_key, SAKANA_BASE_URL


def _to_serializable(obj: Any) -> Any:
    """Convert SDK response sub-objects into JSON-serializable structures."""
    if obj is None:
        return None
    if hasattr(obj, "model_dump"):
        return obj.model_dump()
    if isinstance(obj, (dict, list, str, int, float, bool)):
        return obj
    return str(obj)


def call_fugu(
    prompt: str,
    *,
    provider: str = DEFAULT_PROVIDER,
    model: str = DEFAULT_MODEL,
    effort: str = DEFAULT_EFFORT,
    max_output_tokens: int | None = DEFAULT_MAX_OUTPUT_TOKENS,
    system_prompt: str | None = None,
    timeout: float = DEFAULT_TIMEOUT_SECONDS,
    max_retries: int = DEFAULT_MAX_RETRIES,
) -> tuple[Any, float, int | None]:
    """Call OpenAI or Sakana Responses API and return (response, elapsed_seconds, used_max_tokens)."""
    api_key, base_url = load_api_key(provider)
    client = OpenAI(
        base_url=base_url,
        api_key=api_key,
        timeout=timeout,
        max_retries=max_retries,
    )

    if system_prompt:
        input_payload: str | list[dict[str, str]] = [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": prompt},
        ]
    else:
        input_payload = prompt

    kwargs: dict[str, Any] = {
        "model": model,
        "input": input_payload,
    }
    if effort and effort != "none":
        kwargs["reasoning"] = {"effort": effort}
    if max_output_tokens is not None and max_output_tokens > 0:
        kwargs["max_output_tokens"] = max_output_tokens

    used_max_tokens = kwargs.get("max_output_tokens")
    started = time.perf_counter()
    response = client.responses.create(**kwargs)
    elapsed = time.perf_counter() - started
    return response, elapsed, used_max_tokens


def save_outputs(
    name: str,
    response: Any,
    elapsed_seconds: float,
    *,
    provider: str,
    model: str,
    effort: str,
    requested_max_output_tokens: int | None,
) -> tuple[Path, Path]:
    """Persist response markdown and JSON receipt under fugu/responses/."""
    RESPONSES_DIR.mkdir(parents=True, exist_ok=True)
    response_path = RESPONSES_DIR / f"{name}_response.md"
    receipt_path = RESPONSES_DIR / f"{name}_receipt.json"

    output_text = getattr(response, "output_text", "") or ""
    response_path.write_text(output_text, encoding="utf-8")

    usage = getattr(response, "usage", None)
    usage_dict = _to_serializable(usage)

    receipt: dict[str, Any] = {
        "provider": provider,
        "response_id": getattr(response, "id", None),
        "model": getattr(response, "model", model),
        "requested_model": model,
        "reasoning_effort": effort,
        "max_output_tokens": requested_max_output_tokens,
        "elapsed_seconds": round(elapsed_seconds, 3),
        "elapsed_ms": round(elapsed_seconds * 1000.0, 2),
        "status": getattr(response, "status", None),
        "input_tokens": getattr(usage, "input_tokens", None) if usage else None,
        "output_tokens": getattr(usage, "output_tokens", None) if usage else None,
        "total_tokens": getattr(usage, "total_tokens", None) if usage else None,
        "input_tokens_details": _to_serializable(getattr(usage, "input_tokens_details", None))
        if usage
        else None,
        "output_tokens_details": _to_serializable(getattr(usage, "output_tokens_details", None))
        if usage
        else None,
        "usage": usage_dict,
    }
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    return response_path, receipt_path


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    """Parse command-line arguments."""
    parser = argparse.ArgumentParser(
        description="Send hard prompts to OpenAI 6.2 / Codex or Sakana Fugu (/v1/responses)."
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--prompt", type=str, help="Prompt string to send.")
    group.add_argument("--prompt-file", type=Path, help="Path to a UTF-8 prompt file.")
    parser.add_argument("--system", type=str, default=None, help="Optional system prompt.")
    parser.add_argument(
        "--name",
        type=str,
        default="prompt_1",
        help="Output filename slug under fugu/responses/ (default: prompt_1).",
    )
    parser.add_argument(
        "--provider",
        type=str,
        choices=("openai", "sakana"),
        default=DEFAULT_PROVIDER,
        help=f"Target API provider (default: {DEFAULT_PROVIDER}).",
    )
    parser.add_argument(
        "--model",
        type=str,
        default=DEFAULT_MODEL,
        help=f"Model ID (default: {DEFAULT_MODEL}; e.g. gpt-6.2-sol, gpt-6.2-astra, gpt-5.3-codex, fugu-max, fugu-ultra).",
    )
    parser.add_argument(
        "--effort",
        type=str,
        choices=("none", "low", "medium", "high", "xhigh", "max"),
        default=DEFAULT_EFFORT,
        help=f"Reasoning effort tier (default: {DEFAULT_EFFORT}).",
    )
    parser.add_argument(
        "--max-output-tokens",
        type=int,
        default=DEFAULT_MAX_OUTPUT_TOKENS,
        help=f"max_output_tokens parameter; pass 0 to omit (default: {DEFAULT_MAX_OUTPUT_TOKENS}).",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=DEFAULT_TIMEOUT_SECONDS,
        help=f"Request timeout in seconds (default: {DEFAULT_TIMEOUT_SECONDS}).",
    )
    parser.add_argument(
        "--max-retries",
        type=int,
        default=DEFAULT_MAX_RETRIES,
        help=f"SDK retry count on timeout/network failure (default: {DEFAULT_MAX_RETRIES}).",
    )
    parser.add_argument("--prompt-id", type=str, default=None, help="Optional prompt_id for combined PFP Markdown.")
    parser.add_argument("--generation-id", type=int, default=None, help="Optional generation_id for combined PFP Markdown.")
    parser.add_argument("--family-name", type=str, default=None, help="Optional lineage family_name for combined PFP Markdown.")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    """CLI entrypoint."""
    args = parse_args(argv)
    if not args.name or args.name in (".", "..") or any(c in args.name for c in "/\\:"):
        raise ValueError("run name must be a single file name")
    prompt_text = (
        args.prompt_file.read_text(encoding="utf-8")
        if args.prompt_file is not None
        else args.prompt
    )
    max_tokens = args.max_output_tokens if args.max_output_tokens > 0 else None

    print(
        f"Dispatching '{args.name}' -> {args.provider}:{args.model} "
        f"(effort={args.effort}, max_output_tokens={max_tokens}, "
        f"timeout={args.timeout}s, max_retries={args.max_retries})...",
        flush=True,
    )
    RESPONSES_DIR.mkdir(parents=True, exist_ok=True)
    receipt_path = RESPONSES_DIR / f"{args.name}_receipt.json"
    if (RESPONSES_DIR / f"{args.name}_response.md").exists():
        raise FileExistsError(f"Response already exists for {args.name}")
    with receipt_path.open("x", encoding="utf-8") as receipt:
        json.dump({"status": "STARTED", "provider": args.provider, "requested_model": args.model}, receipt)
    try:
        response, elapsed, used_max_tokens = call_fugu(
            prompt_text,
            provider=args.provider,
            model=args.model,
            effort=args.effort,
            max_output_tokens=max_tokens,
            system_prompt=args.system,
            timeout=args.timeout,
            max_retries=args.max_retries,
        )
    except RateLimitError as exc:
        err_receipt = {
            "provider": args.provider,
            "requested_model": args.model,
            "reasoning_effort": args.effort,
            "status": "RATE_LIMITED",
            "error": str(exc),
        }
        receipt_path.write_text(json.dumps(err_receipt, indent=2), encoding="utf-8")
        record = pfp_record_builder.build_direct_record(
            args.name,
            prompt_text,
            None,
            err_receipt,
            prompt_id=args.prompt_id,
            generation_id=args.generation_id,
            family_name=args.family_name,
            system_prompt=args.system,
            source_files=[pfp_record_builder._rel_path(receipt_path, REPO_ROOT)],
        )
        pfp_record_builder.write_combined_record(record, PFP_DATA_DIR / f"{args.name}.md")
        print(f"Rate limit reached ({args.provider}:{args.model}): {exc}", file=sys.stderr, flush=True)
        return 2
    except APITimeoutError as exc:
        err_receipt = {
            "provider": args.provider,
            "requested_model": args.model,
            "reasoning_effort": args.effort,
            "timeout_seconds": args.timeout,
            "status": "TIMEOUT",
            "error": str(exc),
        }
        receipt_path.write_text(json.dumps(err_receipt, indent=2), encoding="utf-8")
        record = pfp_record_builder.build_direct_record(
            args.name,
            prompt_text,
            None,
            err_receipt,
            prompt_id=args.prompt_id,
            generation_id=args.generation_id,
            family_name=args.family_name,
            system_prompt=args.system,
            source_files=[pfp_record_builder._rel_path(receipt_path, REPO_ROOT)],
        )
        pfp_record_builder.write_combined_record(record, PFP_DATA_DIR / f"{args.name}.md")
        print(f"Timed out after {args.timeout}s ({args.provider}:{args.model}): {exc}", file=sys.stderr, flush=True)
        return 3

    response_path, receipt_path = save_outputs(
        args.name,
        response,
        elapsed,
        provider=args.provider,
        model=args.model,
        effort=args.effort,
        requested_max_output_tokens=used_max_tokens,
    )
    saved_receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    saved_response_text = response_path.read_text(encoding="utf-8")
    src_files = []
    if args.prompt_file is not None:
        src_files.append(pfp_record_builder._rel_path(args.prompt_file, REPO_ROOT))
    src_files.extend([
        pfp_record_builder._rel_path(response_path, REPO_ROOT),
        pfp_record_builder._rel_path(receipt_path, REPO_ROOT),
    ])
    record = pfp_record_builder.build_direct_record(
        args.name,
        prompt_text,
        saved_response_text,
        saved_receipt,
        prompt_id=args.prompt_id,
        generation_id=args.generation_id,
        family_name=args.family_name,
        system_prompt=args.system,
        source_files=src_files,
    )
    pfp_record_builder.write_combined_record(record, PFP_DATA_DIR / f"{args.name}.md")
    print(f"Completed in {elapsed:.2f}s", flush=True)
    print(f"Response saved: {response_path}", flush=True)
    print(f"Receipt saved:  {receipt_path}", flush=True)
    return 0 if response.status == "completed" else 1


if __name__ == "__main__":
    sys.exit(main())
