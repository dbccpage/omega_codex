"""Isolated JSON adapter for the existing ``auto-review-agents`` skill.

This module is an OEOS executor adapter, not a new audit implementation.  It
loads and runs the canonical skill script from an explicitly supplied repository
root, then returns its diagnostic report as inert bytes.  AuthorityEffect: None.
"""

from __future__ import annotations

import base64
import contextlib
import hashlib
import importlib.util
import io
import json
import sys
from pathlib import Path


def _load_skill_script(repo_root: Path):
    path = (
        repo_root
        / ".agents"
        / "skills"
        / "auto-review-agents"
        / "scripts"
        / "agents_audit.py"
    )
    spec = importlib.util.spec_from_file_location("oewas_live_auto_review_agents", path)
    if spec is None or spec.loader is None:
        raise RuntimeError("canonical auto-review-agents script is unavailable")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return path, module


def _read_request() -> dict:
    envelope = json.loads(sys.stdin.buffer.read().decode("utf-8"))
    if type(envelope) is not dict or set(envelope) != {"inputs"}:
        raise RuntimeError("executor envelope has an invalid shape")
    inputs = envelope["inputs"]
    if type(inputs) is not list or len(inputs) != 1 or type(inputs[0]) is not str:
        raise RuntimeError("auto-review-agents requires one request operand")
    request = json.loads(base64.b64decode(inputs[0], validate=True).decode("utf-8"))
    if request != {"action": "audit_agents"}:
        raise RuntimeError("auto-review-agents request is not admitted")
    return request


def main(argv: list[str]) -> int:
    if len(argv) != 1:
        raise RuntimeError("worker requires one repository root argument")
    repo_root = Path(argv[0]).resolve()
    _read_request()
    script_path, script = _load_skill_script(repo_root)
    stream = io.StringIO()
    with contextlib.redirect_stdout(stream):
        error_count = script.audit_agents(repo_root)
    payload = {
        "schema": "omega.oewas.live-skill.auto-review-agents.receipt.v1",
        "skill_id": "auto-review-agents",
        "script_sha256": "sha256:" + hashlib.sha256(script_path.read_bytes()).hexdigest(),
        "diagnostic_error_count": error_count,
        "report": stream.getvalue(),
        "authority_effect": "None",
    }
    encoded = json.dumps(
        payload,
        ensure_ascii=False,
        sort_keys=True,
        separators=(",", ":"),
        allow_nan=False,
    ).encode("utf-8")
    response = {
        "payload_b64": base64.b64encode(encoded).decode("ascii"),
        "content_type": "application/vnd.omega.oewas.agent-audit+json",
        "diagnostics": ["live-skill-read-only", "authority-effect-none"],
    }
    sys.stdout.write(json.dumps(response, sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main(sys.argv[1:]))
    except Exception as exc:  # noqa: BLE001 - CLI process boundary
        print(f"live skill adapter refused: {type(exc).__name__}", file=sys.stderr)
        raise SystemExit(2)
