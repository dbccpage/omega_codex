#!/usr/bin/env python3
"""Provider channel census: every direct path to a model provider in tracked Python.

AuthorityEffect: None. The gate reports findings; it grants no standing.

Rule (wo_004, plan of 2026-11-17): a model request leaves anomalon only as a
PFP-prepared turn. In Rust that is checked at the socket
(``VerifiedHttpClient::post_with_status`` runs ``verify_pfp_post``). In Python
this census pins, per tracked ``*.py`` file, every use that could open a
direct provider channel, so a new one fails at review unless Jeremy widens the
pin. It is repository-wide, tests included (D-wo_004-3 option A). The two
older gates scoped to ``omega_engine_woland`` stay as they are:
``omega_engine/moscow/symbol_game/infrastructure/architecture_fitness.py``
(``woland_pfp_route_violations``) and
``omega_engine/moscow/woland/tests/spine/test_llm_mediation.py``.

Kinds, counted with ``ast`` (a comment or a bare word is not a use):

  sdk:<module>   ``import`` / ``from`` of a provider SDK or third-party HTTP
                 client (``SDK_MODULES``) or a submodule of one
  raw:<module>   ``import`` / ``from`` of a stdlib HTTP client (``RAW_MODULES``)
  host:<host>    a string constant containing a provider host (``HOSTS``)

One import statement counts each kind once. One string constant counts each
host once.

The contract ``provider_channel_contract.json`` has one entry per file::

  "files": {"<path>": {"kinds": {"<kind>": <count>}, "class": "<CLASS>", "reason": "..."}}

``class`` is one of ``CLASSES``. The census must match exactly.

Findings (each fails the gate):

  NEW_CHANNEL <path> <kind>      the file uses a kind more often than pinned
  STALE_CHANNEL <path> <kind>    the pin is above what the file uses; run ``--shrink``
  ENTRY_MALFORMED <path>         an entry lacks kinds, a known class or a reason
  UNPARSEABLE <path>             the file does not parse; it is not skipped
  CHANNEL_WIDENED <path> <kind>  against ``--base``, the contract lists a file
                                 or a count above the base revision's contract.
                                 Only ``--approve-widening`` passes it, and
                                 only with Jeremy's go quoted in the PR body.

Usage::

    python -m omega_engine_operations.use_cases.cicd.provider_channel_gate --repo-root . --base origin/main
    ... --report     # list every counted file
    ... --shrink     # lower pins to what the tree uses, drop empty entries (never raises, never adds)

Exit status: 0 clean, 1 findings, 2 usage or contract error.
"""

from __future__ import annotations

import argparse
import ast
import json
import subprocess
import sys
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import urlsplit

SCHEMA = "omega.provider_channel_contract.v1"
CONTRACT_REL = "omega_engine_operations/use_cases/cicd/provider_channel_contract.json"

SDK_MODULES = (
    "anthropic",
    "openai",
    "httpx",
    "requests",
    "aiohttp",
    "urllib3",
    "groq",
    "cerebras",
    "mistralai",
    "cohere",
    "litellm",
    "google.generativeai",
    "google.genai",
)
RAW_MODULES = ("urllib.request", "http.client")


def _openrouter_hostname() -> str:
    """Read the canonical endpoint without importing a live provider adapter."""
    owner = (
        Path(__file__).resolve().parents[3]
        / "omega_engine/moscow/woland/infrastructure/providers/openai_compat.py"
    )
    module = ast.parse(owner.read_bytes(), filename=str(owner))
    endpoints = [
        statement.value
        for statement in module.body
        if isinstance(statement, ast.Assign)
        and any(
            isinstance(target, ast.Name) and target.id == "OPENROUTER_BASE_URL"
            for target in statement.targets
        )
    ]
    if (len(endpoints) != 1 or not isinstance(endpoints[0], ast.Constant)
            or not isinstance(endpoints[0].value, str)):
        raise ValueError("expected one literal OpenRouter endpoint in its canonical owner")
    hostname = urlsplit(endpoints[0].value).hostname
    if not hostname:
        raise ValueError("canonical OpenRouter endpoint has no hostname")
    return hostname


HOSTS = (
    "api.anthropic.com",
    "api.openai.com",
    _openrouter_hostname(),
    "api.groq.com",
    "api.cerebras.ai",
    "generativelanguage.googleapis.com",
)
CLASSES = (
    "RELAY_MEDIATED",
    "OUTSIDE_WOLAND_SCRIPT",
    "NON_MODEL_HTTP",
    "LOCAL_MODEL_OUTSIDE_REACH",
    "ARCHIVED_REVIEW_CODE",
    "TEST_ONLY",
    "CENSUS_DEFINITION",
)
KINDS = (
    tuple(f"sdk:{m}" for m in SDK_MODULES)
    + tuple(f"raw:{m}" for m in RAW_MODULES)
    + tuple(f"host:{h}" for h in HOSTS)
)


class ContractError(Exception):
    """The contract or the repository cannot be read; exit 2."""


@dataclass(frozen=True)
class Finding:
    code: str
    path: str
    kind: str = ""
    detail: str = ""

    def line(self) -> str:
        head = " ".join(p for p in (self.code, self.path, self.kind) if p)
        return f"{head} ({self.detail})" if self.detail else head


# --------------------------------------------------------------------------- counting


def _module_kind(name: str) -> str | None:
    for prefix, modules in (("sdk", SDK_MODULES), ("raw", RAW_MODULES)):
        for module in modules:
            if name == module or name.startswith(module + "."):
                return f"{prefix}:{module}"
    return None


def _import_kinds(node: ast.Import | ast.ImportFrom) -> set[str]:
    if isinstance(node, ast.Import):
        names = [alias.name for alias in node.names]
    elif node.level or node.module is None:
        return set()
    else:
        names = [node.module] + [f"{node.module}.{alias.name}" for alias in node.names]
    return {kind for kind in map(_module_kind, names) if kind}


def count_uses(source: str) -> dict[str, int]:
    """Count provider uses in one Python source. Raises ``SyntaxError`` if it does not parse."""
    counts: dict[str, int] = {}
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            found = _import_kinds(node)
        elif isinstance(node, ast.Constant) and isinstance(node.value, str):
            found = {f"host:{h}" for h in HOSTS if h in node.value}
        else:
            continue
        for kind in found:
            counts[kind] = counts.get(kind, 0) + 1
    return dict(sorted(counts.items()))


def tracked_python_files(root: Path) -> list[str]:
    result = subprocess.run(
        ["git", "ls-files", "-z", "--", "*.py"], cwd=root, capture_output=True, check=False
    )
    if result.returncode != 0:
        raise ContractError(f"git ls-files failed: {result.stderr.decode(errors='replace').strip()}")
    return sorted(p for p in result.stdout.decode().split("\0") if p)


def scan(root: Path, files: Iterable[str]) -> tuple[dict[str, dict[str, int]], list[str]]:
    """Census per file, and the files that do not parse. A tracked file missing on disk is skipped:
    it has no source to count, and its pin then shows as stale."""
    usage: dict[str, dict[str, int]] = {}
    unparseable: list[str] = []
    for rel in files:
        path = root / rel
        if not path.is_file():
            continue
        try:
            found = count_uses(path.read_text(encoding="utf-8"))
        except (SyntaxError, ValueError, UnicodeDecodeError):
            unparseable.append(rel)
            continue
        if found:
            usage[rel] = found
    return usage, unparseable


# --------------------------------------------------------------------------- contract


def load_contract_text(text: str, origin: str) -> dict:
    try:
        data = json.loads(text)
    except json.JSONDecodeError as exc:
        raise ContractError(f"{origin}: not JSON ({exc})") from exc
    if not isinstance(data, dict) or data.get("schema") != SCHEMA:
        raise ContractError(f"{origin}: schema is not {SCHEMA}")
    if data.get("authority_effect") != "None":
        raise ContractError(f"{origin}: authority_effect must be \"None\"")
    if not isinstance(data.get("files"), dict):
        raise ContractError(f"{origin}: missing object 'files'")
    return data


def load_contract(root: Path) -> dict:
    path = root / CONTRACT_REL
    if not path.is_file():
        raise ContractError(f"{CONTRACT_REL} is missing")
    return load_contract_text(path.read_text(encoding="utf-8"), CONTRACT_REL)


def base_contract(root: Path, base: str) -> dict | None:
    """The contract at the merge base of ``base`` and HEAD, or None if it did not exist there."""
    merge = subprocess.run(
        ["git", "merge-base", base, "HEAD"], cwd=root, capture_output=True, text=True, check=False
    )
    if merge.returncode != 0:
        raise ContractError(f"git merge-base {base} HEAD failed: {merge.stderr.strip()}")
    show = subprocess.run(
        ["git", "cat-file", "-p", f"{merge.stdout.strip()}:{CONTRACT_REL}"],
        cwd=root, capture_output=True, text=True, check=False,
    )
    if show.returncode != 0:
        return None
    return load_contract_text(show.stdout, f"{base}:{CONTRACT_REL}")


def entry_kinds(entry: object) -> dict[str, int]:
    """The valid kind counts of an entry; anything else is dropped (and reported malformed)."""
    kinds = entry.get("kinds") if isinstance(entry, dict) else None
    if not isinstance(kinds, dict):
        return {}
    return {
        k: n for k, n in kinds.items()
        if k in KINDS and isinstance(n, int) and not isinstance(n, bool) and n > 0
    }


def entry_is_well_formed(entry: object) -> bool:
    if not isinstance(entry, dict) or set(entry) != {"kinds", "class", "reason"}:
        return False
    kinds = entry["kinds"]
    reason = entry["reason"]
    return (
        isinstance(kinds, dict)
        and bool(kinds)
        and entry_kinds(entry) == kinds
        and entry["class"] in CLASSES
        and isinstance(reason, str)
        and bool(reason.strip())
    )


# --------------------------------------------------------------------------- checks


def check_census(contract: Mapping, usage: Mapping[str, Mapping[str, int]]) -> list[Finding]:
    findings: list[Finding] = []
    files: Mapping[str, object] = contract["files"]
    for path in sorted(set(files) | set(usage)):
        pinned = entry_kinds(files.get(path))
        found = usage.get(path, {})
        for kind in sorted(set(pinned) | set(found)):
            have, allow = found.get(kind, 0), pinned.get(kind, 0)
            if have > allow:
                findings.append(Finding("NEW_CHANNEL", path, kind, f"found {have}, pinned {allow}"))
            elif have < allow:
                findings.append(Finding("STALE_CHANNEL", path, kind, f"found {have}, pinned {allow}"))
    return findings


def check_shape(contract: Mapping) -> list[Finding]:
    return [
        Finding("ENTRY_MALFORMED", path, detail="needs non-empty kinds, a class in CLASSES and a reason")
        for path, entry in sorted(contract["files"].items())
        if not entry_is_well_formed(entry)
    ]


def check_widening(old: Mapping | None, new: Mapping, approve: bool) -> list[Finding]:
    if old is None or approve:
        return []
    findings: list[Finding] = []
    for path, entry in sorted(new["files"].items()):
        before = entry_kinds(old["files"].get(path))
        for kind, count in sorted(entry_kinds(entry).items()):
            if count > before.get(kind, 0):
                findings.append(Finding(
                    "CHANNEL_WIDENED", path, kind, f"base {before.get(kind, 0)}, now {count}"
                ))
    return findings


def run_checks(
    root: Path, base: str | None, approve: bool
) -> tuple[list[Finding], dict[str, dict[str, int]]]:
    usage, unparseable = scan(root, tracked_python_files(root))
    contract = load_contract(root)
    findings = [Finding("UNPARSEABLE", rel) for rel in unparseable]
    findings += check_shape(contract)
    findings += check_census(contract, usage)
    if base:
        findings += check_widening(base_contract(root, base), contract, approve)
    return findings, usage


def shrunk_contract(contract: Mapping, usage: Mapping[str, Mapping[str, int]]) -> dict:
    """Lower each pin to what the file uses and drop empty entries. Never raises, never adds."""
    files: dict[str, object] = {}
    for path, entry in contract["files"].items():
        if not isinstance(entry, dict):
            files[path] = entry
            continue
        found = usage.get(path, {})
        lowered = {k: min(n, found.get(k, 0)) for k, n in entry_kinds(entry).items()}
        lowered = {k: n for k, n in sorted(lowered.items()) if n > 0}
        if lowered:
            files[path] = {**entry, "kinds": lowered}
    return {**contract, "files": dict(sorted(files.items()))}


def write_contract(root: Path, contract: Mapping) -> None:
    text = json.dumps(contract, indent=2, ensure_ascii=False) + "\n"
    (root / CONTRACT_REL).write_bytes(text.encode("utf-8"))


# --------------------------------------------------------------------------- cli


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="provider_channel_gate", description=__doc__.split("\n")[0])
    parser.add_argument("--repo-root", type=Path, default=Path.cwd())
    parser.add_argument("--base", help="compare the contract with this revision's merge base")
    parser.add_argument("--report", action="store_true", help="print the census for every file")
    parser.add_argument("--shrink", action="store_true", help="lower stale pins, then check")
    parser.add_argument("--approve-widening", action="store_true",
                        help="Jeremy only: accept new or larger entries against --base")
    return parser


def main(argv: Iterable[str] | None = None) -> int:
    args = _parser().parse_args(list(argv) if argv is not None else None)
    root = args.repo_root.resolve()
    try:
        if args.shrink:
            usage, _ = scan(root, tracked_python_files(root))
            write_contract(root, shrunk_contract(load_contract(root), usage))
        findings, usage = run_checks(root, args.base, args.approve_widening)
    except ContractError as exc:
        print(f"provider_channel_gate: CONTRACT_ERROR {exc}", file=sys.stderr)
        return 2
    if args.report:
        for path, found in sorted(usage.items()):
            print(f"  {path}: " + ", ".join(f"{k}={n}" for k, n in found.items()))
    for finding in findings:
        print(finding.line())
    status = "FAIL" if findings else "PASS"
    print(f"provider_channel_gate: {status}; {len(usage)} tracked Python files use a provider channel")
    return 1 if findings else 0


if __name__ == "__main__":
    raise SystemExit(main())
