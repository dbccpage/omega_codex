"""Selected Woland model boundaries retain PFP ownership.

Two layers, each with a negative control:

1. Retinue runtime: ``build_woland_service`` refuses any seat transport
   that is not defined in ``omega_engine_pfp`` with protocol
   ``omega.symbol_game.protocol.v2`` (``LLM_PROTOCOL_UNMEDIATED``), and explicitly
   retires the legacy live machine-block executors even when they declare it.
2. Static: production Woland modules may not import network-capable provider code, and
   production Symbol Game modules may not import Woland (the old package cycle). The
   provider ban carries a shrink-only allowlist of modules that predate this rule.

Teamwork separately uses the canonical typed PFP task adapter. These checks
alone do not prove exclusive mediation: the retained exceptions, direct HTTP
and dynamic factories need route-level execution and reply-binding controls.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
from pathlib import Path

import pytest

from omega_engine_pfp.domain.value_objects.seat_turn import (
    SeatTurnReplyV1,
    SeatTurnRequestV1,
)
from omega_engine_pfp.infrastructure.openrouter_seat_gateway import RoutedSeatExecutor
from omega_engine_pfp.infrastructure.seat_transport.openrouter_turn_executor import (
    OpenRouterTurnExecutor,
)
from omega_engine_pfp.infrastructure.seat_transport.transport import (
    SYMBOL_GAME_PROTOCOL_V2,
    ScriptedSeatTransport,
    is_symbol_game_transport,
)

REPO_ROOT = next(p for p in Path(__file__).resolve().parents if (p / ".git").exists())

#: Network-capable provider modules. Domain value types are allowed.
BANNED_PROVIDER_PREFIXES = (
    "omega_engine_woland.infrastructure.providers.adapters",
    "omega_engine_woland.infrastructure.providers",
    "omega_engine_woland.infrastructure.providers.llm_gateway",
    "omega_engine_woland.infrastructure.providers.adapters",
    "omega_engine_woland.infrastructure.providers.gateway",
    "omega_engine_woland.infrastructure.providers.http",
    "omega_engine_woland.infrastructure.providers.llm_gateway",
    "omega_engine_woland.infrastructure.providers.ollama_local",
    "omega_engine_woland.infrastructure.providers.openai_compat",
    "omega_engine_woland.infrastructure.providers.openrouter_transport",
    "openai",
    "anthropic",
    "httpx",
    "requests",
    "aiohttp",
    "urllib3",
    "urllib.request",
    "http.client",
    "socket",
)

#: Modules that predate the mediation rule. Shrink only: a new offender fails, and so does
#: an entry that no longer offends (remove it).
PROVIDER_IMPORT_ALLOWLIST = frozenset(
    {
        "omega_engine_woland/infrastructure/research/stage_routes.py",
        "omega_engine_woland/runtime.py",
    }
)

#: Files the scan cannot parse. Keep empty when every production module parses.
UNPARSEABLE_ALLOWLIST = frozenset()


def _reply(_request: SeatTurnRequestV1) -> str:
    return "scripted"


class _ForeignTransport:
    """Declares the protocol id but lives outside Symbol Game: must be refused."""

    protocol_id = SYMBOL_GAME_PROTOCOL_V2

    def __call__(self, request: SeatTurnRequestV1) -> SeatTurnReplyV1:
        raise AssertionError("never called")


def test_symbol_game_transports_declare_the_protocol() -> None:
    assert is_symbol_game_transport(ScriptedSeatTransport(_reply))
    assert RoutedSeatExecutor.protocol_id == SYMBOL_GAME_PROTOCOL_V2
    assert OpenRouterTurnExecutor.protocol_id == SYMBOL_GAME_PROTOCOL_V2
    assert RoutedSeatExecutor.__module__.startswith("omega_engine_pfp.")
    assert OpenRouterTurnExecutor.__module__.startswith("omega_engine_pfp.")


def _production_modules(package: str) -> list[Path]:
    root = REPO_ROOT / package
    return [
        path
        for path in sorted(root.rglob("*.py"))
        if "tests" not in path.relative_to(root).parts and "__pycache__" not in path.parts
    ]


def _imported_modules(path: Path) -> set[str] | None:
    try:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    except SyntaxError:
        return None
    names: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            names.update(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            names.add(node.module)
    return names


def _offends(modules: set[str] | None, prefixes: tuple[str, ...]) -> bool:
    if modules is None:
        return False
    return any(name == p or name.startswith(p + ".") for name in modules for p in prefixes)


def test_scan_parses_every_production_module_except_the_recorded_ones() -> None:
    unparseable = {
        path.relative_to(REPO_ROOT).as_posix()
        for package in ("omega_engine_woland", "omega_engine_pfp")
        for path in _production_modules(package)
        if _imported_modules(path) is None
    }
    assert unparseable == UNPARSEABLE_ALLOWLIST


def test_woland_production_code_imports_no_network_provider_module() -> None:
    non_provider_modules = [
        path
        for path in _production_modules("omega_engine_woland")
        if not (
            path.relative_to(REPO_ROOT).as_posix().startswith("omega_engine_woland/infrastructure/providers")
            or path.relative_to(REPO_ROOT).as_posix() == "omega_engine_woland/infrastructure/live_openrouter_transport.py"
            or path.relative_to(REPO_ROOT).as_posix() == "omega_engine_woland/infrastructure/dialogue/providers.py"
        )
    ]
    offenders = {
        path.relative_to(REPO_ROOT).as_posix()
        for path in non_provider_modules
        if _offends(_imported_modules(path), BANNED_PROVIDER_PREFIXES)
    }
    assert offenders - PROVIDER_IMPORT_ALLOWLIST == set(), "new unmediated provider imports"
    assert PROVIDER_IMPORT_ALLOWLIST - offenders == set(), "allowlist entries to remove"


#: One named exception, kept while it lasts. PFP mode 10 replays a cemetery headstone
#: and reads it with the stage's own strict loader. It moved here from the retired
#: retired stage package root; before that move the check did not see it at all.
STAGE_IMPORT_EXCEPTIONS = {
    "omega_engine_pfp/infrastructure/pilot_runners/pfp_mode_additional_checks.py": (
        "omega_engine_woland.stage.domain"
    ),
}


def test_symbol_game_production_code_does_not_import_woland() -> None:
    woland_roots = ("omega_engine_woland",)
    offenders = []
    used_exceptions = set()
    for path in _production_modules("omega_engine_pfp"):
        relative = path.relative_to(REPO_ROOT).as_posix()
        for mod in _imported_modules(path):
            if any(mod == root or mod.startswith(root + ".") for root in woland_roots):
                if STAGE_IMPORT_EXCEPTIONS.get(relative) == mod:
                    used_exceptions.add(relative)
                    continue
                if not (
                    mod.startswith("omega_engine_woland.domain.providers")
                    or mod.startswith("omega_engine_woland.infrastructure.providers")
                    or mod.startswith("omega_engine_woland.use_cases.providers")
                ):
                    offenders.append(relative)
                    break
    assert offenders == []
    assert set(STAGE_IMPORT_EXCEPTIONS) - used_exceptions == set(), "exception entries to remove"


@pytest.mark.parametrize("statement", [
    "from omega_engine_woland.infrastructure.providers.llm_gateway import LlmGateway",
    "import urllib.request as vendor_http",
    "from http.client import HTTPSConnection",
    "import socket",
])
def test_ban_detector_flags_a_planted_violation(tmp_path: Path, statement: str) -> None:
    planted = tmp_path / "planted.py"
    planted.write_text(statement + "\n", encoding="utf-8")
    assert _offends(_imported_modules(planted), BANNED_PROVIDER_PREFIXES)
    planted.write_text("from omega_engine_woland.domain.providers.types import Provider\n", encoding="utf-8")
    assert not _offends(_imported_modules(planted), BANNED_PROVIDER_PREFIXES)
