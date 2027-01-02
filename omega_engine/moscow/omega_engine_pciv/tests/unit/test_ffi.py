"""Unit tests for omega_engine_prompt_civilization FFI seam and public exports.

AuthorityEffect: None.
"""

from pathlib import Path

import pytest

import omega_engine_prompt_civilization as pc
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_prompt_civilization.ffi import (
    RustPromptCivilizationHost,
    RustPromptWorkbenchHost,
    RustSymbolGameHost,
    find_omega_symbol_game_binary,
    get_default_host,
)


def test_find_omega_symbol_game_binary():
    bin_path = find_omega_symbol_game_binary()
    assert isinstance(bin_path, Path)
    assert bin_path.is_file()
    assert "omega_symbol_game" in bin_path.name


def test_find_binary_raises_when_missing(monkeypatch):
    from omega_engine_operating_system.adapters.rust_host import ffi as native_host

    def _mock_locate():
        return Err(Refusal(code="HOST_BINARY_NOT_FOUND", message="Binary not located"))

    monkeypatch.setattr(native_host, "locate_host_binary", _mock_locate)
    with pytest.raises(FileNotFoundError, match="HOST_BINARY_NOT_FOUND"):
        find_omega_symbol_game_binary()


def test_host_hierarchy_and_singleton():
    host1 = get_default_host()
    host2 = get_default_host()
    assert host1 is host2
    assert isinstance(host1, RustPromptCivilizationHost)
    assert isinstance(host1, RustPromptWorkbenchHost)
    assert isinstance(host1, RustSymbolGameHost)
    assert issubclass(RustSymbolGameHost, RustPromptCivilizationHost)
    assert issubclass(RustSymbolGameHost, RustPromptWorkbenchHost)


def test_civilization_host_invocation():
    host = RustPromptCivilizationHost()
    assert host.binary_path.is_file()

    # Native interrogation roundtrip
    res = host.interrogate("Clean mathematical specification.")
    assert isinstance(res, Ok)
    assert res.value.get("success") is True
    outcome = res.value["result"]["outcome"]["value"]
    assert outcome["is_refused"] is False
    assert outcome["status"] == "PROCEED"


def test_workbench_host_invocation():
    host = RustPromptWorkbenchHost()
    assert host.binary_path.is_file()

    # Native ops catalogue roundtrip
    res = host.ops_catalogue()
    assert isinstance(res, Ok)
    assert res.value.get("success") is True
    outcome = res.value["result"]["outcome"]
    assert outcome["catalog_version"] in ("2", "3")
    assert any(op.get("name") == "extract_supplied_facts" for op in outcome["operations"])


def test_package_exports_parity():
    assert pc.RustPromptCivilizationHost is RustPromptCivilizationHost
    assert pc.RustPromptWorkbenchHost is RustPromptWorkbenchHost
    assert pc.RustSymbolGameHost is RustSymbolGameHost
    assert pc.find_omega_symbol_game_binary is find_omega_symbol_game_binary
    assert pc.get_default_host is get_default_host

    # Invariants in __all__ and _EXPORTS
    for symbol in (
        "RustPromptCivilizationHost",
        "RustPromptWorkbenchHost",
        "RustSymbolGameHost",
        "find_omega_symbol_game_binary",
        "get_default_host",
    ):
        assert symbol in pc.__all__
        assert symbol in pc._EXPORTS
