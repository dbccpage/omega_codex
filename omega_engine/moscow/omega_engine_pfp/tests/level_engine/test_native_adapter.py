"""The native Level Engine seam: typed refusals, no Python fallback. AuthorityEffect: None."""

from __future__ import annotations

import os
from collections.abc import Iterator
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

from omega_engine_pfp.infrastructure.level_engine.host import native_port as native
from omega_engine_pfp.infrastructure.level_engine.host.context import ContextRefusal
from omega_engine_pfp.infrastructure.level_engine.host.native_adapter import RustLevelEngine

EMBARGO_DIGEST = "f71756beac69fb9b2c3181331ed56f99db6f7adf472dfe9d0d0be1e3cdb346a4"


class _Host:
    def __init__(self, response: Any) -> None:
        self.response = response
        self.requests: list[tuple[str, Any, str]] = []

    def invoke_runtime_with_file(self, action: str, payload: Any, *, file_action: str) -> Any:
        self.requests.append((action, payload, file_action))
        return self.response


@pytest.fixture
def restore_native() -> Iterator[None]:
    previous = native._NATIVE
    yield
    native.register_native(previous)


def test_no_registered_adapter_is_a_typed_refusal(restore_native: None) -> None:
    native.register_native(None)
    with pytest.raises(ContextRefusal) as refusal:
        native.check("collected", stdout="")
    assert refusal.value.code == "LEVEL_ENGINE_NATIVE_UNAVAILABLE"


def test_an_engine_refusal_keeps_its_code(restore_native: None) -> None:
    host = _Host(SimpleNamespace(value={"success": False, "error": "RR-PIN: arcs.py does not match its pin"}))
    native.register_native(RustLevelEngine(host))
    with pytest.raises(native.NativeRefusal) as refusal:
        native.check("checker_pin", path="arcs.py", sha256="sha256:00")
    assert (refusal.value.code, refusal.value.detail) == ("RR-PIN", "arcs.py does not match its pin")
    assert host.requests == [("level_engine", {"family": "check", "op": "checker_pin", "path": "arcs.py",
                                                "sha256": "sha256:00"}, "level_engine_file")]


@pytest.mark.parametrize("response", [
    SimpleNamespace(error=SimpleNamespace(code="HOST_BINARY_NOT_FOUND", message="absent")),
    SimpleNamespace(value={"success": False, "error": "unsupported runtime action: level_engine"}),
    SimpleNamespace(value={"success": False, "error": "UNKNOWN_LEVEL_ENGINE_FAMILY: other"}),
    SimpleNamespace(value={"success": True}),
])
def test_a_host_failure_is_unavailable_never_a_fallback(restore_native: None, response: Any) -> None:
    native.register_native(RustLevelEngine(_Host(response)))
    with pytest.raises(ContextRefusal) as refusal:
        native.check("collected", stdout="")
    assert refusal.value.code == "LEVEL_ENGINE_NATIVE_UNAVAILABLE"
    assert not isinstance(refusal.value, native.NativeRefusal)


_HOST = os.environ.get("OMEGA_SYMBOL_GAME_HOST")
needs_host = pytest.mark.skipif(not (_HOST and Path(_HOST).is_file()), reason="OMEGA_SYMBOL_GAME_HOST is not built")


@needs_host
def test_the_host_answers_the_gate_decisions(restore_native: None) -> None:
    native.register_native(RustLevelEngine())
    assert native.check("collected", stdout="a.py: 3\nb.py: 4\n") == 7
    assert native.check("collected", stdout="12 tests collected in 0.1s\n") == 12
    totals = {"covered_lines": 2, "num_statements": 3, "covered_branches": 0, "num_branches": 0}
    answer = native.check("tests", codes=[0], count=90, totals=totals)
    assert answer == {"passed": False, "lines": [
        "  collected 90 tests (minimum 90); line 66.67% (minimum 95.0); branch 0.00% (minimum 95.0)"]}
    assert native.check("summary", results=[["pins", True], ["lean", False]]) == {
        "exit": 1, "lines": ["  PASS  pins", "  FAIL  lean"]}
    assert native.check("inject_row", exit_injected=1, exit_recovered=0, expected_code="RR-PIN",
                        injected_output="PIN FAIL (RR-PIN)", recovered_output="PIN OK") == {
        "fired": True, "recovered": True}


@needs_host
def test_the_host_pins_the_embargo_digest(restore_native: None) -> None:
    from omega_engine_pfp.infrastructure.level_engine.host.research_engine.guards import EMBARGO_LIST

    native.register_native(RustLevelEngine())
    listed = [list(e) for e in EMBARGO_LIST]
    assert native.check("embargo_digest", embargo_list=listed) == EMBARGO_DIGEST
    assert native.check("embargo", embargo_list=listed[:-1], sources=[])["lines"][0] == (
        "  EMBARGO LIST DRIFT: the pinned digest does not match")


@needs_host
def test_the_host_reads_a_checker_answer(restore_native: None) -> None:
    native.register_native(RustLevelEngine())
    def answer(text: bytes, code: int = 0) -> Any:
        return native.check("checker_output", stdout_hex=text.hex(), returncode=code)

    assert answer(b'{"verdict": "PASS"}') == ["ACCEPT", None]
    assert answer(b'{"verdict": "REFUSED", "code": 7}') == ["REFUSE", "7"]
    assert answer(b'{"verdict": "PASS"}', 1) == ["ERROR", None]
    assert answer(b"not json") == ["ERROR", None]
    assert answer(b'[1]') == ["ERROR", None]
