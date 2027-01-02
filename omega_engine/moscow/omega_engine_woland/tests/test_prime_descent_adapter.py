"""Targeted tests for PrimeDescentAdapter, NullPrimeDescentAdapter, and run-descent CLI command.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import pytest

from omega_engine_pfp.ffi import RustSymbolGameHost, get_default_host
from omega_engine_woland.domain.evidence import MeasurementStatus, PrimeDescentReceiptV1
from omega_engine_woland.domain.network import Network
from omega_engine_woland.domain.ports import NullPrimeDescentAdapter, PrimeDescentPort
from omega_engine_woland.entrypoints.cli import main
from omega_engine_woland.infrastructure.prime_descent_adapter import PrimeDescentAdapter
from omega_engine_woland.runtime import build_prime_descent_adapter


def _make_triangle_network() -> Network:
    """Standard 3-cycle triangle network with 1 face."""
    return Network(
        nodes=(0, 1, 2),
        edges=((0, 1), (1, 2), (2, 0)),
        faces=((0, 1, 2),),
    )


def _get_live_host_or_none() -> RustSymbolGameHost | None:
    try:
        return get_default_host()
    except Exception:
        return None


def test_null_adapter_contract() -> None:
    """NullPrimeDescentAdapter always returns honest NOT_MEASURED."""
    adapter = NullPrimeDescentAdapter()
    assert isinstance(adapter, PrimeDescentPort)
    network = _make_triangle_network()
    res = adapter.execute_descent(
        run_id="null_run_01",
        carrier_network=network,
        initial_cochain=[-2, 1, 1],
    )
    assert res.is_ok
    receipt = res.unwrap()
    assert isinstance(receipt, PrimeDescentReceiptV1)
    assert receipt.status is MeasurementStatus.NOT_MEASURED
    assert not receipt.is_measured
    assert not receipt.is_terminalized()
    assert "No prime descent coordinator" in receipt.reason


def test_prime_descent_adapter_offline_graceful() -> None:
    """PrimeDescentAdapter with host=None returns honest NOT_MEASURED."""
    class DummyMissingHost:
        def __init__(self) -> None:
            pass

    adapter = PrimeDescentAdapter(host=None)
    # Monkeypatch get_host to return None to test offline isolation
    adapter.get_host = lambda: None  # type: ignore[assignment]
    network = _make_triangle_network()
    res = adapter.execute_descent(
        run_id="offline_run_01",
        carrier_network=network,
        initial_cochain=[-2, 1, 1],
    )
    assert res.is_ok
    receipt = res.unwrap()
    assert receipt.status is MeasurementStatus.NOT_MEASURED
    assert "NATIVE_HOST_UNAVAILABLE" in receipt.reason


def test_prime_descent_adapter_inexact_fraction_refusal() -> None:
    """Non-integer rational cochain is rejected with honest NOT_MEASURED."""
    host = _get_live_host_or_none()
    adapter = PrimeDescentAdapter(host=host)
    network = _make_triangle_network()
    res = adapter.execute_descent(
        run_id="inexact_run_01",
        carrier_network=network,
        initial_cochain={(0, 1): Fraction(1, 2), (1, 2): 1, (2, 0): 0},
    )
    assert res.is_ok
    receipt = res.unwrap()
    assert receipt.status is MeasurementStatus.NOT_MEASURED
    assert "INEXACT_CARRIER_COCHAIN" in receipt.reason


def test_prime_descent_adapter_live_triangle_native() -> None:
    """Live execution against native host on triangle carrier."""
    host = _get_live_host_or_none()
    if host is None:
        pytest.skip("Native Rust symbol game host is not built in this environment")

    adapter = build_prime_descent_adapter(host=host)
    network = _make_triangle_network()
    res = adapter.execute_descent(
        run_id="live_triangle_run_01",
        carrier_network=network,
        initial_cochain=[-2, 1, 1],
        max_steps=32,
    )
    assert res.is_ok
    receipt = res.unwrap()
    assert receipt.status is MeasurementStatus.MEASURED
    assert receipt.is_measured
    assert receipt.terminal_status == "DIAGNOSTIC_ONLY"
    assert receipt.laws_passed is False
    assert not receipt.is_terminalized()
    assert receipt.authority_effect == "None"
    assert "C" in receipt.letters
    assert "R" in receipt.letters
    assert "T" not in receipt.letters
    assert receipt.phi1 == Fraction(0, 1)


def test_prime_descent_adapter_mapping_input() -> None:
    """Live execution accepts dictionary mapping of edge cochains."""
    host = _get_live_host_or_none()
    if host is None:
        pytest.skip("Native Rust symbol game host is not built in this environment")

    adapter = build_prime_descent_adapter(host=host)
    network = _make_triangle_network()
    res = adapter.execute_descent(
        run_id="live_mapping_run_01",
        carrier_network=network,
        initial_cochain={(0, 1): -2, (1, 2): 1, (2, 0): 1},
        max_steps=32,
    )
    assert res.is_ok
    receipt = res.unwrap()
    assert receipt.status is MeasurementStatus.MEASURED
    assert receipt.laws_passed is False


def test_cli_run_descent_command(tmp_path: Path) -> None:
    """CLI run-descent subcommand execution and receipt emission."""
    out_file = tmp_path / "descent_receipt.json"
    exit_code = main(
        [
            "run-descent",
            "--triangle",
            "--omega=-2,1,1",
            "--max-steps",
            "16",
            "--output-receipt",
            str(out_file),
        ]
    )
    assert exit_code == 0
    assert out_file.exists()
    payload = json.loads(out_file.read_text(encoding="utf-8"))
    assert payload["authority_effect"] == "None"
    assert payload["status"] in ("MEASURED", "NOT_MEASURED")
    if payload["status"] == "MEASURED":
        assert payload["laws_passed"] is False
        assert "T" not in payload["letters"]


@pytest.mark.parametrize("values", [[0.5, 0, 0], [True, 0, 0], [Fraction(1, 2), 0, 0], [1, 2]])
def test_sequence_cochain_is_never_truncated_or_dispatches(values):
    class NeverHost:
        def prime_descent(self, **kwargs):
            raise AssertionError("invalid cochain reached native host")

    result = PrimeDescentAdapter(host=NeverHost()).execute_descent(
        run_id="negative", carrier_network=_make_triangle_network(), initial_cochain=values,
    )
    assert result.unwrap().status is MeasurementStatus.NOT_MEASURED


def test_adapter_rejects_native_authority_and_identity_substitution():
    from omega_engine_operations.domain.rop.result import Ok

    class ForgedHost:
        def prime_descent(self, **kwargs):
            return Ok({"success": True, "result": {
                "run_id": "different-run", "phi1": "0", "gamma2": "0",
                "letters": "CRT", "terminal_status": "AUTHORIZED",
                "laws_passed": "false", "authority_effect": "None", "b1_over_q": 0,
            }})

    result = PrimeDescentAdapter(host=ForgedHost()).execute_descent(
        run_id="expected", carrier_network=_make_triangle_network(), initial_cochain=[0, 0, 0],
    )
    assert result.unwrap().status is MeasurementStatus.NOT_MEASURED


def test_cli_run_descent_omega_mismatch() -> None:
    """CLI returns exit code 2 on omega dimension mismatch."""
    exit_code = main(
        [
            "run-descent",
            "--triangle",
            "--omega",
            "1,2",  # Triangle has 3 edges!
        ]
    )
    assert exit_code == 2
