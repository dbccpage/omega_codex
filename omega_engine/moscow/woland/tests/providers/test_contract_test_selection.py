"""Provider changes select the complete invariant suite and consumer contracts."""

import pytest

from omega_engine_operations.use_cases.cicd import pr_fast_gate as gate


@pytest.mark.parametrize("path", [
    "omega_engine_woland/domain/providers/types.py",
    "omega_engine_operations/domain/rop/result.py",
    "omega_engine_governance/domain/ingress/utf8.py",
    "omega_engine_operating_system/adapters/rust_host/ffi.py",
    "omega_engine/crates_rs/omega_symbol_game/src/port_host.rs",
    *gate.PROVIDER_CONSUMER_TESTS,
])
def test_shared_boundaries_and_named_consumers_trigger_full_contract_scope(path):
    assert gate.provider_contract_change([path])


def test_selection_follows_provider_dependency_instead_of_filename_stem(monkeypatch, tmp_path):
    tracked = ["omega_engine_woland/tests/providers/test_openai_compat_body.py",
               "omega_engine_woland/tests/providers/test_completion_contracts.py"]
    monkeypatch.setattr(gate, "_git", lambda *args: "\n".join(tracked))
    selected, _ = gate.select_tests(tmp_path, ["omega_engine_woland/infrastructure/providers/generation_reconciler.py"])
    assert set(selected) == set(tracked) | set(gate.PROVIDER_CONSUMER_TESTS)


def test_provider_contracts_are_neither_cut_nor_waived_as_base_failures(monkeypatch, tmp_path):
    selected = [f"test_{n}.py" for n in range(45)]
    monkeypatch.setattr(gate, "configure_native_environment", lambda *a: None)
    monkeypatch.setattr(gate, "select_tests", lambda *a: (selected, set()))
    calls = []
    def run(root, path):
        calls.append(path)
        return path, 1 if path == "test_44.py" else 0, "failure"
    monkeypatch.setattr(gate, "_run_pytest", run)
    def no_waiver(*args):
        raise AssertionError("provider invariants must not be waived")
    monkeypatch.setattr(gate, "_failures_on_base", no_waiver)
    result = gate.check_tests(tmp_path, "main", ["omega_engine_woland/domain/providers/types.py"], 1, 2)
    assert result.status == "FAIL" and set(calls) == set(selected)
