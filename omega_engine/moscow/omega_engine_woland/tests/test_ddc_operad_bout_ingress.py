"""The alternate DDC bout entrypoint cannot bypass live instruction ingress."""

from pathlib import Path

from omega_engine_woland.entrypoints.run_ddc_operad_bout import run_bout_and_parse_operad


def test_nonfixture_ddc_bout_refuses_before_runtime_or_output(
    tmp_path: Path, capsys
) -> None:
    result = run_bout_and_parse_operad(
        "Check a typed DDC plan",
        task_key="ddc_ingress_refusal",
        repo_root=tmp_path,
        output_dir=tmp_path / "_intelligence",
        fixture_mode=False,
    )

    assert result == 2
    assert "INSTRUCTION_INGRESS_UNBOUND" in capsys.readouterr().err
    assert not (tmp_path / "_intelligence" / "_woland" / "runs").exists()


def test_real_fixture_bundle_does_not_claim_structural_success_when_undecided(tmp_path, monkeypatch, capsys):
    from omega_engine_woland.entrypoints import run_ddc_operad_bout as module

    def no_registration(*args, **kwargs):
        raise AssertionError("unmeasured structure reached operad registration")

    monkeypatch.setattr(module, "DdcOperadParser", no_registration)
    result = module.run_bout_and_parse_operad("Finite structural control", "structural-hold",
        repo_root=tmp_path, fixture_mode=True)
    assert result in (1, 2)
    output = capsys.readouterr().out
    assert "STRUCTURE_UNVERIFIED" in output or "STRUCTURE_VIOLATED" in output
    assert "SUCCESS:" not in output
