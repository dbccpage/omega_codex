"""The public skill CLI refuses unbound output routes before native persistence."""

import pytest

from omega_engine_operating_system.adapters.intelligence_custody.ic_migration import (
    MigrationInventory,
)
from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import (
    CONTROL,
    json_bytes,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_woland.entrypoints import cli


@pytest.mark.parametrize("active", [False, True])
def test_skill_cli_storage_projection(tmp_path, monkeypatch, active):
    if active:
        inv = MigrationInventory(str(tmp_path), "dbccpage/the_symbol_game", "a" * 40, (), (), ())
        control = tmp_path / CONTROL
        control.mkdir(parents=True)
        (control / "inventory.json").write_bytes(inv.bytes)
        (control / "activation.json").write_bytes(
            json_bytes(
                {
                    "schema": "omega.ic.activation.v1",
                    "state": "ACTIVATED",
                    "authority_effect": "None",
                    "repository_root": str(tmp_path),
                    "source_revision": "a" * 40,
                    "inventory_sha256": inv.digest,
                }
            )
        )
    novella = tmp_path / "novella.md"
    novella.write_text("bounded skill run\n", encoding="utf-8")
    monkeypatch.setattr(cli, "try_resolve_intelligence_repo_root", lambda: Ok(tmp_path))
    seen = []

    def persist(output, **kwargs):
        seen.append(output)
        return Err(Refusal("FIXTURE_STOP", "projection observer", "test"))

    monkeypatch.setattr(cli, "persist_skill_run", persist)
    assert (
        cli.main(
            [
                "persist-run",
                "--objective",
                "bounded",
                "--novella",
                str(novella),
                "--verdict",
                "OPEN_RESIDUAL",
                "--no-digest",
            ]
        )
        == 2
    )
    assert seen == [tmp_path / "_ic/woland"]


def test_invalid_activation_skill_cli_never_calls_writer(tmp_path, monkeypatch, capsys):
    control = tmp_path / CONTROL
    control.mkdir(parents=True)
    (control / "activation.json").write_bytes(b"{}")
    novella = tmp_path / "novella.md"
    novella.write_text("bounded\n", encoding="utf-8")
    monkeypatch.setattr(cli, "try_resolve_intelligence_repo_root", lambda: Ok(tmp_path))
    monkeypatch.setattr(
        cli,
        "persist_skill_run",
        lambda *args, **kwargs: pytest.fail("invalid route reached writer"),
    )
    assert (
        cli.main(
            [
                "persist-run",
                "--objective",
                "bounded",
                "--novella",
                str(novella),
                "--verdict",
                "OPEN_RESIDUAL",
                "--no-digest",
            ]
        )
        == 2
    )
    assert "ACTIVATION_INVALID" in capsys.readouterr().err
