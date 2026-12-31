"""Unit tests for anomalon_kernel.courage.cli.

Covers: USAGE constant, main() dispatch for --help, no args,
unknown command, and the crystallize/normalize/ingest/govern handlers.
"""
from __future__ import annotations

import sys

import pytest

from anomalon_kernel.courage.cli import USAGE, main


# ── help / no-args / unknown ────────────────────────────────────


@pytest.mark.unit
def test_main_help(monkeypatch, capsys):
    """--help flag prints USAGE text and returns without error."""
    monkeypatch.setattr(sys, "argv", ["courage", "--help"])
    main()
    captured = capsys.readouterr()
    assert "Usage:" in captured.out


@pytest.mark.unit
def test_main_no_args(monkeypatch, capsys):
    """No arguments prints USAGE text (same as --help)."""
    monkeypatch.setattr(sys, "argv", ["courage"])
    main()
    captured = capsys.readouterr()
    assert "Usage:" in captured.out


@pytest.mark.unit
def test_main_unknown_command(monkeypatch, capsys):
    """An unrecognised command prints an error message including the command name."""
    monkeypatch.setattr(sys, "argv", ["courage", "foobar"])
    main()
    captured = capsys.readouterr()
    assert "Unknown command: foobar" in captured.out


# ── command dispatch ────────────────────────────────────────────


@pytest.mark.unit
def test_main_crystallize_dispatches(monkeypatch):
    """'crystallize' command dispatches to courage.application.crystallize.run."""
    import courage.application.crystallize as mod

    called: dict = {}

    def fake_run(root, flags):
        called["root"] = root
        called["flags"] = flags

    monkeypatch.setattr(mod, "run", fake_run)
    monkeypatch.setattr(sys, "argv", ["courage", "crystallize", "--execute"])
    main()
    assert called.get("flags") == ["--execute"]


@pytest.mark.unit
def test_main_normalize_dispatches(monkeypatch):
    """'normalize' command dispatches to courage.application.normalize.run."""
    import courage.application.normalize as mod

    called: dict = {}

    def fake_run(root, flags):
        called["root"] = root
        called["flags"] = flags

    monkeypatch.setattr(mod, "run", fake_run)
    monkeypatch.setattr(sys, "argv", ["courage", "normalize", "--dry-run", "--file", "x.md"])
    main()
    assert called.get("flags") == ["--dry-run", "--file", "x.md"]


@pytest.mark.unit
def test_main_ingest_dispatches(monkeypatch):
    """'ingest' command dispatches to courage.application.ingest.run."""
    import courage.application.ingest as mod

    called: dict = {}

    def fake_run(root, flags):
        called["root"] = root
        called["flags"] = flags

    monkeypatch.setattr(mod, "run", fake_run)
    monkeypatch.setattr(sys, "argv", ["courage", "ingest", "--dry-run"])
    main()
    assert called.get("flags") == ["--dry-run"]


@pytest.mark.unit
def test_main_govern_dispatches(monkeypatch):
    """'govern' command dispatches to courage.application.govern.run."""
    import courage.application.govern as mod

    called: dict = {}

    def fake_run(root, flags):
        called["root"] = root
        called["flags"] = flags

    monkeypatch.setattr(mod, "run", fake_run)
    monkeypatch.setattr(sys, "argv", ["courage", "govern", "--json"])
    main()
    assert called.get("flags") == ["--json"]
