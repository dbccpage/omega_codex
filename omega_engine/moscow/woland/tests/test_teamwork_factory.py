"""Exercise the public composition boundary without a model or native runtime."""

import hashlib
from importlib.resources import files

import pytest

from omega_engine_woland.infrastructure import teamwork_retinue
from omega_engine_woland.tests.teamwork_support import fixture_acceptance
from omega_engine_woland.use_cases.teamwork import (
    RETINUE_ROLE_ORDER,
    HostAcceptanceRequirement,
    next_action,
)


def test_public_factory_binds_packaged_bytes_and_all_roles_without_dispatch():
    raw = files("omega_engine_woland").joinpath(
        "the_master_and_margarita", "wolands_retinue.yaml").read_bytes()
    run = teamwork_retinue.create_teamwork_run("Inspect an actual candidate", run_id="factory-test",
        acceptance_check=fixture_acceptance())
    assert run.schema_version == "omega.woland.teamwork.v4"
    assert run.executor == "ide"
    assert run.observations == ()
    assert run.provider_binding is None
    assert run.retinue_plan.source_sha256 == hashlib.sha256(raw).hexdigest()
    assert tuple(step.role_id for step in run.retinue_plan.steps) == RETINUE_ROLE_ORDER
    assert run.retinue_coverage["missing"] == list(RETINUE_ROLE_ORDER)
    assert next_action(run).communication == "deterministic"
    assert next_action(run).role_id == "hella"


@pytest.mark.parametrize("version", ["1", "null", "true", '" "', '" 0.6.0"'])
def test_loader_does_not_coerce_invalid_version_values(monkeypatch, version):
    _replace_resource(monkeypatch, f"version: {version}\norchestrator_mode: NATIVE\ncharacters: []\n")
    with pytest.raises(ValueError, match="RETINUE_VERSION_INVALID"):
        teamwork_retinue.load_retinue_plan()


@pytest.mark.parametrize("raw", [
    "version: '0.6.0'\nversion: '0.7.0'\ncharacters: []\n",
    "version: '0.6.0'\ncharacters: [{name: First, name: Second}]\n",
])
def test_loader_rejects_duplicate_keys_at_every_depth(monkeypatch, raw):
    _replace_resource(monkeypatch, raw)
    with pytest.raises(ValueError, match="RETINUE_DUPLICATE_KEY"):
        teamwork_retinue.load_retinue_plan()


@pytest.mark.parametrize("mode", ["ROUTED", "native", "null"])
def test_loader_requires_native_default_policy(monkeypatch, mode):
    _replace_resource(monkeypatch, f"version: '0.6.0'\norchestrator_mode: {mode}\ncharacters: []\n")
    with pytest.raises(ValueError, match="RETINUE_ORCHESTRATOR_REQUIRED"):
        teamwork_retinue.load_retinue_plan()


def test_explicit_remote_selection_remains_unbound():
    run = teamwork_retinue.create_teamwork_run("Bounded remote task", executor="openrouter",
        acceptance_check=fixture_acceptance())
    assert run.executor == "openrouter"
    assert run.provider_binding is None
    assert run.observations == ()
    assert run.work_status == "pending_host"


def test_factory_cannot_disable_the_last_required_contribution():
    with pytest.raises(ValueError, match="RETINUE_LEARNING_REQUIRED"):
        teamwork_retinue.create_teamwork_run("Do the task", learn_after_run=False,
            acceptance_check=fixture_acceptance())


def test_missing_acceptance_fails_before_even_loading_roster(monkeypatch):
    monkeypatch.setattr(teamwork_retinue, "load_retinue_plan", lambda: pytest.fail("Loaded before admission"))
    with pytest.raises(ValueError, match="ACCEPTANCE_BINDING_REQUIRED"):
        teamwork_retinue.create_teamwork_run("An original task")


def test_factory_retains_independent_acceptance_without_executing_it():
    requirement = HostAcceptanceRequirement(source_id="a" * 64,
        checker_id="operator.acceptance.v1", operation=("actual-checker", "--scoped"))
    run = teamwork_retinue.create_teamwork_run("Solve the task", acceptance_check=requirement)
    assert run.acceptance_check == requirement
    assert run.observations == ()
    assert run.provider_binding is None


def _replace_resource(monkeypatch, raw):
    class Resource:
        def joinpath(self, *parts):
            return self

        def read_bytes(self):
            return raw.encode("utf-8")

    monkeypatch.setattr(teamwork_retinue, "files", lambda package: Resource())
