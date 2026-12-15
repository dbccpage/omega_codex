"""Finite CODE-panel gateway wiring and direct-import regression witnesses.

The actual gateway retains its allowlist and budget checks. These tests neither
license an injected object nor establish live-provider or judge execution.
The import guard covers two named source files, not dynamic imports, inherited
package aggregates, the remaining concrete route helpers, or all inward layers.
"""

from __future__ import annotations

import ast
import hashlib
import importlib.util
import json
import subprocess
import sys
import textwrap
from dataclasses import replace
from pathlib import Path

import pytest

from omega_engine_pfp.infrastructure.task_turn import prepare_task_turn

pytestmark = pytest.mark.usefixtures("pfp_prose_fixture")

from omega_engine_woland.domain.providers.budget import fixture_pricing_observation
from omega_engine_woland.domain.providers.types import (
    BudgetExceeded,
    BudgetReceipt,
    CandidateRequest,
    CandidateResponse,
    Provider,
    ProviderConfigError,
)
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.domain.research.protocols import ProposalGatewayPort
from omega_engine_woland.infrastructure.research.stage_routes import (
    resolve_stage_route,
    run_propose_for_route,
)
from omega_engine_woland.use_cases.research.code_panel_driver import (
    CodePanelDriver,
    run_fixture_code_rust_panel,
)

_CODE_PANEL = "omega_engine_woland/use_cases/research/code_panel_driver.py"
_PORT = "omega_engine_woland/domain/research/protocols.py"
_SOURCE_PATHS = (_CODE_PANEL, _PORT)
_PROVIDER_INFRASTRUCTURE = "omega_engine_woland.infrastructure.providers"
_OUTER_LAYERS = {"infrastructure", "use_cases", "entrypoints", "controllers"}


@pytest.fixture
def fixture_route(monkeypatch):
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_PROVIDER", "fixture")
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_MODEL", "fixture-model")


def _deny_hidden_factory(*args, **kwargs):
    raise AssertionError("the CODE panel must not construct a gateway")


@pytest.mark.parametrize("entrypoint", ["driver", "helper"])
def test_explicit_actual_gateway_preserves_budget_and_advisory_receipt(
    tmp_path, monkeypatch, fixture_route, entrypoint
):
    target = tmp_path / "lib.rs"
    original = b"pub fn proposal_target() {}\n"
    target.write_bytes(original)
    gateway = OearsLlmGateway.builtin(budget_microusd=100)
    # This is a real implementation assigned to the port, not a fake adapter or
    # a runtime Protocol admission check. The spy calls through to its method.
    port: ProposalGatewayPort = gateway
    complete = gateway.complete
    calls = []

    def observe_complete(
        request: CandidateRequest,
        *,
        provider: Provider | None = None,
        model: str | None = None,
    ) -> tuple[CandidateResponse, BudgetReceipt]:
        calls.append((request, provider, model))
        return complete(request, provider=provider, model=model)

    monkeypatch.setattr(gateway, "complete", observe_complete)
    monkeypatch.setattr(OearsLlmGateway, "builtin", _deny_hidden_factory)
    system = "oears code panel (SCALE-006); proposal only"
    fingerprint = hashlib.sha256(
        str(target.resolve()).encode("utf-8") + original
    ).hexdigest()
    prompt = (
        "finite proposal"
        if entrypoint == "driver"
        else (
            f"CODE propose for target={target.resolve()} "
            f"fingerprint={fingerprint[:16]} "
            "stage=code_stage_1_rust_propose "
            "skill=techne-code-rust-principal-developer"
        )
    )
    from omega_engine_woland.infrastructure.research.skill_resolution import resolve_skill_source
    from omega_engine_woland.infrastructure.research.stage_routes import (
        code_rust_propose_default_route,
        code_soviet_inspect_route,
    )

    source = resolve_skill_source("techne-code-rust-principal-developer")
    full_system = (
        f"{system}\nSelected current skill package: "
        f"{source['canonical_skill_id']}\n{source['instruction']}"
    )
    assert 0 < len((system + prompt).encode("utf-8")) <= 2_976
    expected_route = code_rust_propose_default_route().to_receipt()
    expected_proposal = {
        "stage_route": dict(expected_route),
        "budget": {
            "model": "fixture-model",
            "cost_microusd": 10,
            "spent_after_microusd": 10,
            "limit_microusd": 100,
            "pricing_observation_digest": fixture_pricing_observation(
                "fixture-model", 1_000, 1_000
            ).observation_digest,
            "pricing_effective_from_utc": "2000-01-01T00:00:00.000000Z",
            "pricing_observed_at_utc": "2000-01-01T00:00:00.000000Z",
            "pricing_stale_after_utc": "9999-12-31T23:59:59.999999Z",
            "authority_effect": "None",
        },
        "candidate": {
            "provider": "fixture",
            "model": "fixture-model",
            "input_tokens": 11,
            "output_tokens": 22,
            "transport": "fixture",
            "authority_effect": "None",
        },
        "authority_effect": "None",
        "candidate_text_sha256": hashlib.sha256(
            (f"[FIXTURE openai] sys_len={len(full_system)} user_len={len(prompt)}").encode()
        ).hexdigest(),
    }
    expected_soviet = code_soviet_inspect_route().to_receipt()
    expected_notes = [
        "caller-composed proposal gateway",
        "candidate_model=fixture-model",
        "applied=False always",
        "soviet inspector = host judge slot (no LLM promote)",
    ]
    assert gateway.policy.budget.spent_microusd == 0

    if entrypoint == "driver":
        receipt = CodePanelDriver(gateway=port).run_default(target, prompt=prompt)
    else:
        receipt = run_fixture_code_rust_panel(target, gateway=port)

    assert len(calls) == 1
    submitted, selected_provider, selected_model = calls[0]
    public = json.loads(submitted.user)
    prepared = prepare_task_turn(system=full_system, user=prompt,
        task_id="woland-stage:code_stage_1_rust_propose", attempt_id=public["attempt_id"])
    assert submitted == CandidateRequest(system=prepared.prompt.system, user=prepared.prompt.user)
    assert selected_provider is Provider.FIXTURE and selected_model == "fixture-model"
    raw_reply = {key: public[key] for key in ("task_id", "attempt_id", "input_sha256")}
    raw_reply["answer"] = f"[FIXTURE openai] sys_len={len(full_system)} user_len={len(prompt)}"
    expected_proposal["pfp"] = prepared.check(json.dumps(raw_reply).encode())
    expected_proposal["operation_execution"] = receipt.propose_receipt["operation_execution"]
    assert gateway.policy.budget.spent_microusd == 10
    assert gateway.policy.budget.remaining_microusd == 90
    assert receipt.status == "COMPLETED"
    assert receipt.target_path == str(target.resolve())
    assert receipt.stage_id == "code_stage_1_rust_propose"
    assert receipt.skill_id == "techne-code-rust-principal-developer"
    assert receipt.stage_route == expected_route
    assert receipt.propose_receipt == expected_proposal
    assert receipt.soviet_route == expected_soviet
    assert receipt.soviet_status == "HOST_JUDGE_RECORDED"
    assert receipt.notes == expected_notes
    assert receipt.residual_open_ids == [
        "OEARS-SCALE-006-HUMAN-APPLY",
        "OEARS-SCALE-006-NO-AUTO-PROMOTE",
        "OEARS-SCALE-006-SOVIET-INSPECT-REQUIRED",
    ]
    assert receipt.applied is False
    assert receipt.authority_effect == "None"
    assert receipt.claims_global_green is False
    wire = receipt.to_dict()
    assert wire["propose_receipt"] == expected_proposal
    assert wire["soviet_route"] == expected_soviet
    assert wire["soviet_status"] == "HOST_JUDGE_RECORDED"
    assert wire["notes"] == expected_notes
    assert wire["applied"] is False
    assert wire["authority_effect"] == "None"
    assert wire["claims_global_green"] is False
    assert target.read_bytes() == original

    with pytest.raises(ProviderConfigError, match="no propose LLM slot"):
        CodePanelDriver(gateway=port).run_default(target, stage_id="code_stage_0_lint")
    forged = replace(
        resolve_stage_route(stage_id="code_stage_0_lint"),
        propose_provider="fixture",
        propose_model="fixture-model",
    )
    with pytest.raises(ProviderConfigError, match="no propose LLM slot"):
        run_propose_for_route(
            port, forged, CandidateRequest(system=system, user=prompt)
        )
    assert len(calls) == 1
    assert calls[0] == (submitted, Provider.FIXTURE, "fixture-model")
    assert gateway.policy.budget.spent_microusd == 10
    assert target.read_bytes() == original


def test_driver_and_helper_require_explicit_gateway(tmp_path, monkeypatch):
    monkeypatch.setattr(OearsLlmGateway, "builtin", _deny_hidden_factory)
    with pytest.raises(TypeError, match="required positional argument: 'gateway'"):
        CodePanelDriver()
    with pytest.raises(TypeError, match="required keyword-only argument: 'gateway'"):
        run_fixture_code_rust_panel(tmp_path)


def test_injected_actual_gateway_keeps_real_budget_refusal(tmp_path, fixture_route):
    target = tmp_path / "lib.rs"
    original = b"pub fn no_apply() {}\n"
    target.write_bytes(original)
    gateway = OearsLlmGateway.builtin(budget_microusd=2)

    with pytest.raises(BudgetExceeded, match="requested=10 limit=2"):
        CodePanelDriver(gateway=gateway).run_default(target, prompt="finite proposal")

    assert gateway.policy.budget.spent_microusd == 0
    assert gateway.policy.budget.remaining_microusd == 2
    assert target.read_bytes() == original


def _direct_import_findings(
    source_path: str, source: str
) -> list[tuple[str, int, str]]:
    """Inspect ordinary imports in exactly the two named sources, at any depth."""
    assert source_path in _SOURCE_PATHS, "unbound source is not covered by this guard"
    package = source_path.removesuffix(".py").replace("/", ".").rpartition(".")[0]

    def forbidden(module: str) -> bool:
        if source_path == _CODE_PANEL:
            return module == _PROVIDER_INFRASTRUCTURE or module.startswith(
                _PROVIDER_INFRASTRUCTURE + "."
            )
        return bool(_OUTER_LAYERS.intersection(module.split(".")))

    findings = []
    for node in ast.walk(ast.parse(source, filename=source_path)):
        if isinstance(node, ast.Import):
            names = [alias.name for alias in node.names]
        elif isinstance(node, ast.ImportFrom):
            base = node.module or ""
            if node.level:
                base = importlib.util.resolve_name("." * node.level + base, package)
            # A parent import can name an outer child in its from-list. Report
            # the base alone when already forbidden, avoiding duplicate rows.
            names = (
                [base]
                if forbidden(base)
                else [f"{base}.{alias.name}" for alias in node.names]
            )
        else:
            continue
        findings.extend(
            (source_path, node.lineno, module) for module in names if forbidden(module)
        )
    return sorted(findings)


def _current_source(source_path: str) -> str:
    path = Path(__file__).resolve().parents[3] / source_path
    assert path.is_file(), f"missing scoped source: {path}"
    return path.read_text(encoding="utf-8")


@pytest.mark.parametrize("source_path", _SOURCE_PATHS)
def test_named_sources_keep_their_direct_gateway_import_boundary(source_path):
    assert _direct_import_findings(source_path, _current_source(source_path)) == []


@pytest.mark.parametrize(
    ("source_path", "planted", "import_line", "module"),
    [
        (
            _CODE_PANEL,
            "import omega_engine_woland.infrastructure.providers.gateway as runtime_gateway",
            1,
            "omega_engine_woland.infrastructure.providers.gateway",
        ),
        (
            _CODE_PANEL,
            "from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway as G",
            1,
            "omega_engine_woland.infrastructure.providers.gateway",
        ),
        (
            _CODE_PANEL,
            "from omega_engine_woland.infrastructure import providers as runtime",
            1,
            "omega_engine_woland.infrastructure.providers",
        ),
        (
            _CODE_PANEL,
            "def later():\n    import omega_engine_woland.infrastructure.providers.gateway as G",
            2,
            "omega_engine_woland.infrastructure.providers.gateway",
        ),
        (
            _PORT,
            "import omega_engine_woland.infrastructure.research.stage_routes as routes",
            1,
            "omega_engine_woland.infrastructure.research.stage_routes",
        ),
        (
            _PORT,
            "from ...infrastructure.research.stage_routes import StageRoute",
            1,
            "omega_engine_woland.infrastructure.research.stage_routes",
        ),
        (
            _PORT,
            "from omega_engine_woland import use_cases as outer",
            1,
            "omega_engine_woland.use_cases",
        ),
        (
            _PORT,
            "from omega_engine_woland.controllers.controller import WolandController",
            1,
            "omega_engine_woland.controllers.controller",
        ),
        (
            _PORT,
            "if False:\n    from omega_engine_woland.entrypoints import cloud_kill_dispatch",
            2,
            "omega_engine_woland.entrypoints",
        ),
    ],
)
def test_same_source_guard_finds_planted_imports(
    source_path, planted, import_line, module
):
    source = _current_source(source_path)
    assert _direct_import_findings(source_path, source) == []
    assert _direct_import_findings(source_path, source + "\n" + planted + "\n") == [
        (source_path, len(source.splitlines()) + 1 + import_line, module)
    ]


@pytest.mark.parametrize("source_path", _SOURCE_PATHS)
def test_import_guard_ignores_comments_and_strings_and_allows_domain_types(source_path):
    harmless = (
        "\n# from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway\n"
        "'import omega_engine_woland.use_cases.research.code_panel_driver'\n"
        "from omega_engine_woland.domain.providers.types import CandidateRequest as Request\n"
    )
    assert (
        _direct_import_findings(source_path, _current_source(source_path) + harmless)
        == []
    )


def test_cold_code_panel_import_does_not_request_provider_infrastructure():
    """Guard leaf-origin requests; inherited parent imports remain out of scope."""
    repository = Path(__file__).resolve().parents[3]
    script = textwrap.dedent(
        """
        import builtins
        import importlib
        import json
        import sys
        from pathlib import Path

        module_name = "omega_engine_woland.use_cases.research.code_panel_driver"
        prefix = "omega_engine_woland.infrastructure.providers"
        attempted = []
        original_import = builtins.__import__

        def deny_direct_provider_import(name, globals=None, locals=None, fromlist=(), level=0):
            origin = (globals or {}).get("__name__")
            names = [name, *(name + "." + child for child in fromlist or ())]
            if origin == module_name and any(n == prefix or n.startswith(prefix + ".") for n in names):
                attempted.append(name)
                raise RuntimeError("CODE_PANEL_PROVIDER_IMPORT_FORBIDDEN")
            return original_import(name, globals, locals, fromlist, level)

        builtins.__import__ = deny_direct_provider_import
        module = importlib.import_module(module_name)
        assert Path(module.__file__).resolve() == Path(sys.argv[1]).resolve()
        assert module.CodePanelDriver.__module__ == module_name
        assert attempted == [], attempted

        # The exact same origin-aware hook must reject both import syntax
        # forms, including a parent module's from-list, after the real import.
        plants = [
            "import omega_engine_woland.infrastructure.providers.gateway as G",
            "from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway as G",
            "from omega_engine_woland.infrastructure import providers as G",
        ]
        for plant in plants:
            try:
                exec(plant, {"__name__": module_name})
            except RuntimeError as exc:
                assert str(exc) == "CODE_PANEL_PROVIDER_IMPORT_FORBIDDEN"
            else:
                raise AssertionError("direct-import guard was not exercised")
        assert attempted == [
            prefix + ".gateway", prefix + ".gateway", "omega_engine_woland.infrastructure",
        ]
        exec("# import omega_engine_woland.infrastructure.providers.gateway", {"__name__": module_name})
        assert len(attempted) == 3
        print(json.dumps({"imported": module_name, "planted_refusals": 3}))
        """
    )
    result = subprocess.run(
        [
            sys.executable,
            "-B",
            "-X",
            "utf8",
            "-c",
            script,
            str(repository / _CODE_PANEL),
        ],
        cwd=repository,
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert json.loads(result.stdout) == {
        "imported": "omega_engine_woland.use_cases.research.code_panel_driver",
        "planted_refusals": 3,
    }
