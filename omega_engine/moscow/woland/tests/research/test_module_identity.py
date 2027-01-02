"""Canonical provider types retain refusal identity without retired aliases.

The research host now belongs to Woland and provider policy and transports have
their own estate. Importing those canonical leaves must not reinstall the old
research host or duplicate Woland roots. AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import importlib
import subprocess
import sys
from pathlib import Path

import pytest

REPOSITORY = Path(__file__).resolve().parents[3]
PROVIDERS = REPOSITORY / "omega_engine_woland" / "domain" / "providers"
RETIRED_ROOTS = (
    "omega_engine_providers",
    "oears_host",
    "omega_engine_agentic_research_swarm",
    "omega_engine_agentic_research_swarm_host",
    "omega_engine.omega_engine_agentic_research_swarm",
    "omega_engine.omega_engine_agentic_research_swarm_host",
    "omega_engine_agentic_woland_swarm",
    "omega_engine.omega_engine_agentic_woland_swarm",
    "omega_engine_moscow",
)


def _retired_imports(source: str) -> list[str]:
    imports = []
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Import):
            imports.extend(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            imports.append(node.module)
    return [
        name
        for name in imports
        if any(name == root or name.startswith(root + ".") for root in RETIRED_ROOTS)
    ]


class TestTheProvidersPackageHasOneCopyOfItself:
    @pytest.mark.parametrize("retired_root", RETIRED_ROOTS)
    def test_retired_roots_stay_unimportable_in_a_fresh_process(
        self, retired_root: str
    ) -> None:
        """A successful canonical import is the positive control for the loader."""
        code = """
import importlib
import site
import sys
sys.path.insert(0, sys.argv[1])
user_site = site.getusersitepackages()
if user_site and user_site not in sys.path:
    sys.path.append(user_site)
for sp in site.getsitepackages():
    if sp not in sys.path:
        sys.path.append(sp)
canonical = importlib.import_module('omega_engine_woland.domain.providers.types')
gateway = importlib.import_module('omega_engine_woland.infrastructure.providers.gateway')
importlib.import_module('omega_engine_woland.entrypoints.research.http_api')

assert gateway.ProviderError is canonical.ProviderError
assert sys.argv[2] not in sys.modules
try:
    importlib.import_module(sys.argv[2])
except ModuleNotFoundError as exc:
    assert sys.argv[2] == exc.name or sys.argv[2].startswith(exc.name + '.')
else:
    raise AssertionError('retired root is still importable: ' + sys.argv[2])
print('RETIRED_ROOT_REFUSED')
"""
        result = subprocess.run(
            [sys.executable, "-E", "-P", "-B", "-c", code, str(REPOSITORY), retired_root],
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=30,
            check=False,
        )
        assert result.returncode == 0, result.stdout + result.stderr
        assert result.stdout.strip() == "RETIRED_ROOT_REFUSED"

    def test_the_gateway_raises_the_same_classes_the_caller_imports(self) -> None:
        """The assertion that was false, and is the reason for this file."""
        types = importlib.import_module("omega_engine_woland.domain.providers.types")
        gateway = importlib.import_module(
            "omega_engine_woland.infrastructure.providers.gateway"
        )

        for name in (
            "ProviderError",
            "ProviderConfigError",
            "CandidateRequest",
            "CandidateResponse",
            "Provider",
            "ReplyTooLarge",
        ):
            assert getattr(gateway, name) is getattr(types, name), (
                f"gateway.{name} is a different class object from types.{name}; "
                "the providers package has been imported twice"
            )

    def test_a_refusal_is_catchable_by_its_public_type(self) -> None:
        """End to end, the way a caller would actually write it.

        Identity assertions above are the mechanism; this is the behaviour they
        exist to protect, and it is what a reader should look at first.
        """
        from omega_engine_governance.domain.ingress.limits import (
            MAX_PROVIDER_PROMPT_BYTES,
        )
        from omega_engine_woland.domain.providers.types import (
            CandidateRequest,
            ProviderError,
        )
        from omega_engine_woland.infrastructure.providers.gateway import (
            OearsLlmGateway,
        )

        gateway = OearsLlmGateway.builtin()
        oversize = CandidateRequest(
            system="", user="u" * (MAX_PROVIDER_PROMPT_BYTES + 1)
        )

        with pytest.raises(ProviderError):
            gateway.complete(oversize)

    def test_the_budget_controller_raises_a_catchable_budget_error(self) -> None:
        # The same defect reached `BudgetExceeded`, which predates this wave
        # entirely. Pinned so the repair covers it too.
        from omega_engine_woland.domain.providers.budget import (
            BudgetController,
            PriceTable,
        )
        from omega_engine_woland.domain.providers.types import (
            BudgetExceeded,
        )

        with pytest.raises(BudgetExceeded):
            BudgetController(1).charge(
                "fixture-model",
                PriceTable.builtin().quote(
                    "fixture-model",
                    10_000_000,
                    0,
                    at_utc="2000-01-01T00:00:00.000000Z",
                ),
            )

    def test_no_module_in_the_providers_package_imports_a_retired_root(
        self,
    ) -> None:
        """Inspect actual import syntax, including leaves not executed above."""
        prov_roots = [
            REPOSITORY / "omega_engine_woland" / "domain" / "providers",
            REPOSITORY / "omega_engine_woland" / "infrastructure" / "providers",
            REPOSITORY / "omega_engine_woland" / "use_cases" / "providers",
        ]
        sources = [p for r in prov_roots for p in r.rglob("*.py")]
        assert sources, "the provider source census must not pass empty"
        offenders = sorted(
            str(path.relative_to(REPOSITORY))
            for path in sources
            if _retired_imports(path.read_text(encoding="utf-8"))
        )
        assert not offenders, (
            f"provider modules import retired roots: {offenders}; "
            "import the canonical domain or infrastructure leaf directly"
        )

    def test_the_source_guard_detects_both_import_forms_not_prose(self) -> None:
        assert _retired_imports("import oears_host.providers.types") == [
            "oears_host.providers.types"
        ]
        assert _retired_imports("from oears_host.providers.types import Provider") == [
            "oears_host.providers.types"
        ]
        assert _retired_imports(
            "from omega_engine_providers.domain.types import Provider"
        ) == ["omega_engine_providers.domain.types"]
        assert not _retired_imports(
            "# import oears_host.providers.types\n"
            "from omega_engine_woland.domain.providers.types import Provider\n"
        )
