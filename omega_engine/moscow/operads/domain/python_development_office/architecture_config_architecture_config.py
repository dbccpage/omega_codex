from __future__ import annotations

from dataclasses import dataclass, field
from .dependency_exception import DependencyException


@dataclass(frozen=True)
class ArchitectureConfig:
    source_roots: tuple[str, ...] = (
        "omega_engine_operations",
        "omega_engine",
        "omega_engine_governance",
        "src",
        "app",
    )
    layers: dict[str, tuple[str, ...]] = field(
        default_factory=lambda: {
            "domain": ("domain", "entities", "models", "contracts"),
            "use_cases": ("use_cases", "application", "services", "interactors"),
            "infrastructure": ("infrastructure", "adapters", "storage", "persistence", "gateways"),
            "presentation": (
                "frontend",
                "controllers",
                "views",
                "entrypoints",
                "cli",
                "web",
                "api",
            ),
        }
    )
    allowed_dependencies: dict[str, tuple[str, ...]] = field(
        default_factory=lambda: {
            "presentation": ("use_cases", "domain", "infrastructure"),
            "infrastructure": ("use_cases", "domain"),
            "use_cases": ("domain",),
            "domain": (),
        }
    )
    dependency_exceptions: tuple[DependencyException, ...] = field(
        default_factory=lambda: (
            DependencyException(
                consumer="omega_engine_operations.use_cases.verification.system_red_team.probes",
                provider="omega_engine_operating_system.adapters",
                rationale="Adversarial verification probe suite directly instantiates in-memory foreign subsystem fixtures (adapters) to execute security penetration tests.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine_operations.use_cases.verification.system_red_team.probes",
                provider="omega_engine_operating_system.entrypoints.api",
                rationale="Adversarial verification probe suite directly instantiates in-memory foreign subsystem API entrypoints to execute security penetration tests.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine_operations.use_cases.verification.system_red_team.probes",
                provider="omega_engine_operations.infrastructure.cross_package_adapters",
                rationale="Adversarial verification probe suite accesses cross-package fixture adapters to execute security penetration tests.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine_operations.use_cases.verification.system_red_team.attack_cases",
                provider="omega_engine_operations.infrastructure.cross_package_adapters",
                rationale="Adversarial verification attack cases access cross-package fixture adapters.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine_operations.use_cases.verification.system_red_team.run_attacks",
                provider="omega_engine_operations.infrastructure.cross_package_adapters",
                rationale="Adversarial verification runner wires cross-package fixture adapters.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine_operations.use_cases.cicd.ddc_tape_native",
                provider="omega_engine_operating_system.adapters.rust_host.ffi",
                rationale="Native DDC tape runner delegates to OS FFI adapter.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine_operations.use_cases.cicd.pr_fast_gate",
                provider="omega_engine_operating_system.adapters.rust_host.ffi",
                rationale="PR fast gate delegates to OS FFI adapter.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine_operations.use_cases.cicd.theory_fixture_suite",
                provider="omega_engine_operating_system.adapters.rust_host.ffi",
                rationale="Theory fixture suite delegates to OS FFI adapter.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine_operations.use_cases.cicd.gate_resolution",
                provider="omega_engine_operations.infrastructure.cicd.gate_catalog_loader",
                rationale="CI/CD gate resolution loads gate catalog definitions via infrastructure loader.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine_operations.use_cases.release.rc_gate_receipt",
                provider="omega_engine_operations.infrastructure.cicd.gate_catalog_loader",
                rationale="Release candidate gate receipt builder loads gate catalog definitions.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine_operations.use_cases.release.rc_gate_receipt",
                provider="omega_engine_operations.frontend.presenters.rc_receipt_presenter",
                rationale="Release candidate gate receipt builder formats receipt summary via presenter.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine_operations.use_cases.release.rc_gate_receipt",
                provider="omega_engine_operations.infrastructure.release.adapters",
                rationale="Release candidate gate receipt builder wires release infrastructure adapters.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine.moscow.operads.infrastructure.bootstrap",
                provider="controllers.python_facade",
                rationale="OEWAS composition root container wires Python facade controller.",
                owner="python-development-office",
            ),
            DependencyException(
                consumer="omega_engine.moscow.operads.infrastructure.bootstrap",
                provider="controllers.router",
                rationale="OEWAS composition root container wires FastAPI router controller on demand.",
                owner="python-development-office",
            ),
        )
    )
    forbidden_frameworks_in_domain: tuple[str, ...] = (
        "fastapi",
        "flask",
        "django",
        "sqlalchemy",
        "requests",
        "httpx",
        "aiohttp",
        "click",
        "typer",
    )
    test_file_patterns: tuple[str, ...] = ("test_*.py", "*_test.py", "tests/**")
    max_controller_loc: int = 400

    def __post_init__(self) -> None:
        pairs = [
            (exception.consumer, exception.provider) for exception in self.dependency_exceptions
        ]
        if len(pairs) != len(set(pairs)):
            raise ValueError("dependency_exceptions must contain unique consumer/provider pairs")
