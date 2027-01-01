"""P3-00 gates for the current OESOS/Prime and deleted-Rust baseline.

These tests classify baseline structure and public-import availability. They do
not claim protocol parity, execute a solver, restore Rust, or create execution
authority.
"""

from __future__ import annotations

import ast
import os
import subprocess
import sys
from pathlib import Path

REPOSITORY = Path(__file__).resolve().parents[4]
OESOS = (
    REPOSITORY
    / "omega_engine"
    / "crates"
    / "solver"
    / "solv_omega_engine_solver_of_solvers"
)
EPK_PRIME = (
    REPOSITORY
    / "omega_engine"
    / "crates"
    / "evaluated_path_kernels_local_green_global_red"
    / "prime_seam.py"
)
PRIME = REPOSITORY / "omega_engine" / "crates" / "prime"


def _tree(path: Path) -> ast.Module:
    return ast.parse(path.read_text(encoding="utf-8-sig"), filename=str(path))


def _imported_modules(path: Path) -> set[str]:
    modules: set[str] = set()
    for node in ast.walk(_tree(path)):
        if isinstance(node, ast.Import):
            modules.update(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module is not None:
            modules.add(node.module)
            modules.update(
                f"{node.module}.{alias.name}"
                for alias in node.names
                if alias.name != "*"
            )
    return modules


def _class_names(path: Path) -> set[str]:
    return {
        node.name for node in ast.walk(_tree(path)) if isinstance(node, ast.ClassDef)
    }


def test_current_public_oesos_import_and_prime_seam_are_classified() -> None:
    """The public import exists, but EPK-port parity remains a separate gap."""

    package_init = OESOS / "__init__.py"
    cascade = OESOS / "cascade.py"
    assert package_init.is_file()
    assert cascade.is_file()
    assert (PRIME / "prime_000.py").is_file()
    assert (PRIME / "prime_002.py").is_file()
    assert EPK_PRIME.is_file()

    init_tree = _tree(package_init)
    assert any(
        isinstance(node, ast.ImportFrom)
        and node.level == 1
        and node.module == "cascade"
        and any(alias.name == "OesosCascade" for alias in node.names)
        for node in ast.walk(init_tree)
    )

    cascade_imports = _imported_modules(cascade)
    assert "omega_engine.crates.prime.prime_000" in cascade_imports
    assert "omega_engine.crates.prime.prime_002" in cascade_imports
    assert "OesosCascade" in _class_names(cascade)

    epk_classes = _class_names(EPK_PRIME)
    assert {"PrimeIntakePort", "PrimeContinuationPort"} <= epk_classes
    cascade_source = cascade.read_text(encoding="utf-8-sig")
    assert "PrimeIntakePort" not in cascade_source
    assert "PrimeContinuationPort" not in cascade_source

    # Exercise the actual public import. The pinned minimal Python 3.12 host is
    # currently blocked only by its absent optional blake3 dependency; a host
    # carrying that dependency must export the advertised cascade. Any other
    # import failure is a baseline regression.
    import_environment = dict(os.environ)
    import_environment.pop("PYTHONPATH", None)
    import_probe = subprocess.run(
        (
            sys.executable,
            "-B",
            "-c",
            (
                "import importlib; "
                "m=importlib.import_module("
                "'omega_engine.crates.solver.solv_omega_engine_solver_of_solvers'); "
                "print(m.OesosCascade.__name__)"
            ),
        ),
        cwd=REPOSITORY,
        env=import_environment,
        capture_output=True,
        check=False,
        text=True,
        timeout=30,
    )
    if import_probe.returncode == 0:
        assert import_probe.stdout.strip() == "OesosCascade"
    else:
        assert import_probe.stdout == ""
        assert "ModuleNotFoundError: No module named 'blake3'" in import_probe.stderr


def test_deleted_rust_surfaces_are_not_runtime_authority_dependencies() -> None:
    """Pass 4's authority/runtime loci do not import the deleted Rust estate."""

    assert not (REPOSITORY / "omega_engine_rs").exists()
    for removed in (
        REPOSITORY
        / "omega_engine"
        / "crates"
        / "symbol_game"
        / "adapters"
        / "rust_oesos.py",
        REPOSITORY
        / "omega_engine"
        / "crates"
        / "symbol_game"
        / "adapters"
        / "rust_prime_oesos_host.py",
        REPOSITORY / "omega_engine" / "_tests_unit" / "test_rust_prime_oesos_host.py",
    ):
        assert not removed.exists()

    live_residual = (
        REPOSITORY
        / "omega_engine_woland"
        / "use_cases" / "research"
        / "live_residual.py"
    )
    assert live_residual.is_file(), live_residual

    runtime_loci = (
        OESOS / "__init__.py",
        OESOS / "cascade.py",
        EPK_PRIME,
        PRIME / "prime_000.py",
        PRIME / "prime_002.py",
        REPOSITORY / "omega_engine" / "crates" / "packet" / "oesos_dda_lifecycle.py",
        REPOSITORY / "omega_engine" / "crates" / "engine" / "eng_base.py",
        REPOSITORY / "omega_engine" / "crates" / "engine" / "base" / "eng_base.py",
        REPOSITORY
        / "omega_engine_woland"
        / "domain" / "research"
        / "authorization.py",
        live_residual,
        REPOSITORY
        / "omega_engine_woland"
        / "use_cases" / "research"
        / "merge_apply.py",
        REPOSITORY
        / "omega_engine_woland"
        / "infrastructure" / "research"
        / "increment_pad.py",
        REPOSITORY
        / "omega_engine_woland"
        / "infrastructure" / "research"
        / "store.py",
        REPOSITORY
        / "omega_engine_woland"
        / "infrastructure" / "research"
        / "snapshot.py",
        REPOSITORY
        / "omega_engine_governance"
        / "contexts"
        / "swarm_control"
        / "__init__.py",
        REPOSITORY
        / "omega_engine_governance"
        / "contexts"
        / "swarm_control"
        / "domain"
        / "authority_fence.py",
        REPOSITORY
        / "omega_engine_operations"
        / "use_cases"
        / "paper_iteration"
        / "__init__.py",
        REPOSITORY
        / "omega_engine_operations"
        / "use_cases"
        / "paper_iteration"
        / "paper_obstruction_trace.py",
        REPOSITORY
        / "omega_engine_operations"
        / "use_cases"
        / "paper_iteration"
        / "paper_resolution.py",
        REPOSITORY
        / "omega_engine_operations"
        / "use_cases"
        / "paper_iteration"
        / "paper_replay.py",
        REPOSITORY
        / "omega_engine_operations"
        / "use_cases"
        / "paper_iteration"
        / "rip_papers_policy.py",
        REPOSITORY
        / "omega_engine_operations"
        / "use_cases"
        / "paper_iteration"
        / "stage_runner.py",
    )
    forbidden_modules = {
        "omega_engine_rs",
        "omega_engine.crates.symbol_game.adapters.rust_oesos",
        "omega_engine.crates.symbol_game.adapters.rust_prime_oesos_host",
    }
    for path in runtime_loci:
        if not path.exists():
            continue
        assert path.is_file(), path
        imported = _imported_modules(path)
        intersection = forbidden_modules & imported
        assert not intersection, f"{path} imports deleted Rust: {intersection}"
