"""Check declared source bindings. No bijection or behavioral equivalence claim. AuthorityEffect: None."""
from __future__ import annotations

import re
import subprocess
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[3]
CONTRACTS = ROOT / "omega_engine/moscow/govt/contracts/contracts_omega_engine_crates/mathematics/higher_category_theory"
PACKAGE = ROOT / "lean4/research_programs/higher_category_theory"


def test_declared_lean_bindings_compile(tmp_path: Path) -> None:
    contracts = sorted(CONTRACTS.glob("*.contract.yaml"))
    data = [yaml.safe_load(p.read_text(encoding="utf-8")) for p in contracts]

    # Phase 1 lean_binding records
    lean_bindings = [d["lean_binding"] for d in data if "lean_binding" in d]
    assert len(lean_bindings) == 6
    for binding in lean_bindings:
        assert (ROOT / binding["path"]).is_file()

    # Phase 2 & 3 lean4_binding records
    lean4_bindings = [d["lean4_binding"] for d in data if "lean4_binding" in d]
    assert len(lean4_bindings) == 7

    build = subprocess.run(
        ["lake", "build"], cwd=PACKAGE, capture_output=True, text=True,
        encoding="utf-8", check=False, timeout=300,
    )
    assert build.returncode == 0, build.stdout + build.stderr

    probe_lines = ["import Master", "open HigherCategoryTheory"]
    for b in lean_bindings:
        probe_lines.append(f"#check @{b['symbol']}")
    for b4 in lean4_bindings:
        for sym in b4.get("symbols", []):
            probe_lines.append(f"#check @{sym}")

    probe = PACKAGE / "BindingsProbe.lean"
    probe.write_text("\n".join(probe_lines) + "\n", encoding="utf-8")
    try:
        result = subprocess.run(
            ["lake", "env", "lean", "BindingsProbe.lean"], cwd=PACKAGE, capture_output=True,
            text=True, encoding="utf-8", check=False, timeout=120,
        )
        assert result.returncode == 0, result.stdout + result.stderr
    finally:
        probe.unlink(missing_ok=True)


def test_native_binding_modules_and_named_tests_exist() -> None:
    contracts = sorted(CONTRACTS.glob("*.contract.yaml"))
    for p in contracts:
        data = yaml.safe_load(p.read_text(encoding="utf-8"))
        if "rust_binding" not in data:
            continue
        binding = data["rust_binding"]
        crate = ROOT / "omega_engine/crates_rs" / binding["crate"]
        assert (crate / "src" / (binding["module"] + ".rs")).is_file(), (
            f"{p.name}: module file {binding['module']}.rs missing in {crate}"
        )
        tests = set()
        for path in crate.rglob("*.rs"):
            tests.update(re.findall(r"^\s*fn (\w+)\(", path.read_text(encoding="utf-8"), re.M))
        required = set(binding.get("required_tests", []))
        missing = required - tests
        assert not missing, f"{p.name}: required tests missing in {binding['crate']}: {missing}"
