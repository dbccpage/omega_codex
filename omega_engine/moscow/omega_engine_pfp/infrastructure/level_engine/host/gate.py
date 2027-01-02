"""The harness gate.  Run before every harness merge:

    python gate.py                 # every step
    python gate.py --step records  # one step (repeatable)
    python gate.py --list

Each step prints its own real exit code on its own line; nothing is piped
through a filter.  The gate is green only when every selected step passes.

AuthorityEffect: None
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path

if __name__ == "__main__":
    import runpy

    sys.argv = [sys.argv[0], "gate", *sys.argv[1:]]
    raise SystemExit(runpy.run_module(
        "omega_engine_pfp.infrastructure.level_engine.host",
        run_name="__main__",
    ))

from omega_engine_pfp.infrastructure.level_engine.host.context import (
    LevelEngineOperationPorts,
    current_context,
)
from omega_engine_pfp.infrastructure.level_engine.host.native_port import check

from .dispatch import command, environment

ROOT = current_context().runtime_root
TEST_FILES: list[Path] = []

PY = sys.executable
# The minimum test count, the coverage thresholds, the forbidden Lean tokens,
# the embargoed sealed entry points and the pinned embargo digest are the
# native engine's (``omega_lifts::level_engine::checks``); this module runs
# the subprocesses and lists the files.
RECORD_DIRS = ("bundles", "bindings/generated")


def _show(answer: dict[str, object]) -> bool:
    lines = answer["lines"]
    if not isinstance(lines, list):
        raise TypeError("the native check answered without lines")
    for line in lines:
        print(line)
    return answer["passed"] is True


def _run(argv: list[str]) -> int:
    mapping = {"tools/vendor.py":"vendor", "tools/bind.py":"bind", "tools/lift_check.py":"lift_check", "run_bootstrap.py":"bootstrap"}
    if len(argv)>1 and argv[1] in mapping:
        argv = command(mapping[argv[1]], argv[2:])
    print(f"  $ {' '.join(argv)}", flush=True)
    proc = subprocess.run(argv, cwd=current_context().repository_root, check=False, env=environment())
    print(f"  exit {proc.returncode}", flush=True)
    return proc.returncode


def step_pins() -> bool:
    a = _run([PY, "tools/vendor.py", "--check"])
    b = _run([PY, "tools/bind.py", "--check"])
    return a == 0 and b == 0


def step_tests() -> bool:
    ctx = current_context()
    repo = ctx.require_repository()
    chosen = sorted((repo / "omega_engine_pfp/tests/level_engine").rglob("test_*.py"))
    if not chosen:
        raise ValueError("LEVEL_ENGINE_TESTS_UNAVAILABLE")
    count = 0
    with tempfile.TemporaryDirectory(prefix="level-engine-coverage-") as temporary:
        coverage = Path(temporary) / ".coverage"
        report = Path(temporary) / "coverage.json"
        codes = []
        for offset in range(0, len(chosen), 3):
            batch = list(map(str, chosen[offset:offset+3]))
            collection = subprocess.run([PY, "-B", "-m", "pytest", "-o", "addopts=", "--collect-only", "-q", *batch],
                                        cwd=repo, env=environment(), text=True, capture_output=True, check=False)
            count += int(check("collected", stdout=collection.stdout))
            codes.append(collection.returncode)
            codes.append(_run([PY, "-B", "-m", "coverage", "run", "--append", "--branch",
                               "--data-file",str(coverage), "--source",str(Path(__file__).parent / "research_engine")+","+str(ROOT/"outward"),
                               "-m", "pytest", "-o", "addopts=", "-q", "-p", "no:cacheprovider", *batch]))
        report_code = _run([PY, "-m", "coverage", "json", "--data-file",str(coverage), "-q", "-o",str(report)])
        if report_code or not report.is_file():
            return False
        raw = json.loads(report.read_text(encoding="utf-8"))["totals"]
        totals = {key: raw[key] for key in ("covered_lines", "num_statements", "covered_branches", "num_branches")}
    return _show(check("tests", codes=codes, count=count, totals=totals))


def step_tests_scoped() -> bool:
    if not TEST_FILES:
        raise ValueError("SCOPED_TEST_FILES_REQUIRED")
    print("  SCOPED_TESTS_ONLY: full test-count and coverage gate not evaluated")
    return all(_run([PY,"-B","-m","pytest","-o","addopts=","-q","-p","no:cacheprovider",*map(str,TEST_FILES[offset:offset+3])]) == 0
               for offset in range(0,len(TEST_FILES),3))


def step_types() -> bool:
    import os
    ctx = current_context()
    vendor = ctx.require_vendor()
    env = environment()
    env["MYPYPATH"] = os.pathsep.join((str(vendor/"code"),str(vendor/"research/partial_decide")))
    # Check every migrated research module explicitly; unrelated package imports
    # supply their types without turning this gate into a repository-wide audit.
    arguments = [PY,"-B","-m","mypy","--strict","--python-version","3.14",
                 "--explicit-package-bases","--follow-imports=silent",
                 "--exclude", "tests/level_engine/(checkers/|reach_draft/checker_L002.py)",
                 str(ROOT/"outward"),str(ROOT/"payload"),
                 str(ROOT/"context.py"),str(ROOT/"vendor_loading.py"),str(ROOT/"runner.py"),
                 str(ctx.require_repository()/"omega_engine_pfp/domain/tower/level_engine.py"),
                 str(ctx.require_repository()/"omega_engine_pfp/infrastructure/level_engine/resolver.py"),
                 str(ctx.require_repository()/"omega_engine_pfp/infrastructure/reach/resources.py"),
                 str(ctx.require_repository()/"omega_engine_pfp/tests/level_engine"),
                 str(ctx.require_repository()/"omega_engine_pfp/infrastructure/level_engine/host"),
                 str(ctx.require_repository()/"omega_engine_pfp/entrypoints/cli/level_engine_commands.py")]
    print("  $ " + " ".join(arguments),flush=True)
    result = subprocess.run(arguments,cwd=ctx.repository_root,env=env,check=False)
    print(f"  exit {result.returncode}",flush=True)
    return result.returncode == 0


def step_lean() -> bool:
    ctx = current_context()
    if ctx.lean_root is None or ctx.lean_root.resolve() == (ctx.evidence_root/"v2/lean/sources").resolve():
        raise ValueError("LEAN_RESOURCES_UNAVAILABLE: supply --lean-root")
    files = list(ctx.lean_root.glob("*.lean"))
    if not files:
        raise ValueError("LEAN_RESOURCES_UNAVAILABLE: no certificate sources")
    tokens = check("lean_tokens", files=[str(p) for p in files])
    for line in tokens["lines"]:
        print(line)
    codes = [subprocess.run(command(name,args), cwd=ctx.repository_root, env=environment(), check=False).returncode
             for name,args in (("lean_gen",["--check"]),("lean_build",[]),("lean_audit",[]))]
    return bool(check("lean_tokens", files=[str(p) for p in files], codes=codes)["passed"])


def step_records() -> bool:
    with tempfile.TemporaryDirectory(prefix="level-engine-records-") as tmp:
        output = Path(tmp) / "records"
        rc = _run([PY, "run_bootstrap.py", "--out", str(output)])
        if rc:
            return False
        ctx = current_context()
        return _show(check("records", dirs=list(RECORD_DIRS), fresh_root=str(output),
                           committed_root=str(ctx.output_root or ctx.evidence_root / "v2")))


def step_lifts() -> bool:
    return _run([PY, "tools/lift_check.py"]) == 0


def step_hygiene() -> bool:
    from omega_engine_pfp.infrastructure.level_engine.host.research_engine.hygiene import scan

    answer = check("hygiene", counts=[{"path": c.path, "watch": c.watch, "firewall": c.firewall,
                                       "outside": c.outside} for c in scan()])
    for line in answer["lines"]:
        print(f"  {line}")
    print(f"  {answer['summary']}")
    return answer["passed"] is True


def step_embargo() -> bool:
    from omega_engine_pfp.infrastructure.level_engine.host.research_engine.guards import EMBARGO_LIST

    sources = [p for layer in ("outward", "payload", "tools") for p in (ROOT / layer).rglob("*.py")]
    operations_root = Path(__file__).parent
    # As in the original gate, exclude the scanner itself, which declares
    # the forbidden names; scan the relocated bootstrap and every helper.
    sources += [path for path in operations_root.rglob("*.py") if path.name != "gate.py" and "__pycache__" not in path.parts]
    return _show(check("embargo", embargo_list=[list(e) for e in EMBARGO_LIST], sources=[str(p) for p in sources]))


from .freeze import step_freeze


def step_preflight(ports: LevelEngineOperationPorts | None = None) -> bool:
    if ports is None:
        raise ValueError("LEVEL_ENGINE_PORTS_REQUIRED")
    inputs = []
    for p in sorted(current_context().current_path("bindings/generated/checker_input").glob("*.json")):
        doc = json.loads(p.read_text(encoding="utf-8"))
        positive = next(f["input"] for f in doc["fixtures"] if f["target_role"] == "pos")
        inputs.append({"name": p.name, "intake_ok": ports.bundles.intake_ok(doc["harness_intake"], positive) is True,
                       "probes_left_to_target_schema": doc["probes_left_to_target_schema"],
                       "target": doc["target"]})
    grades = json.loads(current_context().current_path("bindings/generated/grade_table.json").read_text(encoding="utf-8"))
    rows = [{"status": row["status"], "challenge_id": row["challenge_id"]} for row in grades["rows"]]
    return _show(check("preflight_step", inputs=inputs, grade_rows=rows))


STEPS: dict[str, Callable[..., bool]] = {
    "pins": step_pins,
    "tests": step_tests,
    "tests-scoped": step_tests_scoped,
    "types": step_types,
    "lean": step_lean,
    "records": step_records,
    "lifts": step_lifts,
    "hygiene": step_hygiene,
    "embargo": step_embargo,
    "freeze": step_freeze,
    "preflight": step_preflight,
}


def main(argv: list[str] | None = None, ports: LevelEngineOperationPorts | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--step", action="append", choices=sorted(STEPS))
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--test-file", type=Path, action="append", default=[])
    args = ap.parse_args(argv)
    global TEST_FILES
    TEST_FILES = args.test_file
    chosen = args.step or [name for name in STEPS if name != "tests-scoped"]
    if args.test_file and "tests-scoped" not in chosen:
        ap.error("--test-file requires --step tests-scoped; it does not run the full coverage gate")
    if args.list:
        print("\n".join(chosen))
        return 0
    results: list[tuple[str, bool]] = []
    for name in chosen:
        print(f"== {name}", flush=True)
        try:
            ok = step_preflight(ports) if name == "preflight" else STEPS[name]()
        except Exception as exc:  # noqa: BLE001 - a crashing step is a failing step, named
            print(f"  STEP RAISED: {type(exc).__name__}: {exc}")
            ok = False
        results.append((name, ok))
    print("\n== summary")
    summary = check("summary", results=[[name, ok] for name, ok in results])
    for line in summary["lines"]:
        print(line)
    return int(summary["exit"])
