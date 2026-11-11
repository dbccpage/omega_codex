#!/usr/bin/env python3
"""Operational check: exact-code mutation census and anti-hollow probe battery.

OPERATIONAL. A meta-check over Omega check scripts and their unittests. It makes no
formal claim.

Convention (defined here; Omega scripts had no refusal-code registry before wave D).
- A check script declares its closed registry as a module-level tuple of strings,
  REFUSAL_CODES = ("CODE_A", "CODE_B", ...), and emits only those codes.
- Its test file (tests/test_<script stem>.py, else tests/test_<stem without
  check_>.py) declares INJECTIONS: a list of dicts {"code", "name", "run"} where run()
  returns the codes the check emitted on one corrupted input. "exact": False may be
  set when other refusals cascade from the same defect; such an entry covers its
  code only if the code is among those emitted, and is listed as inexact.
- A check script that takes a JSON payload may opt into the probe battery by
  defining probe_codes(payload) -> list of codes, probe_positive() -> payload and
  PROBE_CODES = {"empty": code, "verdict": code, <probe id>: code, ...}.

The census.
- For each target: the registry must exist and be a non-empty tuple of distinct
  strings; the test file must exist and declare INJECTIONS; every registered code
  must have at least one injection that fails with exactly that code (one code,
  that code); an injection naming an unregistered code, failing with another set of
  codes, or raising, is refused.
- Provenance (behaviour, not only the returned list). Each injection runs under a
  profiler hook (sys.setprofile, chained with any hook already set) that records
  the return values of every Python function defined in the target script's file.
  Every code the injection returns must occur as a string in one of those return
  values (searched through lists, tuples, sets and dict keys and values). An
  injection that returns a code the script under test never produced, for example
  a literal ["CODE"] or a test-side helper over a checker that accepts every input,
  is refused as CENSUS_CODE_NOT_FROM_SCRIPT, and the code is not covered.
- Probe battery (ported): empty_object, empty_list, null, lists_emptied,
  flags_for_data, verdict_only and data_plus_verdict, derived from the positive by
  this script, never supplied by the producer. A probe equal to the positive is
  marked PROBE-IDENTICAL-TO-POSITIVE and not run. Each other probe must be refused
  with its expected code among the codes emitted.
- Limit of the provenance test: it checks that the script returned the code during
  the injection, not that the code was returned for the injected defect. A script
  function that returns a table holding every code (for example REFUSAL_CODES from
  a function) would satisfy it; none of the wave D scripts does.
- Inventory: every scripts/check_*.py is scanned with ast for REFUSAL_CODES and the
  ones without a registry are listed. They are reported, not refused and not edited.

Refusals: CENSUS_EMPTY_TARGETS, CENSUS_NO_REGISTRY, CENSUS_REGISTRY_MALFORMED,
CENSUS_NO_TEST_FILE, CENSUS_NO_INJECTIONS, CENSUS_UNCOVERED_CODE,
CENSUS_UNREGISTERED_CODE, CENSUS_WRONG_REASON, CENSUS_INJECTION_ERROR,
CENSUS_HOLLOW_CHECKER, CENSUS_CODE_NOT_FROM_SCRIPT.

Source: PFP@8050c66900899771766f33e8f5fdd200b7dd9120:
pfp/infrastructure/tower_evidence/reach/INJECTIONS.md (per-code fixtures, the census
that refuses a registered code without an injection, exact=False for cascading
codes; the R075 case where a defect was still refused but by the wrong code) and
pfp/infrastructure/tower_research/reach/codes.py (closed registry);
pfp/infrastructure/tower_research/reach/targets.py:probe_battery, same_payload
(the battery; `_flagged` replaces every non-dict value, lists included, by True) and
receipt.py check_record K6 (probe rows, RR-HOLLOW-CHECKER). The PFP census test
itself is absent at that pin; this census is reconstructed from INJECTIONS.md.

Not ported: the per-clause one-edit bite rule (targets.edit_count) of receipt.py K6.
Omega checks are not organised as clause-split payload checkers; INJECTIONS are
callables, so an edit distance between mutant and repair is not defined for them.

AuthorityEffect: None; operational meta-check.
"""
from __future__ import annotations

import argparse
import ast
import importlib.util
import json
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WAVE_D_TARGETS = (
    "scripts/check_claim_scope_receipts.py",
    "scripts/check_environment_axiom_census.py",
    "scripts/check_gate_mutation_controls.py",
    "scripts/check_mutation_census.py",
)
PROBE_INAPPLICABLE = "PROBE-IDENTICAL-TO-POSITIVE"
EMPTY_PROBES = ("empty_object", "empty_list", "null", "lists_emptied")
VERDICT_PROBES = ("flags_for_data", "verdict_only", "data_plus_verdict")

REFUSAL_CODES = (
    "CENSUS_EMPTY_TARGETS",
    "CENSUS_NO_REGISTRY",
    "CENSUS_REGISTRY_MALFORMED",
    "CENSUS_NO_TEST_FILE",
    "CENSUS_NO_INJECTIONS",
    "CENSUS_UNCOVERED_CODE",
    "CENSUS_UNREGISTERED_CODE",
    "CENSUS_WRONG_REASON",
    "CENSUS_INJECTION_ERROR",
    "CENSUS_HOLLOW_CHECKER",
    "CENSUS_CODE_NOT_FROM_SCRIPT",
)
STRING_WALK_LIMIT = 200000


# ---------------------------------------------------------------- registry

def registry_of(script: Path):
    """REFUSAL_CODES read with ast (no import). None when absent; raises ValueError if malformed."""
    tree = ast.parse(script.read_text(encoding="utf-8"))
    for stmt in tree.body:
        targets = stmt.targets if isinstance(stmt, ast.Assign) else (
            [stmt.target] if isinstance(stmt, ast.AnnAssign) else [])
        if any(isinstance(t, ast.Name) and t.id == "REFUSAL_CODES" for t in targets):
            try:
                value = ast.literal_eval(stmt.value)
            except ValueError:
                raise ValueError("REFUSAL_CODES is not a literal") from None
            if (not isinstance(value, tuple) or not value
                    or any(not isinstance(c, str) or not c for c in value)
                    or len(set(value)) != len(value)):
                raise ValueError("REFUSAL_CODES must be a non-empty tuple of distinct strings")
            return value
    return None


def test_file_for(script: Path, tests_dir: Path) -> Path | None:
    stem = script.stem
    for name in ("test_" + stem + ".py", "test_" + stem.removeprefix("check_") + ".py"):
        if (tests_dir / name).is_file():
            return tests_dir / name
    return None


def load(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# ---------------------------------------------------------------- probe battery

def _emptied(value):
    if isinstance(value, dict):
        return {k: _emptied(v) for k, v in value.items()}
    if isinstance(value, list):
        return []
    return value


def _flagged(value):
    if isinstance(value, dict):
        return {k: _flagged(v) for k, v in value.items()}
    return True


def same_payload(a, b) -> bool:
    if isinstance(a, dict) and isinstance(b, dict):
        return set(a) == set(b) and all(same_payload(a[k], b[k]) for k in a)
    if isinstance(a, list) and isinstance(b, list):
        return len(a) == len(b) and all(same_payload(x, y) for x, y in zip(a, b))
    return type(a) is type(b) and a == b


def probe_battery(positive, probe_codes: dict) -> list[tuple[str, object, str]]:
    def expected(pid):
        if pid in probe_codes:
            return probe_codes[pid]
        return probe_codes["empty" if pid in EMPTY_PROBES else "verdict"]

    battery = [("empty_object", {}), ("empty_list", []), ("null", None),
               ("lists_emptied", _emptied(positive)), ("flags_for_data", _flagged(positive)),
               ("verdict_only", {"verified": True})]
    if isinstance(positive, dict):
        battery.append(("data_plus_verdict", dict(positive, verified=True)))
    return [(pid, payload, PROBE_INAPPLICABLE if same_payload(payload, positive) else expected(pid))
            for pid, payload in battery]


def run_battery(script_module, registry) -> tuple[list[dict], list[dict]]:
    rows, refusals = [], []
    positive = script_module.probe_positive()
    for pid, payload, expected in probe_battery(positive, script_module.PROBE_CODES):
        if expected == PROBE_INAPPLICABLE:
            rows.append({"probe": pid, "observed": "INAPPLICABLE", "code": PROBE_INAPPLICABLE})
            continue
        try:
            got = sorted(set(script_module.probe_codes(payload)))
        except Exception as exc:  # a crash is a kept row, never a pass
            got = ["EXCEPTION:" + type(exc).__name__]
        rows.append({"probe": pid, "expected": expected, "codes": got})
        if expected not in got or any(c not in registry for c in got):
            refusals.append({"code": "CENSUS_HOLLOW_CHECKER", "probe": pid,
                             "expected": expected, "observed": got})
    return rows, refusals


# ---------------------------------------------------------------- provenance

def _strings_in(value, wanted: frozenset, found: set, budget: list) -> None:
    stack = [value]
    while stack and budget[0] > 0:
        item = stack.pop()
        budget[0] -= 1
        if isinstance(item, str):
            if item in wanted:
                found.add(item)
        elif isinstance(item, dict):
            stack.extend(item.keys())
            stack.extend(item.values())
        elif isinstance(item, (list, tuple, set, frozenset)):
            stack.extend(item)


def traced_call(fn, script: Path, wanted):
    """(fn(), codes of `wanted` found in return values of functions defined in `script`)."""
    target = os.path.realpath(str(script))
    wanted = frozenset(wanted)
    found: set = set()
    budget = [STRING_WALK_LIMIT]
    same_file: dict = {}
    previous = sys.getprofile()

    def hook(frame, event, arg):
        if previous is not None:
            previous(frame, event, arg)
        if event != "return" or arg is None:
            return
        name = frame.f_code.co_filename
        hit = same_file.get(name)
        if hit is None:
            hit = same_file[name] = os.path.realpath(name) == target
        if hit:
            _strings_in(arg, wanted, found, budget)

    sys.setprofile(hook)
    try:
        result = fn()
    finally:
        sys.setprofile(previous)
    return result, found


# ---------------------------------------------------------------- census

def census_target(script: Path, tests_dir: Path, tag: str = "t") -> dict:
    rel = script.name
    refusals: list[dict] = []
    out = {"script": rel, "refusals": refusals}
    try:
        registry = registry_of(script)
    except (ValueError, SyntaxError) as exc:
        refusals.append({"code": "CENSUS_REGISTRY_MALFORMED", "script": rel, "detail": str(exc)})
        return out
    if registry is None:
        refusals.append({"code": "CENSUS_NO_REGISTRY", "script": rel})
        return out
    out["registry"] = list(registry)
    test_path = test_file_for(script, tests_dir)
    if test_path is None:
        refusals.append({"code": "CENSUS_NO_TEST_FILE", "script": rel})
        return out
    out["test_file"] = test_path.name
    test_module = load(test_path, "census_" + tag + "_" + test_path.stem)
    injections = getattr(test_module, "INJECTIONS", None)
    if not isinstance(injections, list) or not injections:
        refusals.append({"code": "CENSUS_NO_INJECTIONS", "script": rel, "test_file": test_path.name})
        return out
    covered: dict[str, list[str]] = {}
    inexact = []
    for index, inj in enumerate(injections):
        name = inj.get("name", str(index)) if isinstance(inj, dict) else str(index)
        code = inj.get("code") if isinstance(inj, dict) else None
        if code not in registry:
            refusals.append({"code": "CENSUS_UNREGISTERED_CODE", "script": rel,
                             "injection": name, "declared": code})
            continue
        try:
            returned, produced = traced_call(inj["run"], script, registry)
            got = sorted(set(returned))
        except Exception as exc:
            refusals.append({"code": "CENSUS_INJECTION_ERROR", "script": rel, "injection": name,
                             "detail": type(exc).__name__ + ": " + str(exc)})
            continue
        foreign = [c for c in got if c in registry and c not in produced]
        if foreign:
            refusals.append({"code": "CENSUS_CODE_NOT_FROM_SCRIPT", "script": rel,
                             "injection": name, "declared": code, "not_produced": foreign})
            continue
        exact = inj.get("exact", True)
        if got == [code] or (exact is False and code in got):
            covered.setdefault(code, []).append(name)
            if got != [code]:
                inexact.append({"injection": name, "code": code, "observed": got})
        else:
            refusals.append({"code": "CENSUS_WRONG_REASON", "script": rel, "injection": name,
                             "declared": code, "observed": got})
    for code in registry:
        if code not in covered:
            refusals.append({"code": "CENSUS_UNCOVERED_CODE", "script": rel, "uncovered": code})
    out["covered"] = covered
    out["inexact"] = inexact
    script_module = load(script, "census_" + tag + "_" + script.stem)
    if all(hasattr(script_module, a) for a in ("probe_codes", "probe_positive", "PROBE_CODES")):
        rows, probe_refusals = run_battery(script_module, registry)
        out["probe_battery"] = rows
        refusals += probe_refusals
    return out


def inventory(scripts_dir: Path) -> dict:
    with_registry, without = [], []
    for path in sorted(scripts_dir.glob("check_*.py")):
        try:
            reg = registry_of(path)
        except (ValueError, SyntaxError):
            reg = None
        (with_registry if reg is not None else without).append(path.name)
    return {"with_registry": with_registry, "without_registry": without}


def run_census(targets, tests_dir: Path = ROOT / "tests", tag: str = "t") -> dict:
    targets = [Path(t) for t in targets]
    if not targets:
        return {"refusals": [{"code": "CENSUS_EMPTY_TARGETS"}], "targets": []}
    rows = [census_target(t, tests_dir, tag) for t in targets]
    return {"refusals": [r for row in rows for r in row["refusals"]], "targets": rows}


def codes(report: dict) -> list[str]:
    return sorted({r["code"] for r in report["refusals"]})


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("targets", nargs="*", help="check scripts (default: the wave D scripts)")
    args = ap.parse_args(argv)
    targets = args.targets or [ROOT / t for t in WAVE_D_TARGETS]
    report = run_census(targets)
    report["inventory"] = inventory(ROOT / "scripts")
    report["label"] = "OPERATIONAL"
    report["refusal_codes"] = codes(report)
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print("REFUSED" if report["refusals"] else "PASS")
    return 1 if report["refusals"] else 0


if __name__ == "__main__":
    sys.exit(main())
