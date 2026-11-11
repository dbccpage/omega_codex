#!/usr/bin/env python3
"""Operational check: environment-wide axiom census over every Omega module root.

OPERATIONAL. This script runs a generated Lean 4.33 metaprogram over the compiled
environment and decides the result in Python. It makes no formal claim of its own.

What is checked.
- The module list is every root of every [[lean_lib]] in lakefile.toml (a library
  with no roots contributes its own name). An empty list, a list shorter than the
  lakefile's, or a module the Lean run does not report, is refused.
- A Lean file importing all those modules is written under .lake/ and run with
  `lake env lean` (the pinned toolchain). Its run_cmd walks every constant that the
  environment assigns to each module (theorems, definitions, instances, generated
  lemmas and internal auxiliary proofs), records any `axiom` declared there, and
  calls Lean.collectAxioms on each constant.
- Per module, the allowed set is MODULES[module]["allowed_axioms"] of
  scripts/check_primitive_difference.py when the module is listed there, and
  otherwise the Omega ceiling {propext, Quot.sound}. Classical.choice is never
  allowed (scripts/validate_derivation_dag.py FORBIDDEN_AXIOMS); sorryAx is never
  allowed.
- Refusals: CENSUS_EXIT_NONZERO (Lean exit, read before any info line),
  MODULE_LIST_EMPTY, MODULE_LIST_SHORT, MODULE_NOT_REPORTED, MODULE_HAS_NO_CONSTANTS,
  DECLARED_AXIOM, DISALLOWED_DEPENDENCY, MALFORMED_OUTPUT, BUILD_MISSING.

Source: PFP@8050c66900899771766f33e8f5fdd200b7dd9120:lean4/AxiomCensus.lean (the
getEnv walk, run there on Lean 4.35.0 with Classical.choice allowed) and
eis/antibodies/ab_empty_axiom_audit_cannot_pass.json (an audit checked against a
declared inventory, so an empty or shortened list cannot pass). Rebuilt for Lean
4.33.0 with Omega's allowed sets; PFP's axiom_report.txt does not transfer.

Limits: Lean 4.33's collectAxioms reads per-module axiom tables written into the
.olean files at build time, so the census trusts that build. The constant walk uses
the module's constNames as stored in the environment header. A module whose source
has no declaration keyword (for example one emptied to comments) has zero constants
and is listed under empty_by_source, not refused; this is by design for the 20
report and aggregator modules, and a hollowed theorem module is caught instead by
the receipt gate (scripts/check_primitive_difference.py --verify-receipt).

The full run needs a built .lake (lake build). The unittest checks parsing and the
decision on recorded output; the Lean run is gated by OMEGA_TEST_AXIOM_CENSUS=1.

AuthorityEffect: None; operational census.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import re
import time
from pathlib import Path

try:  # Python 3.11+
    import tomllib
except ImportError:  # pragma: no cover - Python 3.9/3.10
    tomllib = None

ROOT = Path(__file__).resolve().parents[1]
MARKER = "OMEGA_AXIOM_CENSUS\t"
CEILING = frozenset({"propext", "Quot.sound"})
NEVER_ALLOWED = frozenset({"Classical.choice", "sorryAx"})
CULPRITS_SHOWN = 5

REFUSAL_CODES = (
    "CENSUS_EXIT_NONZERO",
    "MODULE_LIST_EMPTY",
    "MODULE_LIST_SHORT",
    "MODULE_NOT_REPORTED",
    "MODULE_HAS_NO_CONSTANTS",
    "DECLARED_AXIOM",
    "DISALLOWED_DEPENDENCY",
    "MALFORMED_OUTPUT",
    "BUILD_MISSING",
)


# ---------------------------------------------------------------- module list

def _lean_libs_fallback(text: str) -> list[dict]:
    """[[lean_lib]] name/roots only, for interpreters without tomllib."""
    libs = []
    for block in re.split(r"(?m)^\[\[lean_lib\]\]\s*$", text)[1:]:
        block = re.split(r"(?m)^\[", block)[0]
        block = re.sub(r"#[^\n]*", "", block)
        name = re.search(r'(?m)^name\s*=\s*"([^"]+)"', block)
        roots = re.search(r"(?ms)^roots\s*=\s*\[(.*?)\]", block)
        lib = {"name": name.group(1)} if name else {}
        if roots:
            lib["roots"] = re.findall(r'"([^"]+)"', roots.group(1))
        libs.append(lib)
    return libs


def lakefile_modules(path: Path = ROOT / "lakefile.toml") -> list[str]:
    text = path.read_text(encoding="utf-8")
    libs = tomllib.loads(text).get("lean_lib", []) if tomllib else _lean_libs_fallback(text)
    out: list[str] = []
    for lib in libs:
        roots = lib.get("roots") or [lib["name"]]
        for r in roots:
            if r not in out:
                out.append(r)
    return out


def gate_policies() -> dict[str, frozenset]:
    """Per-module allowed sets from the axiom gate, loaded without running it."""
    path = ROOT / "scripts/check_primitive_difference.py"
    spec = importlib.util.spec_from_file_location("omega_axiom_gate", path)
    gate = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gate)
    return {name: frozenset(cfg["allowed_axioms"]) for name, cfg in gate.MODULES.items()}


def allowed_for(module: str, policies: dict) -> tuple[frozenset, str]:
    if module in policies:
        return frozenset(policies[module]) - NEVER_ALLOWED, "check_primitive_difference.MODULES"
    return CEILING, "ceiling"


# ---------------------------------------------------------------- Lean program

def lean_name(module: str) -> str:
    return "`" + module


def render_lean(modules: list[str]) -> str:
    imports = "\n".join("import " + m for m in modules)
    names = ", ".join(lean_name(m) for m in modules)
    return f"""import Lean
{imports}

open Lean Elab Command in
run_cmd do
  let modules : List Name := [{names}]
  let env ← getEnv
  for m in modules do
    match env.getModuleIdx? m with
    | none =>
      IO.println ("{MARKER.strip()}" ++ "\\t" ++ (Json.compress <| Json.mkObj [
        ("module", toJson m.toString), ("present", toJson false)]))
    | some idx =>
      let names := env.header.moduleData[idx.toNat]!.constNames
      let mut declared : Array String := #[]
      let mut theorems := 0
      let mut perAxiom : Std.HashMap String (Array String) := {{}}
      for n in names do
        let some ci := env.find? n | continue
        if ci matches .axiomInfo _ then declared := declared.push n.toString
        if ci matches .thmInfo _ then theorems := theorems + 1
        let axs ← liftCoreM (Lean.collectAxioms n)
        for a in axs do
          let key := a.toString
          let prev := perAxiom.getD key #[]
          perAxiom := perAxiom.insert key (if prev.size < {CULPRITS_SHOWN} then prev.push n.toString else prev)
      let mut axiomRows : Array Json := #[]
      for (a, culprits) in perAxiom.toList do
        axiomRows := axiomRows.push (Json.mkObj [("axiom", toJson a), ("first_constants", toJson culprits)])
      IO.println ("{MARKER.strip()}" ++ "\\t" ++ (Json.compress <| Json.mkObj [
        ("module", toJson m.toString), ("present", toJson true),
        ("constants", toJson names.size), ("theorems", toJson theorems),
        ("declared_axioms", toJson declared), ("axioms", Json.arr axiomRows)]))
  IO.println ("{MARKER.strip()}" ++ "\\t" ++ (Json.compress <| Json.mkObj [("done", toJson modules.length)]))
"""


# ---------------------------------------------------------------- decision

def parse_output(stdout: str) -> tuple[list[dict], int | None]:
    rows, done = [], None
    for line in stdout.splitlines():
        if not line.startswith(MARKER):
            continue
        obj = json.loads(line[len(MARKER):])
        if not isinstance(obj, dict):
            raise ValueError("census row is not an object")
        if "done" in obj:
            done = obj["done"]
        else:
            rows.append(obj)
    return rows, done


DECLARATION = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|axiom|opaque|example)\b")


def source_declares(module: str, root: Path = ROOT) -> bool:
    """True when the module's source has a declaration keyword (False for report-only files)."""
    path = root / "lean4" / (module.replace(".", "/") + ".lean")
    return not path.is_file() or bool(DECLARATION.search(path.read_text(encoding="utf-8")))


def decide(expected: list[str], requested: list[str], returncode: int, stdout: str,
           policies: dict, declares=None) -> dict:
    """Decide the census from one recorded Lean run. Pure; no I/O.

    declares maps module -> whether its source declares anything; a module with zero
    constants is refused only when it declares something (or when declares is None).
    """
    refusals: list[dict] = []
    empty_by_source: list[str] = []
    if returncode != 0:
        refusals.append({"code": "CENSUS_EXIT_NONZERO", "returncode": returncode})
    if not requested:
        refusals.append({"code": "MODULE_LIST_EMPTY"})
    missing_req = [m for m in expected if m not in requested]
    if requested and (len(requested) < len(expected) or missing_req):
        refusals.append({"code": "MODULE_LIST_SHORT", "expected": len(expected),
                         "requested": len(requested), "missing": missing_req[:10]})
    try:
        rows, done = parse_output(stdout)
    except ValueError as exc:
        refusals.append({"code": "MALFORMED_OUTPUT", "detail": str(exc)})
        return {"refusals": refusals, "modules": []}
    if requested and done != len(requested):
        refusals.append({"code": "MALFORMED_OUTPUT", "detail": f"done marker {done!r}"})
    by_module = {}
    for row in rows:
        if not isinstance(row.get("module"), str) or row["module"] in by_module:
            refusals.append({"code": "MALFORMED_OUTPUT", "detail": "duplicate or unnamed row"})
            continue
        by_module[row["module"]] = row
    summary = []
    for module in requested:
        row = by_module.get(module)
        if row is None or row.get("present") is not True:
            refusals.append({"code": "MODULE_NOT_REPORTED", "module": module})
            continue
        if (type(row.get("constants")) is not int or not isinstance(row.get("axioms"), list)
                or not isinstance(row.get("declared_axioms"), list)
                or not all(isinstance(a, str) for a in row["declared_axioms"])
                or not all(isinstance(a, dict) and isinstance(a.get("axiom"), str)
                           and isinstance(a.get("first_constants", []), list)
                           for a in row["axioms"])):
            refusals.append({"code": "MALFORMED_OUTPUT", "module": module})
            continue
        if row["constants"] == 0:
            if declares is not None and declares.get(module) is False:
                empty_by_source.append(module)
            else:
                refusals.append({"code": "MODULE_HAS_NO_CONSTANTS", "module": module})
        allowed, source = allowed_for(module, policies)
        if row["declared_axioms"]:
            refusals.append({"code": "DECLARED_AXIOM", "module": module,
                             "axioms": row["declared_axioms"]})
        used = sorted(a["axiom"] for a in row["axioms"])
        for a in row["axioms"]:
            if a["axiom"] not in allowed and a["axiom"] not in row["declared_axioms"]:
                refusals.append({"code": "DISALLOWED_DEPENDENCY", "module": module,
                                 "axiom": a["axiom"], "first_constants": a.get("first_constants", []),
                                 "allowed": sorted(allowed), "policy": source})
        summary.append({"module": module, "constants": row["constants"],
                        "theorems": row.get("theorems"), "axioms": used,
                        "allowed": sorted(allowed), "policy": source})
    return {"refusals": refusals, "modules": summary, "empty_by_source": empty_by_source}


def codes(report: dict) -> list[str]:
    return sorted({r["code"] for r in report["refusals"]})


# ---------------------------------------------------------------- run

def lake_bin() -> str:
    tool = os.environ.get("OMEGA_LEAN_BIN")
    return str(Path(tool) / "lake") if tool else "lake"


def run_census(modules: list[str]) -> tuple[int, str, str, float]:
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="omega-census-", dir=ROOT / ".lake") as tmp:
        path = Path(tmp) / "EnvironmentAxiomCensus.lean"
        path.write_text(render_lean(modules), encoding="utf-8", newline="")
        start = time.monotonic()
        proc = subprocess.run([lake_bin(), "env", "lean", str(path)], cwd=ROOT,
                              capture_output=True, text=True, encoding="utf-8", errors="replace")
        return proc.returncode, proc.stdout, proc.stderr, time.monotonic() - start


def build_missing(modules: list[str], lib: Path = ROOT / ".lake/build/lib/lean") -> list[str]:
    return [m for m in modules if not (lib / (m.replace(".", "/") + ".olean")).is_file()]


def build_refusals(modules: list[str], lib: Path = ROOT / ".lake/build/lib/lean") -> list[dict]:
    """The BUILD_MISSING refusal main() reports before any Lean run; [] when built."""
    missing = build_missing(modules, lib)
    if not missing:
        return []
    return [{"code": "BUILD_MISSING", "modules": missing[:10], "count": len(missing)}]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--modules", nargs="*", help="override the module list (refused if short)")
    ap.add_argument("--report", type=Path, help="write the JSON report here")
    args = ap.parse_args(argv)
    expected = lakefile_modules()
    requested = expected if args.modules is None else list(args.modules)
    policies = gate_policies()
    missing = build_refusals(requested)
    if missing:
        report = {"refusals": missing, "modules": []}
    else:
        rc, out, err, secs = run_census(requested)
        declares = {m: source_declares(m) for m in requested}
        report = decide(expected, requested, rc, out, policies, declares)
        report["seconds"] = round(secs)
        if rc:
            report["stderr_tail"] = (out + err)[-2000:]
    report["label"] = "OPERATIONAL"
    report["refusal_codes"] = codes(report)
    report["modules_requested"] = len(requested)
    report["modules_expected"] = len(expected)
    report["constants_checked"] = sum(r["constants"] for r in report["modules"])
    report["distinct_axioms"] = sorted({a for r in report["modules"] for a in r["axioms"]})
    text = json.dumps(report, indent=1, sort_keys=True)
    if args.report:
        args.report.write_text(text + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in report.items() if k != "modules"}, indent=1, sort_keys=True))
    print("REFUSED" if report["refusals"] else "PASS")
    return 1 if report["refusals"] else 0


if __name__ == "__main__":
    sys.exit(main())
