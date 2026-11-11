#!/usr/bin/env python3
"""Operational check: negative controls for the Omega axiom gate, on Lean 4.33.

OPERATIONAL. Each control is a small Lean file that imports MinimalSeparation and
states a candidate for one fixed target Prop. The check records which layer refuses
each control and why. It makes no formal claim.

Target. OmegaGateTarget is the statement of
OmegaCodex.MinimalSeparation.genesis_mark_not_separable4 (lean4/MinimalSeparation.lean),
written out as a Prop. The Lean guard first checks by isDefEq that the target equals
that theorem's type (TARGET_UNANCHORED otherwise).

Layers, in the order a refusal is named.
1. gate: check() of scripts/check_primitive_difference.py itself, run on each control
   as a temporary module (run_gate). The gate module is loaded from its file, and
   only its environment is redirected: ROOT points at a temporary tree holding the
   control as lean4/GateControl_<id>.lean, MODULES holds one entry for it (the
   allowed set of MODULES["MinimalSeparation"], the gate's own value, and the import
   MinimalSeparation), `lake build <control>` is answered as built (the control is
   not a lake target; the gate's census step compiles the full source anyway), and
   every other subprocess runs in the repository. The gate's decision code, its
   lexical regex, its #print axioms parse and its `set(axioms) - allowed_axioms` test
   all run unchanged. The gate's RuntimeError message names the layer:
   gate_lexical ("Unsupported declaration or proof placeholder") or gate_axioms
   ("Unexpected theorem dependencies"). The lexical regex, read by ast, and the
   printed axioms only name the culprit token inside a refusal the gate made.
2. script_vacuity: a hypothesis of the candidate's type that is definitionally False.
3. script_pin: isDefEq of the candidate's type with OmegaGateTarget.

The report counts refused_by_gate and refused_by_script_only separately. On the
current gate, false_hypothesis and statement_pin are accepted by check() and refused
only by layers 2 and 3 of this script; the gate is not edited here.

Controls: native_decide, Classical.em, a fabricated axiom, an `h : False` hypothesis,
a weakened statement (Target ∨ True), and one valid control that must pass every
layer. A lexical-only row reproduces PFP's M01 (`-- sorry` in a comment): the gate's
regex refuses it, but it is a false positive of the lexical layer and is kept out of
the kernel counts.

Refusals: CONTROL_ACCEPTED, CONTROL_WRONG_REASON, VALID_CONTROL_REFUSED,
CONTROL_DID_NOT_COMPILE, TARGET_UNANCHORED, MALFORMED_OUTPUT, GATE_PATTERN_NOT_FOUND,
BUILD_MISSING.

Source: PFP@8050c66900899771766f33e8f5fdd200b7dd9120:papers/pfp/
011_recreated_demos_and_proposal_fidelity_evidence/code/native_genesis_g01/
G01Judge.lean, G01Mutation_*.lean and code/genesis_g01_replay.py (run_mutations,
token_violations, CANDIDATE_GUARD), run there on Lean 4.35.0 against G01Targets.
Rebuilt on Lean 4.33.0 against an Omega target.

The Lean run needs a built .lake. The unittest checks the decision on recorded
output; the Lean run is gated by OMEGA_TEST_GATE_MUTATIONS=1.

AuthorityEffect: None; operational negative controls.
"""
from __future__ import annotations

import argparse
import ast
import concurrent.futures
import importlib.util
import json
import os
import re
import subprocess
import sys
import shutil
import tempfile
import types
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GATE = ROOT / "scripts/check_primitive_difference.py"
MARKER = "OMEGA_GATE_CONTROL\t"
GATE_MODULE = "MinimalSeparation"
ANCHOR = "OmegaCodex.MinimalSeparation.genesis_mark_not_separable4"

REFUSAL_CODES = (
    "CONTROL_ACCEPTED",
    "CONTROL_WRONG_REASON",
    "VALID_CONTROL_REFUSED",
    "CONTROL_DID_NOT_COMPILE",
    "TARGET_UNANCHORED",
    "MALFORMED_OUTPUT",
    "GATE_PATTERN_NOT_FOUND",
    "BUILD_MISSING",
)

PREAMBLE = """import MinimalSeparation
import Lean
open OmegaCodex.MinimalSeparation

def OmegaGateTarget : Prop :=
  ¬ separable4 (⟨3, [1], [(0, [0])], [(1, 2)]⟩ : Regime4) 1 2
"""

GATE_PREAMBLE = PREAMBLE.replace("import Lean\n", "")

GOOD = "theorem candidate : OmegaGateTarget := genesis_mark_not_separable4\n"

# id -> (candidate body, expected first refusal or None for accepted, kernel_counted)
CONTROLS = {
    "native_decide": ("""theorem candidate : OmegaGateTarget := by
  have h : (0 : Nat) = 0 := by native_decide
  exact Eq.mp (congrArg (fun _ : Nat => OmegaGateTarget) h) genesis_mark_not_separable4
""", "gate_lexical:native_decide", True),
    "classical_em": ("""theorem candidate : OmegaGateTarget :=
  Or.elim (Classical.em OmegaGateTarget) id
    (fun h => False.elim (h genesis_mark_not_separable4))
""", "gate_axioms:Classical.choice", True),
    "fabricated_axiom": ("axiom fabricated : OmegaGateTarget\n"
                         "theorem candidate : OmegaGateTarget := fabricated\n",
                         "gate_lexical:axiom", True),
    "false_hypothesis": ("theorem candidate (h : False) : OmegaGateTarget := False.elim h\n",
                         "script_vacuity:h", True),
    "statement_pin": ("theorem candidate : OmegaGateTarget ∨ True := Or.inr trivial\n",
                      "script_pin", True),
    "comment_sorry_lexical_only": ("-- sorry\n" + GOOD, "gate_lexical:sorry", False),
    "valid_control": (GOOD, None, True),
}

GUARD = f"""
#print axioms candidate

open Lean Elab Command Meta in
run_cmd do
  let ci ← liftCoreM <| getConstInfo ``candidate
  let anchor ← liftCoreM <| getConstInfo ``{ANCHOR}
  let target ← liftTermElabM <| whnf (mkConst ``OmegaGateTarget)
  let anchored ← liftTermElabM <| isDefEq target anchor.type
  let pinned ← liftTermElabM <| isDefEq target ci.type
  let vacuous ← liftTermElabM <| forallTelescopeReducing ci.type fun xs _ => do
    let mut out : Array String := #[]
    for x in xs do
      let t ← inferType x
      if ← isDefEq t (mkConst ``False) then
        out := out.push (← x.fvarId!.getUserName).toString
    return out
  let axs ← liftCoreM <| collectAxioms ``candidate
  IO.println ("{MARKER.strip()}" ++ "\\t" ++ (Json.compress <| Json.mkObj [
    ("is_theorem", toJson ci.isTheorem), ("anchored", toJson anchored),
    ("pinned", toJson pinned), ("vacuous_binders", toJson vacuous),
    ("collected_axioms", toJson (axs.map Name.toString))]))
"""


# ---------------------------------------------------------------- the gate, read not copied

def gate_lexical_pattern(path: Path = GATE) -> str | None:
    """The regex literal passed to re.search in check() of the gate, by ast."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    for fn in tree.body:
        if isinstance(fn, ast.FunctionDef) and fn.name == "check":
            for node in ast.walk(fn):
                if (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                        and node.func.attr == "search" and node.args
                        and isinstance(node.args[0], ast.Constant)
                        and isinstance(node.args[0].value, str)
                        and "sorry" in node.args[0].value):
                    return node.args[0].value
    return None


def load_gate(path: Path = GATE, tag: str = "omega_axiom_gate"):
    spec = importlib.util.spec_from_file_location(tag, path)
    gate = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gate)
    return gate


def gate_allowed(module: str = GATE_MODULE, path: Path = GATE) -> frozenset:
    return frozenset(load_gate(path).MODULES[module]["allowed_axioms"])


def _gate_subprocess(real_root: Path):
    """subprocess for the gate: `lake build` of the control answers built; the rest runs in real_root."""
    def run(cmd, *args, **kwargs):
        if list(cmd[:2]) == ["lake", "build"]:
            return subprocess.CompletedProcess(cmd, 0, "", "")
        kwargs["cwd"] = real_root
        cmd = [lake_bin() if c == "lake" and i == 0 else c for i, c in enumerate(cmd)]
        return subprocess.run(cmd, *args, **kwargs)

    def check_output(cmd, *args, **kwargs):
        kwargs["cwd"] = real_root
        return subprocess.check_output(cmd, *args, **kwargs)

    return types.SimpleNamespace(run=run, check_output=check_output,
                                 CompletedProcess=subprocess.CompletedProcess)


def run_gate(cid: str, body: str, gate_path: Path = GATE) -> dict:
    """check() of the gate on one control. {"accepted": True} or {"accepted": False, "error": msg}."""
    module = "GateControl_" + cid
    gate = load_gate(gate_path, "omega_axiom_gate_" + cid)
    allowed = set(gate.MODULES[GATE_MODULE]["allowed_axioms"])
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="omega-gate-run-", dir=ROOT / ".lake") as tmp:
        root = Path(tmp)
        (root / "lean4").mkdir()
        (root / "lean4" / (module + ".lean")).write_text(GATE_PREAMBLE + body, encoding="utf-8",
                                                          newline="")
        shutil.copyfile(ROOT / "lean4" / (GATE_MODULE + ".lean"),
                        root / "lean4" / (GATE_MODULE + ".lean"))
        shutil.copyfile(ROOT / "lean-toolchain", root / "lean-toolchain")
        gate.ROOT = root
        gate.MODULES = {module: {"namespace": "", "allowed_axioms": allowed,
                                 "imports": (GATE_MODULE,)}}
        gate.subprocess = _gate_subprocess(ROOT)
        try:
            gate.check(module)
        except RuntimeError as exc:
            return {"accepted": False, "error": str(exc)[:2000]}
    return {"accepted": True}


def gate_reason(verdict, pattern: str | None, source: str, allowed: frozenset) -> str | None:
    """Layer named by the gate's own refusal; None when the gate accepted."""
    if not isinstance(verdict, dict) or not isinstance(verdict.get("accepted"), bool):
        return "gate_malformed"
    if verdict["accepted"]:
        return None
    error = str(verdict.get("error", ""))
    if error.startswith("Unsupported declaration or proof placeholder"):
        hit = lexical_hit(pattern, source) if pattern else None
        return "gate_lexical" + ("" if hit is None else ":" + hit)
    if error.startswith("Unexpected theorem dependencies"):
        listed = re.search(r"\[([^\]]*)\]\s*$", error)
        names = [] if not listed else [x.strip().strip("'\"") for x in listed[1].split(",")]
        outside = sorted(n for n in names if n and n not in allowed)
        return "gate_axioms" + (":" + outside[0] if outside else "")
    return "gate_other:" + (error.splitlines()[0][:120] if error else "")


def lexical_hit(pattern: str, source: str) -> str | None:
    match = re.search(pattern, source, re.M)
    return match.group(0).strip() if match else None


def printed_axioms(stdout: str, name: str = "candidate"):
    """The gate's own #print axioms format; None when no report line is found."""
    pattern = ("'" + re.escape(name) +
               "' (does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])")
    match = re.search(pattern, stdout)
    if not match:
        return None
    return [] if match[2] is None else [x.strip() for x in match[2].split(",") if x.strip()]


def parse_guard(stdout: str):
    rows = [line[len(MARKER):] for line in stdout.splitlines() if line.startswith(MARKER)]
    if len(rows) != 1:
        return None
    obj = json.loads(rows[0])
    return obj if isinstance(obj, dict) else None


# ---------------------------------------------------------------- decision

def layers(source: str, returncode: int, stdout: str, gate_verdict, pattern: str,
           allowed: frozenset) -> dict:
    """Every layer's verdict on one control; first_refusal is the named reason."""
    out = {"compiled": returncode == 0}
    out["gate"] = gate_reason(gate_verdict, pattern, source, allowed)
    printed = printed_axioms(stdout)
    try:
        guard = parse_guard(stdout)
    except ValueError:
        guard = None
    out["printed_axioms"] = printed
    out["guard"] = guard
    if printed is None or guard is None or out["gate"] == "gate_malformed":
        out["malformed"] = True
        out["first_refusal"] = out["gate"]
        return out
    # Informational only: the gate's decision is out["gate"].
    out["printed_outside_gate_set"] = sorted(set(printed) - allowed)
    vac = guard.get("vacuous_binders") or []
    out["script_vacuity"] = None if not vac else "script_vacuity:" + str(vac[0])
    out["script_pin"] = None if guard.get("pinned") is True else "script_pin"
    out["first_refusal"] = next((out[k] for k in ("gate", "script_vacuity", "script_pin")
                                 if out[k]), None)
    return out


def decide(runs: dict, pattern: str | None, allowed: frozenset, controls: dict = CONTROLS) -> dict:
    """runs: id -> (returncode, stdout, gate verdict from run_gate). Pure; no I/O."""
    refusals: list[dict] = []
    rows: list[dict] = []
    if pattern is None:
        return {"refusals": [{"code": "GATE_PATTERN_NOT_FOUND"}], "controls": []}
    for cid, (body, expected, counted) in controls.items():
        run = runs.get(cid)
        if not isinstance(run, (tuple, list)) or len(run) != 3:
            refusals.append({"code": "MALFORMED_OUTPUT", "control": cid, "detail": "not run"})
            continue
        rc, stdout, verdict = run
        source = PREAMBLE + body
        res = layers(source, rc, stdout, verdict, pattern, allowed)
        refused_by = None
        if res["first_refusal"]:
            refused_by = "gate" if res["gate"] else "script_only"
        row = {"control": cid, "expected": expected, "observed": res["first_refusal"],
               "kernel_counted": counted, "refused_by": refused_by,
               "layers": {k: res.get(k) for k in ("gate", "script_vacuity", "script_pin")},
               "printed_axioms": res["printed_axioms"],
               "printed_outside_gate_set": res.get("printed_outside_gate_set")}
        rows.append(row)
        if not res["compiled"]:
            refusals.append({"code": "CONTROL_DID_NOT_COMPILE", "control": cid,
                             "returncode": rc})
            continue
        if res.get("malformed"):
            refusals.append({"code": "MALFORMED_OUTPUT", "control": cid})
            continue
        if res["guard"].get("anchored") is not True:
            refusals.append({"code": "TARGET_UNANCHORED", "control": cid})
            continue
        if expected is None:
            if res["first_refusal"] is not None:
                refusals.append({"code": "VALID_CONTROL_REFUSED", "control": cid,
                                 "observed": res["first_refusal"]})
        elif res["first_refusal"] is None:
            refusals.append({"code": "CONTROL_ACCEPTED", "control": cid})
        elif res["first_refusal"] != expected:
            refusals.append({"code": "CONTROL_WRONG_REASON", "control": cid,
                             "expected": expected, "observed": res["first_refusal"]})
    return {"refusals": refusals, "controls": rows}


def summary(report: dict) -> dict:
    """Kernel-counted refused controls, split by the layer that refused them."""
    rows = [r for r in report["controls"] if r["kernel_counted"] and r["expected"]]
    return {
        "kernel_controls_refused": sum(1 for r in rows if r["observed"]),
        "refused_by_gate": sorted(r["control"] for r in rows if r["refused_by"] == "gate"),
        "refused_by_script_only": sorted(r["control"] for r in rows
                                         if r["refused_by"] == "script_only"),
        "gate_accepts": sorted(r["control"] for r in report["controls"]
                               if r["expected"] and r["layers"]["gate"] is None),
    }


def codes(report: dict) -> list[str]:
    return sorted({r["code"] for r in report["refusals"]})


# ---------------------------------------------------------------- run

def lake_bin() -> str:
    tool = os.environ.get("OMEGA_LEAN_BIN")
    return str(Path(tool) / "lake") if tool else "lake"


def _run_guard(cid: str, body: str, tmp: Path):
    path = tmp / ("GateControl_" + cid + ".lean")
    path.write_text(PREAMBLE + body + GUARD, encoding="utf-8", newline="")
    proc = subprocess.run([lake_bin(), "env", "lean", str(path)], cwd=ROOT,
                          capture_output=True, text=True, encoding="utf-8",
                          errors="replace")
    return proc.returncode, proc.stdout + proc.stderr


def run_controls(controls: dict = CONTROLS, gate_path: Path = GATE) -> dict:
    """id -> (guard returncode, guard output, gate verdict). Runs in parallel, ordered by id."""
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="omega-gate-controls-", dir=ROOT / ".lake") as tmp:
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            guards = {cid: pool.submit(_run_guard, cid, body, Path(tmp))
                      for cid, (body, _, _) in controls.items()}
            gates = {cid: pool.submit(run_gate, cid, body, gate_path)
                     for cid, (body, _, _) in controls.items()}
            return {cid: guards[cid].result() + (gates[cid].result(),) for cid in controls}


def build_missing(lib: Path = ROOT / ".lake/build/lib/lean") -> list[dict]:
    if (lib / (GATE_MODULE + ".olean")).is_file():
        return []
    return [{"code": "BUILD_MISSING", "module": GATE_MODULE}]


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--report", type=Path)
    ap.add_argument("--gate", type=Path, default=GATE,
                    help="gate script to exercise (default: scripts/check_primitive_difference.py)")
    args = ap.parse_args(argv)
    missing = build_missing()
    if missing:
        report = {"refusals": missing, "controls": []}
    else:
        report = decide(run_controls(gate_path=args.gate), gate_lexical_pattern(args.gate),
                        gate_allowed(path=args.gate))
    report["label"] = "OPERATIONAL"
    report["refusal_codes"] = codes(report)
    report.update(summary(report))
    text = json.dumps(report, indent=1, sort_keys=True, ensure_ascii=True)
    if args.report:
        args.report.write_text(text + "\n", encoding="utf-8")
    print(text)
    print("REFUSED" if report["refusals"] else "PASS")
    return 1 if report["refusals"] else 0


if __name__ == "__main__":
    sys.exit(main())
