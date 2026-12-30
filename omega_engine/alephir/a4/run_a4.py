"""EPIC000 A4 — scored end-to-end run for the frozen held-out graph.

    (cd omega_engine/alephir && python a4/run_a4.py [--work-dir DIR])

What this run does, in the frozen order (see ``FREEZE.md``):

1. Verifies ``A4-input.json`` against its pinned SHA-256 and checks
   that the committed ``certificates.json`` and the committed Lean
   module ``fm/lean/AlephIR/A4Cases.lean`` are byte-identical to a
   fresh regeneration by ``generate_a4.py`` (drift fails the run).
2. Times candidate generation in-process (kept separate from
   checking; generation is never scored as checking or vice versa).
3. Builds the AlephIR library (which now includes ``AlephIR.A4Cases``).
4. Arm 1 (bare WDP) and Arm 2 (integrated AlephIR, checker side):
   four generated Lean files — one per case per arm — each checked
   with ``lake env lean`` and timed/measured individually. Arm 1
   files contain only WDP-checker verdicts; Arm 2 files only
   Aleph-checker verdicts on the translated certificates plus the
   bridge soundness applications. Each file carries that case's
   certificate and its three mutations for that checker.
5. Arm 2 (A3 path): exports the five A3 modules plus
   ``AlephIR.A4Cases`` WITH proof bodies, reconciles receipts and
   per-module counts, ingests into a FRESH SQLite database through
   the Rust ``aleph-ir`` binary, verifies the A3 bridge requirements
   with the merged A3 verifier, and queries the case-answer
   declarations and their required dependency edges.
6. Negative control: copies the fresh database, deletes the
   ``caseA_derivable -> proof_sound`` dependency rows, and requires
   the case-edge verification to refuse the copy.
7. Runs ``tests/A4CaseChecks.lean`` (headline verdicts + axiom audit).

Writes ``A4-replay.json`` beside this file and prints a JSON
summary; exit code is nonzero on any failure. Name matches and
dependency edges in the index are RETRIEVAL evidence only: Lean
checked the theorems. AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time
import tracemalloc
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))

import generate_a4  # noqa: E402
from aleph_ir.domain.export_receipt import SCHEMA as EXPORT_RECEIPT_SCHEMA  # noqa: E402
from aleph_ir.domain.export_receipt import parse_export_receipts  # noqa: E402
from aleph_ir.entrypoints import wdp_reasoning as a3  # noqa: E402
from aleph_ir.infrastructure import executables  # noqa: E402

CASE_MODULE = ("AlephIR.A4Cases", "AlephIR/A4Cases.olean")
MODULES = list(a3.MODULES) + [CASE_MODULE]

CASE_EDGES = {
    "AlephIR.A4Cases.caseA_derivable": {"AlephIR.WdpReasoning.proof_sound"},
    "AlephIR.A4Cases.caseB_not_derivable":
        {"AlephIR.WdpReasoning.countermodel_sound"},
}
CASE_DECLS = [
    "AlephIR.A4Cases.caseA_derivable",
    "AlephIR.A4Cases.caseB_not_derivable",
    "AlephIR.A4Cases.caseA_wdp_proof_accepted",
    "AlephIR.A4Cases.caseA_aleph_proof_accepted",
    "AlephIR.A4Cases.caseB_wdp_countermodel_accepted",
    "AlephIR.A4Cases.caseB_aleph_countermodel_accepted",
]

WDP = "WitnessedDifference.ExecutableReasoning"
ALEPH = "WitnessedReasoning.Executable"

ARM_CASES = {
    "A": {
        "wdp": [
            f"example : {WDP}.checkProof theoryA 13 proofA = true := by decide",
            f"example : {WDP}.checkProof theoryA 13 proofAWrongGoal = false := by decide",
            f"example : {WDP}.checkProof theoryA 13 proofAChangedTheory = false := by decide",
            f"example : {WDP}.checkProof theoryA 13 proofACorruptStep = false := by decide",
        ],
        "aleph": [
            f"example : {ALEPH}.checkProof (translateTheory theoryA) 13 (translateProof proofA) = true := by decide",
            f"example : {ALEPH}.checkProof (translateTheory theoryA) 13 (translateProof proofAWrongGoal) = false := by decide",
            f"example : {ALEPH}.checkProof (translateTheory theoryA) 13 (translateProof proofAChangedTheory) = false := by decide",
            f"example : {ALEPH}.checkProof (translateTheory theoryA) 13 (translateProof proofACorruptStep) = false := by decide",
            "example : WitnessedDifference.WitnessedReasoning.Derivable theoryA.abstract 13 := proof_sound (T := theoryA) (goal := 13) (p := proofA) (by decide)",
        ],
        "accepted": "proof",
    },
    "B": {
        "wdp": [
            f"example : {WDP}.checkCountermodel theoryB 13 modelB = true := by decide",
            f"example : {WDP}.checkCountermodel theoryB 13 modelBWrongGoal = false := by decide",
            f"example : {WDP}.checkCountermodel theoryB 13 modelBChangedTheory = false := by decide",
            f"example : {WDP}.checkCountermodel theoryB 13 modelBFlip2 = false := by decide",
        ],
        "aleph": [
            f"example : {ALEPH}.checkCountermodel (translateTheory theoryB) 13 (translateModel modelB) = true := by decide",
            f"example : {ALEPH}.checkCountermodel (translateTheory theoryB) 13 (translateModel modelBWrongGoal) = false := by decide",
            f"example : {ALEPH}.checkCountermodel (translateTheory theoryB) 13 (translateModel modelBChangedTheory) = false := by decide",
            f"example : {ALEPH}.checkCountermodel (translateTheory theoryB) 13 (translateModel modelBFlip2) = false := by decide",
            "example : ¬ WitnessedDifference.WitnessedReasoning.Derivable theoryB.abstract 13 := countermodel_sound (T := theoryB) (goal := 13) (m := modelB) (by decide)",
        ],
        "accepted": "countermodel",
    },
}

_MEASURE_WRAPPER = r"""
import json, os, signal, subprocess, sys, time
try:
    import resource
except ImportError:  # Windows: peak RSS is not measured (reported null)
    resource = None
cmd = json.loads(sys.argv[1])
started = time.perf_counter()
proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                        start_new_session=(os.name != "nt"), text=True)
try:
    stdout, stderr = proc.communicate(timeout=900)
except subprocess.TimeoutExpired:
    if os.name == "nt":  # kill the whole tree (lake starts lean children)
        subprocess.run(["taskkill", "/F", "/T", "/PID", str(proc.pid)],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                       check=False)
        proc.kill()
    else:
        os.killpg(proc.pid, signal.SIGKILL)
    stdout, stderr = proc.communicate()
    proc.returncode = 124
wall = time.perf_counter() - started
peak_kb = None
if resource is not None:
    peak_kb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    if sys.platform == "darwin":
        peak_kb //= 1024
sys.stdout.write(stdout)
sys.stderr.write(stderr + "\n")
print(json.dumps({"exit_code": proc.returncode, "wall_seconds": round(wall, 3),
                  "peak_child_rss_kb": peak_kb}), file=sys.stderr)
sys.exit(0)
"""


def measure(cmd: list[str], cwd: Path, env_extra: dict | None = None) -> dict:
    """Run cmd under a measuring wrapper: wall time + peak child RSS."""
    env = dict(os.environ)
    if env_extra:
        env.update(env_extra)
    proc = subprocess.run(
        [sys.executable, "-c", _MEASURE_WRAPPER, json.dumps(cmd)],
        cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True)
    stderr, _, last = proc.stderr.rstrip().rpartition("\n")
    if proc.returncode:
        raise a3.PipelineError(f"measurement failed: {proc.stderr[-500:]}")
    stats = json.loads(last)
    return {"exit_code": stats["exit_code"],
            "wall_seconds": stats["wall_seconds"],
            "peak_child_rss_kb": stats["peak_child_rss_kb"],
            "stdout": proc.stdout, "stderr": stderr}


def arm_file(arm: str, lines: list[str], certs: dict) -> str:
    # Both arms elaborate the same data without importing compiled answers.
    header = ("import WitnessedDifference.ExecutableReasoning\n"
              f"abbrev WTheory := {WDP}.FiniteTheory\n"
              f"abbrev WProof := {WDP}.ProofCertificate\n"
              f"abbrev WModel := {WDP}.ModelCertificate"
              if arm == "wdp" else
              "import AlephIR.WdpReasoning\nopen AlephIR.WdpReasoning")
    return "\n".join([header, *generate_a4.case_definitions(certs), *lines, ""])


def score(m: dict, accepted: str) -> str:
    peak = m["peak_child_rss_kb"]  # None where not measured (Windows)
    if (m["exit_code"] == 124 or m["wall_seconds"] > 900
            or (peak is not None and peak > 4 * 1024**2)):
        return "timeout"
    return "refusal" if m["exit_code"] else "accepted " + accepted


def validate_audit(lines: list[str]) -> None:
    expected = set(a3.REQUIRED_EDGES) | set(CASE_DECLS)
    seen = set()
    for line in lines:
        name, sep, axioms = line.partition(" depends on axioms: [")
        if sep and axioms.endswith("]"):
            if not set(axioms[:-1].split(", ")) <= {"propext", "Quot.sound"}:
                raise a3.PipelineError(f"unexpected axiom: {line}")
        elif line.endswith(" does not depend on any axioms"):
            name = line.removesuffix(" does not depend on any axioms")
        else:
            raise a3.PipelineError(f"invalid axiom report: {line}")
        seen.add(name.strip("'"))
    if seen != expected or len(lines) != len(expected):
        raise a3.PipelineError("incomplete or duplicate axiom audit")


def check_case_edges(bin_path: Path, db_path: Path, compiler: str) -> dict:
    """Verify the case-answer declarations and their required edges in
    the fresh index; raise a3.PipelineError on any defect."""
    retrieved = {}
    for name in CASE_DECLS:
        rows = a3.engine(bin_path, ["query", "--db", str(db_path),
                                    "--name", name])
        exact = [r for r in rows if r.get("name") == name]
        if len(exact) != 1:
            raise a3.PipelineError(
                f"query for {name}: expected exactly one declaration, "
                f"got {len(exact)}")
        if (exact[0].get("module") != "AlephIR.A4Cases"
                or exact[0].get("package") != a3.PACKAGE
                or exact[0].get("kind") != "theorem"):
            raise a3.PipelineError(f"wrong declaration identity for {name}")
        if exact[0].get("checked_toolchain") != compiler:
            raise a3.PipelineError(
                f"{name}: checked_toolchain from a different build")
    for theorem, required in CASE_EDGES.items():
        deps = a3.engine(bin_path, ["deps", "--db", str(db_path),
                                    "--name", theorem, "--depth", "1"])
        if not deps.get("index_coverage_complete"):
            raise a3.DependencyError(f"{theorem}: index coverage incomplete")
        a3._check_edges(deps.get("nodes", []), required, compiler,
                        {name: "AlephIR.WdpReasoning" for name in required})
        retrieved[theorem] = sorted(required)
    return retrieved


def negative_control(bin_path: Path, db_path: Path, compiler: str,
                     work: Path) -> dict:
    broken = work / "index-broken.sqlite"
    shutil.copyfile(db_path, broken)
    conn = sqlite3.connect(broken)
    try:
        cur = conn.execute(
            "DELETE FROM decl_dep WHERE decl_id = "
            "(SELECT id FROM declaration WHERE name = ?) "
            "AND target_name = ?",
            ("AlephIR.A4Cases.caseA_derivable",
             "AlephIR.WdpReasoning.proof_sound"))
        deleted = cur.rowcount
        conn.commit()
    finally:
        conn.close()
    if deleted < 1:
        raise a3.PipelineError("negative control: no edge was deleted")
    try:
        check_case_edges(bin_path, broken, compiler)
    except a3.DependencyError as exc:
        return {"edge_deleted": "AlephIR.A4Cases.caseA_derivable -> "
                "AlephIR.WdpReasoning.proof_sound",
                "rows_deleted": deleted,
                "verification_failed_as_required": True,
                "failure": str(exc)[:300]}
    raise a3.PipelineError(
        "negative control FAILED: verification accepted a database "
        "with a required case dependency edge deleted")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="run_a4")
    parser.add_argument("--work-dir", type=Path, default=None)
    parser.add_argument("--evidence", type=Path,
                        default=HERE / "A4-replay.json")
    args = parser.parse_args(argv)

    root = a3.repo_root()
    fm_lean = root / "fm" / "lean"
    ev: dict = {"schema": "aleph_ir.a4_evidence/v1",
                "authority_effect": "None",
                "base_note": "see FREEZE.md for the pinned base"}
    try:
        bindir = a3.lean_bindir()
        lean = str(executables.tool_path(bindir, "lean"))
        lake = str(executables.tool_path(bindir, "lake"))
        path_extra = {"PATH": f"{bindir}{os.pathsep}{os.environ.get('PATH', '')}"}
        bin_path = a3.aleph_ir_binary(root)
        if args.work_dir:
            args.work_dir.mkdir(parents=True, exist_ok=True)
            work_ctx = a3._fixed_dir(args.work_dir)
        else:
            work_ctx = tempfile.TemporaryDirectory(prefix="a4-run-")
        with work_ctx as work:
            work = Path(work)
            # 1. Frozen input + regeneration identity.
            data = generate_a4.load_input()
            started = time.perf_counter()
            tracemalloc.start()
            certs = generate_a4.generate(data)
            _, gen_peak = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            gen_wall = time.perf_counter() - started
            committed = json.loads((HERE / "certificates.json").read_text())
            strip = lambda c: {k: v for k, v in c.items() if k != "generation"}  # noqa: E731
            if strip(committed) != strip(certs):
                raise a3.PipelineError(
                    "certificates.json drifts from regeneration")
            lean_source = (fm_lean / "AlephIR" / "A4Cases.lean").read_text()
            if lean_source != generate_a4.render_lean(certs):
                raise a3.PipelineError(
                    "AlephIR/A4Cases.lean drifts from regeneration")
            ev["input_sha256"] = generate_a4.INPUT_SHA256
            ev["generation"] = {
                "wall_seconds": round(gen_wall, 4),
                "peak_memory_bytes_tracemalloc": gen_peak,
                "manual_steps": [],
                "answers": {c: certs["cases"][c]["answer"] for c in ("A", "B")},
                "least_closures": {c: certs["cases"][c]["least_closure"]
                                   for c in ("A", "B")},
                "edge_counts": {c: certs["cases"][c]["edge_count"]
                                for c in ("A", "B")},
                "rule_counts": {c: certs["cases"][c]["rule_count"]
                                for c in ("A", "B")},
                "cross_check": "own exhaustive enumeration of all 32768 "
                               "subsets per case agrees with forward "
                               "chaining (labelled recomputation, not "
                               "the reviewer's reference)",
            }
            if gen_wall > 300 or gen_peak > 4 * 1024**3:
                raise a3.PipelineError("generation timeout")
            # 2. Build (includes the compiled case results).
            m = measure([lake, "build", "@Eschaton/AlephIR"], fm_lean,
                        path_extra)
            ev["lake_build"] = {k: m[k] for k in
                                ("exit_code", "wall_seconds",
                                 "peak_child_rss_kb")}
            if m["exit_code"] != 0:
                raise a3.PipelineError(
                    f"lake build failed: {m['stderr'][-1500:]}")
            build_lib = fm_lean / ".lake" / "build" / "lib" / "lean"
            pairs = []
            for module, rel in MODULES:
                olean = build_lib / rel
                if not olean.exists():
                    raise a3.PipelineError(f"missing built olean for {module}")
                pairs.append((module, olean))
            # 3. Arms 1 and 2, per case: checker files.
            failures = []
            ev["arms"] = {}
            for arm in ("wdp", "aleph"):
                ev["arms"][arm] = {}
                for case in ("A", "B"):
                    path = work / f"arm_{arm}_case{case}.lean"
                    path.write_text(arm_file(arm, ARM_CASES[case][arm], certs))
                    m = measure([lake, "env", "lean", str(path)], fm_lean,
                                path_extra)
                    outcome = score(m, ARM_CASES[case]["accepted"])
                    ev["arms"][arm][case] = {
                        "outcome": outcome,
                        "exit_code": m["exit_code"],
                        "wall_seconds": m["wall_seconds"],
                        "peak_child_rss_kb": m["peak_child_rss_kb"],
                        "manual_steps": 0,
                        "checks_in_file": len(ARM_CASES[case][arm]),
                    }
                    if outcome in {"timeout", "refusal"}:
                        failures.append(f"{arm} {case}: {outcome} "
                                        + (m["stdout"] + m["stderr"])[-500:])
            if failures:
                raise a3.PipelineError("\n".join(failures))
            # 4. A3 path: proof-bearing export, fresh ingestion, queries.
            indexing_started = time.perf_counter()
            records_path = work / "records.jsonl"
            stderr_path = work / "export.stderr"
            cmd = [lean, "--run", str(fm_lean / "AlephIR" / "ExportIR.lean"),
                   "--pairs", "--include-proofs"]
            for module, olean in pairs:
                cmd += [module, str(olean)]
            with open(records_path, "w") as out, \
                    open(stderr_path, "w") as err:
                proc = subprocess.run(cmd, cwd=fm_lean,
                                      env={**os.environ, **path_extra},
                                      stdout=out, stderr=err, text=True)
            if proc.returncode != 0:
                raise a3.PipelineError(f"export failed (exit {proc.returncode})")
            receipts = parse_export_receipts(stderr_path.read_text())
            if len(receipts) != len(pairs):
                raise a3.PipelineError(
                    f"expected {len(pairs)} receipts, got {len(receipts)}")
            compiler = (fm_lean / "lean-toolchain").read_text().strip().split(":v")[-1]
            requested = dict(pairs)
            per_module: dict[str, dict] = {}
            for receipt in receipts:
                module = receipt.get("module_identity")
                if receipt.get("schema") != EXPORT_RECEIPT_SCHEMA:
                    raise a3.PipelineError(f"{module}: wrong receipt schema")
                if receipt.get("module_identity_complete") is not True \
                        or receipt.get("process_outcome") != "emitted" \
                        or receipt.get("truncation") is not False:
                    raise a3.PipelineError(f"{module}: incomplete export")
                if receipt.get("proof_body_policy") != a3.PROOF_BODY_POLICY \
                        or receipt.get("theorem_body_is_extracted_proof") \
                        is not True:
                    raise a3.PipelineError(
                        f"{module}: proof-body policy not honoured")
                if module not in requested or module in per_module:
                    raise a3.PipelineError(
                        f"unexpected or duplicate module: {module}")
                a3._check_artifact(receipt, requested[module], compiler)
                per_module[module] = {"exported": receipt.get("records_emitted"),
                                      "inserted": None}
            if set(per_module) != {m for m, _ in pairs}:
                raise a3.PipelineError("receipt modules != requested modules")
            counts: dict[str, int] = {}
            with open(records_path) as fh:
                for line in fh:
                    if line.strip():
                        record = json.loads(line)
                        module = record["module"]
                        if (module not in requested
                                or record.get("source_file") != str(requested[module])
                                or (record.get("kind") == "theorem"
                                    and not record.get("body_tree"))):
                            raise a3.PipelineError(
                                f"invalid source or missing proof: {module}")
                        counts[module] = counts.get(module, 0) + 1
            for module, entry in per_module.items():
                if counts.get(module) != entry["exported"]:
                    raise a3.PipelineError(
                        f"{module}: receipt {entry['exported']} != record "
                        f"lines {counts.get(module)}")
            db_path = work / "index.sqlite"
            if db_path.exists():
                raise a3.PipelineError("index database is not fresh")
            payload = a3.engine(bin_path, [
                "ingest", "--db", str(db_path), "--input",
                str(records_path), "--compiler", compiler,
                "--proof-body-policy", a3.PROOF_BODY_POLICY,
                "--package", a3.PACKAGE])
            total_exported = sum(e["exported"] for e in per_module.values())
            if payload.get("declarations_inserted") != total_exported:
                raise a3.PipelineError(
                    f"ingest inserted {payload.get('declarations_inserted')} "
                    f"!= exported {total_exported}")
            for module, entry in per_module.items():
                rows = a3.engine(bin_path, ["query", "--db", str(db_path),
                                            "--module", module,
                                            "--limit", "100000"])
                entry["inserted"] = len(rows)
                if entry["inserted"] != entry["exported"]:
                    raise a3.PipelineError(
                        f"{module}: inserted {entry['inserted']} != "
                        f"exported {entry['exported']}")
            ev["a3_path"] = {
                "receipts": len(receipts),
                "per_module": per_module,
                "declarations_indexed": total_exported,
                "ingest": {
                    "declarations_inserted": payload.get("declarations_inserted"),
                    "deps_inserted": payload.get("deps_inserted"),
                    "snapshot_digest": payload.get("snapshot_digest")},
                "bridge_queries": a3.verify_index(bin_path, db_path, compiler),
                "case_queries": check_case_edges(bin_path, db_path, compiler),
                "evidence_kind": "name matches and dependency edges are "
                                 "retrieval evidence only; Lean checked "
                                 "the theorems",
            }
            ev["a3_path"]["shared_wall_seconds"] = round(
                time.perf_counter() - indexing_started, 3)
            ev["negative_control"] = negative_control(
                bin_path, db_path, compiler, work)
            # 5. Compiled checks file + axiom audit.
            checks = (root / "omega_engine" / "alephir"
                                    / "tests" / "A4CaseChecks.lean")
            m = measure([lake, "env", "lean", str(checks)], fm_lean,
                        path_extra)
            ev["case_checks_file"] = {
                "exit_code": m["exit_code"],
                "wall_seconds": m["wall_seconds"],
                "peak_child_rss_kb": m["peak_child_rss_kb"],
                "axiom_audit": [ln.strip() for ln in m["stdout"].splitlines()
                                if "depends on axioms" in ln
                                or "does not depend" in ln],
            }
            if m["exit_code"] != 0:
                raise a3.PipelineError(
                    f"A4CaseChecks.lean failed: {m['stderr'][-1500:]}")
            validate_audit(ev["case_checks_file"]["axiom_audit"])
            ev["ok"] = True
    except (a3.PipelineError, OSError, ValueError, KeyError, TypeError,
            sqlite3.Error) as exc:
        ev["ok"] = False
        ev["error"] = str(exc)
    args.evidence.write_text(json.dumps(ev, indent=2, sort_keys=True) + "\n")
    print(json.dumps(ev, indent=2, sort_keys=True))
    return 0 if ev.get("ok") else 1


if __name__ == "__main__":
    sys.exit(main())
