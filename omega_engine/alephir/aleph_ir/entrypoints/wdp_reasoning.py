"""EPIC000 A3 — WDP reasoning end-to-end replay, without a swarm.

One local command from Lean through Rust and back to the caller:

    (cd omega_engine/alephir && python -m aleph_ir.entrypoints.wdp_reasoning)

Pipeline, all under one pin (the checkout this file lives in):

1. Build the two source modules on each side plus the A1 bridge with
   Lake (``AlephIR.WdpReasoning`` and its four dependencies).  Note: at
   this pin ``lake build AlephIR.WdpReasoning`` is shadowed by the
   ``NormalForms`` library's ``AlephIR`` module (ANA-057, #1722), so the
   library-qualified target ``lake build @Eschaton/AlephIR`` is used.
2. Run the A1 controls (``tests/WdpReasoningChecks.lean``: two positive
   and six negative controls, both checkers, kernel-checked by
   ``decide``).  Both verdicts — the proof of goal 2 accepted and the
   countermodel for goal 3 accepted, on both checkers — are exactly
   what this step checks; a wrong verdict fails the file and the run.
3. Export the five modules WITH proof bodies via
   the native ``aleph-export-ir --pairs --include-proofs`` and reconcile the receipts
   (exactly one per module, canonical schema, counts per module).
4. Ingest the records into a FRESH SQLite database through the Rust
   ``aleph-ir`` binary and reconcile exported vs inserted per module.
5. Query the fresh index for the bridge theorems and their dependency
   edges (see ``REQUIRED_EDGES``).  A required declaration or edge that
   is absent, ambiguous, or bound to a different compiler than the
   receipts fails the run.  Name matches are RETRIEVAL evidence only:
   Lean remains responsible for theorem checking; the Rust index
   proves nothing about the theorems.

Exit code is nonzero on any failure; a JSON summary is printed either
way.  ``--negative-control`` additionally copies the fresh database,
deletes one required dependency edge from the copy, and requires the
verification to fail on the copy (the run succeeds only if the control detects the deletion,
reporting the control's outcome in the summary).

AuthorityEffect: None.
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
from pathlib import Path

from ..domain.export_receipt import SCHEMA as EXPORT_RECEIPT_SCHEMA
from ..domain.export_receipt import parse_export_receipts
from ..infrastructure.export_ir_exe import default_exe_path, provenance_problems, sha256_file
from ..infrastructure import executables

# (module identity, olean path relative to fm/lean/.lake/build/lib/lean)
MODULES = [
    ("WitnessedDifference.WitnessedReasoning",
     "WitnessedDifference/WitnessedReasoning.olean"),
    ("WitnessedDifference.ExecutableReasoning",
     "WitnessedDifference/ExecutableReasoning.olean"),
    ("Aleph.«1.1.3.0.0.WitnessedReasoning»",
     "Aleph/1.1.3.0.0.WitnessedReasoning.olean"),
    ("Aleph.«1.1.3.0.1.ExecutableReasoning»",
     "Aleph/1.1.3.0.1.ExecutableReasoning.olean"),
    ("AlephIR.WdpReasoning", "AlephIR/WdpReasoning.olean"),
]

WDP_DERIVABLE = "WitnessedDifference.WitnessedReasoning.Derivable"
WDP_CHECK_PROOF = "WitnessedDifference.ExecutableReasoning.checkProof"
WDP_CHECK_MODEL = "WitnessedDifference.ExecutableReasoning.checkCountermodel"
ALEPH_CHECK_PROOF = "WitnessedReasoning.Executable.checkProof"
ALEPH_CHECK_MODEL = "WitnessedReasoning.Executable.checkCountermodel"

# Required dependency edges of the A1 bridge theorems, as recorded by
# the exporter (direct constant dependencies, type or body slot).
# Soundness: the WDP derivability type, the Aleph checker it speaks
# about, and the WDP checker-soundness theorem the proof routes through.
# Agreement: BOTH checkers, on both sides — that is the claim.
REQUIRED_EDGES = {
    "AlephIR.WdpReasoning.derivable_iff": {
        WDP_DERIVABLE, "WitnessedReasoning.Derivable"},
    "AlephIR.WdpReasoning.proof_sound": {
        WDP_DERIVABLE, ALEPH_CHECK_PROOF,
        "WitnessedDifference.ExecutableReasoning.checkProof_sound"},
    "AlephIR.WdpReasoning.countermodel_sound": {
        WDP_DERIVABLE, ALEPH_CHECK_MODEL,
        "WitnessedDifference.ExecutableReasoning.checkCountermodel_sound"},
    "AlephIR.WdpReasoning.proof_agrees": {WDP_CHECK_PROOF, ALEPH_CHECK_PROOF},
    "AlephIR.WdpReasoning.countermodel_agrees": {WDP_CHECK_MODEL, ALEPH_CHECK_MODEL},
}

PACKAGE = "fm-lean"
PROOF_BODY_POLICY = "included"


class PipelineError(Exception):
    """A pipeline step failed; the run must exit nonzero."""


class DependencyError(PipelineError):
    """A missing or misbound dependency, including an incomplete index."""


def repo_root() -> Path:
    # .../omega_engine/alephir/aleph_ir/entrypoints/wdp_reasoning.py
    return Path(__file__).resolve().parents[4]


def lean_bindir() -> Path:
    env = os.environ.get("LEAN_BIN_DIR")
    if env:
        return Path(env)
    default = executables.default_elan_bindir()
    if executables.tool_path(default, "lean").exists():
        return default
    lean = shutil.which(executables.exe_filename("lean"))
    if lean:
        return Path(lean).parent
    raise PipelineError("no Lean toolchain found (set LEAN_BIN_DIR)")


def aleph_ir_binary(root: Path) -> Path:
    candidate = executables.cargo_binary(
        root / "src" / "alephir", "aleph-ir", profiles=("debug", "release"))
    if candidate is not None:
        return candidate
    raise PipelineError(
        "aleph-ir binary not built; run: cargo build --locked "
        "--manifest-path src/alephir/Cargo.toml --bin aleph-ir")


def run_step(name: str, cmd: list[str], cwd: Path, summary: dict,
             env_extra: dict | None = None) -> subprocess.CompletedProcess:
    env = dict(os.environ)
    if env_extra:
        env.update(env_extra)
    try:
        proc = subprocess.run(cmd, cwd=cwd, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True)
    except OSError as exc:
        raise PipelineError(f"step {name}: cannot run {cmd[0]}: {exc}") from exc
    summary.setdefault("steps", []).append(
        {"step": name, "exit_code": proc.returncode,
         "command": " ".join(cmd)})
    if proc.returncode != 0:
        tail = (proc.stderr or proc.stdout)[-2000:]
        raise PipelineError(f"step {name} failed (exit {proc.returncode}): {tail}")
    return proc


def engine(bin_path: Path, args: list[str]) -> dict:
    try:
        proc = subprocess.run([str(bin_path), *args],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True)
    except OSError as exc:
        raise PipelineError(f"cannot run aleph-ir: {exc}") from exc
    if proc.returncode != 0:
        if args[0] == "deps" and proc.returncode == 11 and proc.stdout:
            payload = json.loads(proc.stdout).get("payload", {})
            if payload.get("code") == "incomplete-index-coverage":
                raise DependencyError(payload["detail"])
        raise PipelineError(
            f"aleph-ir {' '.join(args[:1])} refused (exit {proc.returncode}): "
            f"{proc.stdout.strip()[-500:]}")
    envelope = json.loads(proc.stdout)
    if envelope.get("outcome") != "accepted":
        raise PipelineError(f"aleph-ir {' '.join(args[:1])} not accepted: "
                            f"{proc.stdout.strip()[-500:]}")
    return envelope["payload"]


def _check_artifact(receipt: dict, path: Path, version: str, module=None) -> None:
    """The receipt must name `path`, carry its SHA-256 (recomputed here, not
    trusted), and its provenance must agree with the files on disk."""
    if (receipt.get("requested_artifact") != str(path)
            or receipt.get("artifact_digest_alg") != "sha256"
            or receipt.get("artifact_digest") != sha256_file(path)
            or receipt.get("compiler_identity") != version
            or receipt.get("filtering_policy") != "skip-internal-and-private"
            or receipt.get("omitted_theorem_body_is_extracted_proof") is not False
            or type(receipt.get("records_emitted")) is not int):
        raise PipelineError(f"receipt does not match pinned artifact {path}")
    problems = provenance_problems(
        receipt, module if module is not None else receipt.get("module_identity"), path)
    if problems:
        raise PipelineError(f"provenance of {path} disagrees: {problems}")


# Expected owners of the direct dependencies, independent of the index.
OWNERS = {
    WDP_DERIVABLE: MODULES[0][0],
    "WitnessedReasoning.Derivable": MODULES[2][0],
    WDP_CHECK_PROOF: MODULES[1][0],
    WDP_CHECK_MODEL: MODULES[1][0],
    WDP_CHECK_PROOF + "_sound": MODULES[1][0],
    WDP_CHECK_MODEL + "_sound": MODULES[1][0],
    ALEPH_CHECK_PROOF: MODULES[3][0],
    ALEPH_CHECK_MODEL: MODULES[3][0],
}


def _check_edges(nodes: list[str], required: set[str], compiler: str,
                 owners: dict[str, str] = OWNERS) -> None:
    for name in sorted(required):
        matches = [n for n in nodes
                   if n.rsplit("::", 1)[-1].rsplit("#", 1)[0] == name]
        expected = f"decl:{PACKAGE}@{compiler}::{owners[name]}::{name}#"
        if (len(matches) != 1 or not matches[0].startswith(expected)
                or not matches[0][len(expected):].isdigit()):
            raise DependencyError(f"missing, ambiguous or misbound dependency: {name}")


def verify_index(bin_path: Path, db_path: Path, compiler: str) -> dict:
    """Query the fresh index; raise PipelineError on any missing,
    ambiguous, stale or cross-build requirement.  Returns the retrieved
    dependency sets (retrieval evidence only)."""
    retrieved = {}
    for theorem, required in REQUIRED_EDGES.items():
        rows = engine(bin_path, ["query", "--db", str(db_path),
                                 "--name", theorem])
        exact = [r for r in rows if r.get("name") == theorem]
        if len(exact) != 1:
            raise PipelineError(
                f"query for {theorem}: expected exactly one declaration, "
                f"got {len(exact)}")
        if (exact[0].get("module") != "AlephIR.WdpReasoning"
                or exact[0].get("package") != PACKAGE
                or exact[0].get("kind") != "theorem"):
            raise PipelineError(f"wrong declaration identity for {theorem}")
        if exact[0].get("checked_toolchain") != compiler:
            raise PipelineError(
                f"{theorem}: checked_toolchain "
                f"{exact[0].get('checked_toolchain')!r} != receipt compiler "
                f"{compiler!r} (supplied by a different build)")
        deps = engine(bin_path, ["deps", "--db", str(db_path),
                                 "--name", theorem, "--depth", "1"])
        if not deps.get("index_coverage_complete"):
            raise PipelineError(f"{theorem}: index coverage incomplete")
        _check_edges(deps.get("nodes", []), required, compiler)
        retrieved[theorem] = sorted(required)
    return retrieved


def negative_control(bin_path: Path, db_path: Path, compiler: str,
                     work: Path) -> dict:
    """Copy the fresh DB, delete ONE required dependency edge
    (proof_sound -> Aleph checkProof) from the copy, and require
    verification of the copy to fail."""
    broken = work / "index-broken.sqlite"
    shutil.copyfile(db_path, broken)
    conn = sqlite3.connect(broken)
    try:
        cur = conn.execute(
            "DELETE FROM decl_dep WHERE decl_id = "
            "(SELECT id FROM declaration WHERE name = ?) "
            "AND target_name = ?",
            ("AlephIR.WdpReasoning.proof_sound", ALEPH_CHECK_PROOF))
        deleted = cur.rowcount
        conn.commit()
    finally:
        conn.close()
    if deleted < 1:
        raise PipelineError("negative control: no edge was deleted")
    try:
        verify_index(bin_path, broken, compiler)
    except DependencyError as exc:
        return {"edge_deleted": "AlephIR.WdpReasoning.proof_sound -> "
                + ALEPH_CHECK_PROOF, "rows_deleted": deleted,
                "verification_failed_as_required": True,
                "failure": str(exc)[:300]}
    raise PipelineError(
        "negative control FAILED: verification accepted a database with "
        "a required dependency edge deleted")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="wdp_reasoning")
    parser.add_argument("--negative-control", action="store_true",
                        help="also run the broken-dependency control and "
                             "require it to fail (the run still exits 0 "
                             "when the control behaves as required)")
    parser.add_argument("--work-dir", type=Path, default=None,
                        help="keep intermediate files in this directory")
    args = parser.parse_args(argv)

    root = repo_root()
    fm_lean = root / "fm" / "lean"
    summary: dict = {"schema": "aleph_ir.wdp_reasoning/v1",
                     "authority_effect": "None"}
    try:
        bindir = lean_bindir()
        lake = str(executables.tool_path(bindir, "lake"))
        path_extra = {"PATH": f"{bindir}{os.pathsep}{os.environ.get('PATH', '')}"}
        bin_path = aleph_ir_binary(root)
        if args.work_dir:
            args.work_dir.mkdir(parents=True, exist_ok=True)
            work_ctx = _fixed_dir(args.work_dir)
        else:
            work_ctx = tempfile.TemporaryDirectory(prefix="wdp-reasoning-")
        with work_ctx as work:
            work = Path(work)
            # 1. Build the bridge and its four dependencies, one pin.
            run_step("lake_build", [lake, "build", "@Eschaton/AlephIR", "aleph-export-ir"],
                     fm_lean, summary, path_extra)
            build_lib = fm_lean / ".lake" / "build" / "lib" / "lean"
            pairs: list[tuple[str, Path]] = []
            for module, rel in MODULES:
                olean = build_lib / rel
                if not olean.exists():
                    raise PipelineError(f"missing built olean for {module}")
                pairs.append((module, olean))
            # 2. A1 controls through the path (both verdicts, both checkers).
            checks = root / "omega_engine" / "alephir" / "tests" \
                / "WdpReasoningChecks.lean"
            proc = run_step("a1_controls",
                            [lake, "env", "lean", str(checks)],
                            fm_lean, summary, path_extra)
            summary["a1_controls"] = {
                "file": "omega_engine/alephir/tests/WdpReasoningChecks.lean",
                "positive": ["proof of goal 2 accepted by both checkers",
                             "countermodel [true,true,true,false] for "
                             "goal 3 accepted by both checkers"],
                "negative": 6, "exit_code": proc.returncode}
            # 3. Export with proof bodies; reconcile receipts per module.
            records_path = work / "records.jsonl"
            stderr_path = work / "export.stderr"
            # Native exporter built by the lake step above (ALEPHIR_REFACTOR_002).
            cmd = [str(default_exe_path(fm_lean)), "--pairs", "--include-proofs"]
            for module, olean in pairs:
                cmd += [module, str(olean)]
            with open(records_path, "w") as out, \
                    open(stderr_path, "w") as err:
                try:
                    proc = subprocess.run(cmd, cwd=fm_lean,
                                          env={**os.environ, **path_extra},
                                          stdout=out, stderr=err, text=True)
                except OSError as exc:
                    raise PipelineError(f"export: cannot run exporter: {exc}") from exc
            summary.setdefault("steps", []).append(
                {"step": "export", "exit_code": proc.returncode,
                 "command": " ".join(cmd)})
            if proc.returncode != 0:
                raise PipelineError(f"export failed (exit {proc.returncode})")
            receipts = parse_export_receipts(stderr_path.read_text())
            if len(receipts) != len(pairs):
                raise PipelineError(
                    f"expected {len(pairs)} receipts, got {len(receipts)}")
            per_module: dict[str, dict] = {}
            compiler = (fm_lean / "lean-toolchain").read_text().strip().split(":v")[-1]
            requested = dict(pairs)
            for receipt in receipts:
                module = receipt.get("module_identity")
                if receipt.get("schema") != EXPORT_RECEIPT_SCHEMA:
                    raise PipelineError(f"{module}: wrong receipt schema")
                if receipt.get("module_identity_complete") is not True \
                        or receipt.get("process_outcome") != "emitted" \
                        or receipt.get("truncation") is not False:
                    raise PipelineError(f"{module}: incomplete export")
                if receipt.get("proof_body_policy") != PROOF_BODY_POLICY \
                        or receipt.get("theorem_body_is_extracted_proof") \
                        is not True:
                    raise PipelineError(
                        f"{module}: proof-body policy not honoured")
                if module not in requested or module in per_module:
                    raise PipelineError(f"unexpected or duplicate module: {module}")
                _check_artifact(receipt, requested[module], compiler, module)
                per_module[module] = {
                    "exported": receipt.get("records_emitted"),
                    "inserted": None}
            if set(per_module) != {m for m, _ in pairs}:
                raise PipelineError("receipt modules != requested modules")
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
                            raise PipelineError(f"invalid source or missing proof: {module}")
                        counts[module] = counts.get(module, 0) + 1
            for module, entry in per_module.items():
                if counts.get(module) != entry["exported"]:
                    raise PipelineError(
                        f"{module}: receipt records_emitted "
                        f"{entry['exported']} != record lines "
                        f"{counts.get(module)}")
            # 4. Ingest into a FRESH SQLite DB through the Rust binary.
            db_path = work / "index.sqlite"
            if db_path.exists():
                raise PipelineError("index database is not fresh")
            payload = engine(bin_path, [
                "ingest", "--db", str(db_path), "--input",
                str(records_path), "--compiler", compiler,
                "--proof-body-policy", PROOF_BODY_POLICY,
                "--package", PACKAGE])
            total_exported = sum(e["exported"] for e in per_module.values())
            if payload.get("declarations_inserted") != total_exported:
                raise PipelineError(
                    f"ingest inserted {payload.get('declarations_inserted')} "
                    f"!= exported {total_exported}")
            for module, entry in per_module.items():
                rows = engine(bin_path, ["query", "--db", str(db_path),
                                         "--module", module,
                                         "--limit", "100000"])
                entry["inserted"] = len(rows)
                if entry["inserted"] != entry["exported"]:
                    raise PipelineError(
                        f"{module}: inserted {entry['inserted']} != "
                        f"exported {entry['exported']}")
            summary["compiler_identity"] = compiler
            summary["receipts"] = len(receipts)
            summary["per_module"] = per_module
            summary["declarations_indexed"] = total_exported
            summary["ingest"] = {
                "declarations_inserted": payload.get("declarations_inserted"),
                "deps_inserted": payload.get("deps_inserted"),
                "snapshot_digest": payload.get("snapshot_digest")}
            # 5. Query both soundness and both agreement results.
            summary["queries"] = verify_index(bin_path, db_path, compiler)
            summary["evidence_kind"] = (
                "name matches and dependency edges are retrieval evidence "
                "only; Lean checked the theorems (steps lake_build and "
                "a1_controls)")
            if args.negative_control:
                summary["negative_control"] = negative_control(
                    bin_path, db_path, compiler, work)
            summary["ok"] = True
    except (PipelineError, OSError, ValueError, KeyError, TypeError, sqlite3.Error) as exc:
        summary["ok"] = False
        summary["error"] = str(exc)
        print(json.dumps(summary, indent=2, sort_keys=True))
        return 1
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


class _fixed_dir:
    """Context manager stand-in for a caller-provided work directory."""

    def __init__(self, path: Path):
        self.path = path

    def __enter__(self) -> Path:
        return self.path

    def __exit__(self, *exc) -> bool:
        return False


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    sys.exit(run_capped(main))
