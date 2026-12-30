"""Ball: one bounded reconstruction over the existing Aleph IR pipeline.

``AlephIR.BallNormalForm`` is the scoped representation written by a run.
``Ball`` is the runner. AuthorityEffect: None. A passing reconstruction
is not a Lean replay and is not proof compression.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import time
import tracemalloc
from pathlib import Path

from ..domain.compression import compression_account, node_count
from ..domain.detect_pairs import bucket_pairs
from ..domain.detect_records import record
from ..infrastructure.repo_files import RepoFiles
from ..use_cases.experiments import experiment_reports
from ..domain.generalize import anti_unify, substitute

SCHEMA = "aleph_ir.entrypoints.ball/v1"
NORMAL_FORM = "AlephIR.BallNormalForm"
STAGE_FILES = (
    "00-workload.json",
    "01-candidates.json",
    "02-generator.json",
    "03-substitutions.json",
    "04-cost.json",
    "experiments.json",
)


def _const(name):
    return ["c", [None, name], []]


def _app(head, arg):
    return ["@", head, arg]


def demo_workload():
    """Two definitions whose bodies are ``f a a`` and ``f b b``."""
    shared_type = ["pi", 0, _const("X"), _const("X")]
    left = _app(_app(_const("f"), _const("a")), _const("a"))
    right = _app(_app(_const("f"), _const("b")), _const("b"))
    rows = [
        record("demo/Aleph/F.lean", "Aleph.left", "def", 0, shared_type,
               left, group="Aleph", module="Aleph.F"),
        record("demo/Math/G.lean", "Math.right", "def", 0, shared_type,
               right, group="Math", module="Math.G"),
    ]
    return {
        "schema": SCHEMA,
        "normal_form": NORMAL_FORM,
        "extraction": "supplied-demo",
        "lean_extraction": "not-run",
        "records": [
            {
                "file": row.file,
                "name": row.name,
                "kind": row.kind,
                "universe_count": row.universe_count,
                "type_tree": row.type_tree,
                "body": row.body,
                "group": row.group,
                "module": row.module,
            }
            for row in rows
        ],
    }


def _write(path, payload):
    path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n",
                    encoding="utf-8", newline="\n")


def _read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def digest_of(directory):
    digest = hashlib.sha256()
    root = Path(directory)
    for name in STAGE_FILES:
        data = (root / name).read_bytes()
        digest.update(name.encode("utf-8"))
        digest.update(b"\0")
        digest.update(data)
    return digest.hexdigest()


def _checkpoint(directory, completed):
    _write(Path(directory) / "checkpoint.json", {
        "schema": SCHEMA,
        "completed": completed,
    })


def _completed(directory, resume):
    path = Path(directory) / "checkpoint.json"
    if not resume or not path.is_file():
        return []
    payload = _read(path)
    return list(payload.get("completed") or [])


def _candidates(workload):
    found = bucket_pairs(workload["records"], mode="cross")
    return {
        "retrieval": found["retrieval"],
        "eligible_pairs": found["eligible_pairs"],
        "emitted_pairs": found["emitted_pairs"],
        "scores_evaluated": found["scores_evaluated"],
        "verified_pairs": found["verified_pairs"],
        "incomplete_recall": found["incomplete_recall"],
        "continuation": found["continuation"],
        "pairs": [
            {"left": pair.left.name, "right": pair.right.name,
             "same_body": pair.same_body}
            for pair in found["pairs"]
        ],
    }


def _generator(workload):
    bodies = [row["body"] for row in workload["records"]]
    proposed = anti_unify(bodies[0], bodies[1])
    proposed["originals"] = bodies
    return proposed


def _substitutions(generator):
    return {
        "template": generator.get("template"),
        "substitutions": generator.get("substitutions"),
        "originals": generator.get("originals"),
        "holes": generator.get("holes"),
        "reconstructs": generator.get("reconstructs"),
        "certified": False,
    }


def _cost(workload, generator):
    bodies = [row["body"] for row in workload["records"]]
    template = generator.get("template")
    substitutions = generator.get("substitutions") or []
    images = []
    for theta in substitutions:
        images.extend(theta.values())
    before = sum(node_count(body) for body in bodies)
    generator_nodes = node_count(template) if template is not None else None
    substitution_nodes = sum(node_count(image) for image in images)
    account = compression_account(
        source_bytes=None,
        expressions=bodies,
        statements=[template] if template is not None else None,
        statements_before=bodies,
        proofs=None,
        certificates=None,
        relation="shared statement schema",
        collection_cost=before,
        generator_cost=generator_nodes,
        substitution_cost=substitution_nodes,
        adapter_cost=None,
        residual_cost=None,
        replay_cost=None,
    )
    account["statement_nodes_before"] = before
    account["reconstruction_nodes"] = (
        None if generator_nodes is None else generator_nodes + substitution_nodes)
    account["dictionary_included_in_generator"] = True
    account["replay"] = {
        "status": "not-run",
        "reason": "reconstruction was checked in Python; Lean rfl was not run",
    }
    account["proof_savings"] = "unmeasured"
    account["negative_savings_if_originals_retained"] = (
        None if account["reconstruction_nodes"] is None
        else before + account["reconstruction_nodes"] > before)
    return account


class ProductionInputError(Exception):
    """A production run refused its input before any archive was written."""

    def __init__(self, code):
        super().__init__(code)
        self.code = code


def run_ball(out_dir, *, resume=False, repo_root=None, workload=None):
    """Write the stage files. A resumed run keeps completed stage files.

    The fixture workload is passed by the unit test. A call with no
    resumed workload and no supplied records refuses. It does not
    invent a demo corpus.
    """
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    done = _completed(out, resume)
    rebuild = False
    completed = []

    def keep(name):
        return not rebuild and name in done and (out / name).is_file()

    if keep("00-workload.json"):
        workload = _read(out / "00-workload.json")
    else:
        if workload is None:
            raise ProductionInputError("missing-real-input")
        rebuild = True
        _write(out / "00-workload.json", workload)
    completed.append("00-workload.json")

    if keep("01-candidates.json"):
        candidates = _read(out / "01-candidates.json")
    else:
        rebuild = True
        candidates = _candidates(workload)
        _write(out / "01-candidates.json", candidates)
    completed.append("01-candidates.json")

    if keep("02-generator.json"):
        generator = _read(out / "02-generator.json")
    else:
        rebuild = True
        generator = _generator(workload)
        _write(out / "02-generator.json", generator)
    completed.append("02-generator.json")

    if keep("03-substitutions.json"):
        substitutions = _read(out / "03-substitutions.json")
    else:
        rebuild = True
        substitutions = _substitutions(generator)
        _write(out / "03-substitutions.json", substitutions)
    completed.append("03-substitutions.json")

    if keep("experiments.json"):
        experiments = _read(out / "experiments.json")
    else:
        rebuild = True
        experiments = experiment_reports(RepoFiles(repo_root or Path(".")))
        _write(out / "experiments.json", experiments)
    completed.append("experiments.json")

    if keep("04-cost.json"):
        cost = _read(out / "04-cost.json")
    else:
        rebuild = True
        cost = _cost(workload, generator)
        _write(out / "04-cost.json", cost)
    completed.append("04-cost.json")

    _checkpoint(out, completed)
    result = {
        "schema": SCHEMA,
        "normal_form": NORMAL_FORM,
        "digest": digest_of(out),
        "reconstructs": bool(substitutions.get("reconstructs")),
        "certified": False,
        "lean_replay": "not-run",
        "proof_compression": "unmeasured",
        "authority_effect": "None",
    }
    _write(out / "result.json", result)
    return result


def verify_ball(out_dir):
    """Check fixed demo and derived stages; experiment metadata is digest-only."""
    out = Path(out_dir)
    started = time.perf_counter()
    tracemalloc.start()
    reasons = []
    peak = 0
    try:
        result = _read(out / "result.json")
        actual = digest_of(out)
        if result.get("digest") != actual:
            reasons.append("digest-mismatch")
        workload = _read(out / "00-workload.json")
        if workload != demo_workload():
            reasons.append("workload-mismatch")
        generator = _read(out / "02-generator.json")
        expected = _generator(workload)
        if any(generator.get(k) != v for k, v in expected.items()):
            reasons.append("generator-mismatch")
        if _read(out / "01-candidates.json") != _candidates(workload):
            reasons.append("candidate-mismatch")
        if _read(out / "04-cost.json") != _cost(workload, expected):
            reasons.append("cost-mismatch")
        stored = _read(out / "03-substitutions.json")
        if stored != _substitutions(expected):
            reasons.append("tampered-substitution")
        if any(result.get(k) != v for k, v in {
            "schema": SCHEMA, "normal_form": NORMAL_FORM,
            "reconstructs": True, "certified": False,
            "lean_replay": "not-run", "proof_compression": "unmeasured",
            "authority_effect": "None",
        }.items()):
            reasons.append("result-claim-mismatch")
        template = stored.get("template")
        substitutions = stored.get("substitutions") or []
        originals = stored.get("originals") or []
        if template is None or len(substitutions) != len(originals) or not originals:
            reasons.append("tampered-substitution")
        else:
            for theta, original in zip(substitutions, originals):
                try:
                    rebuilt = substitute(template, theta)
                except Exception:
                    rebuilt = None
                if rebuilt != original:
                    reasons.append("tampered-substitution")
                    break
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError):
        reasons.append("invalid-receipt")
    finally:
        peak = tracemalloc.get_traced_memory()[1]
        tracemalloc.stop()
    elapsed = time.perf_counter() - started
    return {
        "ok": not reasons,
        "reasons": reasons,
        "verification_seconds": elapsed,
        "verification_peak_bytes": peak,
        "lean_replay": "not-run",
    }


def inventory_denominators(repo_root):
    """Count Lean files. A file count is not an extraction."""
    root = Path(repo_root)
    targets = {
        "aleph": root / "fm" / "lean" / "Aleph",
        "math": root / "fm" / "lean" / "Math",
    }
    counts = {}
    for name, path in targets.items():
        if not path.is_dir():
            counts[name] = {"files": None, "present": False}
            continue
        files = 0
        for item in path.rglob("*.lean"):
            if item.is_file():
                files += 1
        counts[name] = {"files": files, "present": True}
    return {
        "files_inventoried": counts,
        "declarations_extracted": 0,
        "cases_investigated": 1,
        "reconstructions_checked": 0,
        "positive_net_savings": 0,
        "note": "file counts are denominators; declarations were not extracted",
    }


def manuscript_inventory(repo_root):
    """Presence of the seven manuscript inputs. Presence is not absorption."""
    root = Path(repo_root)
    inputs = [
        "atlas/papers/002_finite_obstruction_calculus",
        "atlas/papers/003_projection_obstruction",
        "atlas/papers/008_proposal_fidelity_protocol",
        "atlas/papers/007_computation_and_information",
        "atlas/papers/006_quantum_mechanics_and_gravity/001_quantum_waves_exactly_from_classical_action",
        "atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/dynamics",
        "experiments/ana_000_to_chalmers",
        "atlas/papers/000_anomalon_cosmos/ANA-666-ONE/paper.md",
        "atlas/papers/000_anomalon_cosmos/ANA-667-ALEPH-IR/paper.md",
        "atlas/papers/000_anomalon_cosmos/ANA-668-ALEPH/paper.md",
    ]
    rows = []
    for rel in inputs:
        path = root / rel
        rows.append({
            "path": rel,
            "exists": path.exists(),
            "is_file": path.is_file(),
            "absorption": "not-performed",
        })
    return {
        "inputs": rows,
        "absorption": "not-performed",
        "reason": "a pointer is not absorption; no owner paper was rewritten",
    }


def _print(payload):
    print(json.dumps(payload, indent=2, sort_keys=True))


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Ball normal form. AuthorityEffect: None.")
    sub = parser.add_subparsers(dest="command", required=True)
    run_parser = sub.add_parser("run")
    run_parser.add_argument("--out", required=True)
    run_parser.add_argument("--resume", action="store_true")
    run_parser.add_argument("--repo", default=None)
    run_parser.add_argument("--jsonl", action="append", default=None)
    run_parser.add_argument("--root", action="append", default=None)
    run_parser.add_argument("--module-root", default=None)
    run_parser.add_argument("--module", action="append", default=None,
                            help="limit the build to these modules and their corpus imports")
    run_parser.add_argument("--limit", type=int, default=None)
    run_parser.add_argument("--budget-seconds", type=float, default=None)
    run_parser.add_argument("--pack-byte-cap", type=int, default=None)
    verify_parser = sub.add_parser("verify")
    verify_parser.add_argument("--out", default=None)
    verify_parser.add_argument("--archive", default=None)
    verify_parser.add_argument("--reference", default=None)
    verify_parser.add_argument("--digest-only", action="store_true")
    unpack_parser = sub.add_parser("unpack")
    unpack_parser.add_argument("--archive", required=True)
    unpack_parser.add_argument("--out", required=True)
    resume_parser = sub.add_parser("resume")
    resume_parser.add_argument("--out", required=True)
    resume_parser.add_argument("--repo", default=None)
    resume_parser.add_argument("--root", action="append", default=None)
    resume_parser.add_argument("--module-root", default=None)
    resume_parser.add_argument("--module", action="append", default=None)
    resume_parser.add_argument("--limit", type=int, default=None)
    resume_parser.add_argument("--budget-seconds", type=float, default=None)
    resume_parser.add_argument("--pack-byte-cap", type=int, default=None)
    inventory_parser = sub.add_parser("inventory")
    inventory_parser.add_argument("--repo", required=True)
    inventory_parser.add_argument("--out", required=True)
    args = parser.parse_args(argv)
    if args.command in ("run", "resume"):
        from ..infrastructure.production_run import run_command
        code, payload = run_command(args)
        _print(payload)
        return code
    if args.command == "verify":
        from ..infrastructure.production_run import verify_command
        code, payload = verify_command(args)
        _print(payload)
        return code
    if args.command == "unpack":
        from ..infrastructure.production_run import unpack_command
        code, payload = unpack_command(args)
        _print(payload)
        return code
    payload = {
        "denominators": inventory_denominators(args.repo),
        "manuscripts": manuscript_inventory(args.repo),
    }
    _write(Path(args.out), payload)
    _print(payload)
    return 0


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    raise SystemExit(run_capped(main))
