"""Edition lifecycle using the imported Anomalon rebuild and review stages."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from dataclasses import asdict
from pathlib import Path
from typing import Any

from ...domain.rules.ports import PaperRulesUnavailableError
from ...domain.swarms.deliberation import ConsensusStatus
from .rebuild import rebuild_package


def _write_receipt(receipt: dict[str, Any], output: Path | None) -> None:
    rendered = json.dumps(receipt, indent=2)
    if output is not None:
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open("x", encoding="utf-8", newline="\n") as stream:
            stream.write(rendered + "\n")
    print(rendered)


def _run_woland(args: argparse.Namespace, monograph: Path, output: Path | None) -> int:
    root = args.runtime_root.resolve(strict=True)
    python = args.runtime_python.absolute()
    if not python.is_file():
        raise FileNotFoundError(f"Woland Python interpreter not found: {python}")
    if not (root / "omega_engine_research_papers/__main__.py").is_file():
        raise ValueError("The Woland runtime root must contain the Anomalon paper package.")
    if output is not None and output.is_relative_to(root):
        raise ValueError("Write the swarm review receipt outside the runtime checkout.")
    command = [
        str(python), "-E", "-B", "-m", "omega_engine_research_papers", "run-swarm",
        "--paper-path", str(monograph), "--id", args.id, "--json",
    ]
    if args.ledger is not None:
        command.extend(["--ledger", str(args.ledger.resolve(strict=True))])
    try:
        process = subprocess.run(command, cwd=root, stdout=subprocess.PIPE, timeout=900)
    except subprocess.TimeoutExpired as error:
        raise ValueError("Woland review timed out.") from error
    if process.returncode != 0:
        raise ValueError(f"Woland review exited with status {process.returncode}.")
    receipt = json.loads(process.stdout.decode("utf-8"))
    if not isinstance(receipt, dict) or receipt.get("status") not in tuple(ConsensusStatus):
        raise ValueError("Woland returned an invalid review receipt.")
    if receipt["status"] == ConsensusStatus.CONSENSUS_REACHED and (
        not receipt.get("woland_receipt_id") or receipt.get("routing_terminal") != "CheckPassed"
    ):
        raise ValueError("The Woland consensus receipt lacks an accepted terminal result.")
    _write_receipt(receipt, output)
    return 0 if receipt["status"] == ConsensusStatus.CONSENSUS_REACHED else 1


def run_lifecycle(args: argparse.Namespace) -> int:
    if args.edition == "rebuild":
        result = rebuild_package(args.paper_path, verbose=args.verbose)
        if not args.verbose:
            _write_receipt(result, None)
        return 0 if result["success"] else 1

    from ..paper_review.stages.common import resolve_paper_paths

    paper_dir, monograph = resolve_paper_paths(str(args.paper_path.resolve()))
    output = args.output.resolve() if args.output is not None else None
    if output is not None:
        if output.is_relative_to(paper_dir):
            raise ValueError("Write the receipt outside the paper package.")
        if output.exists():
            raise FileExistsError(f"Choose a new receipt path: {output}")

    if args.edition == "swarm-review":
        return _run_woland(args, monograph, output)

    try:
        if args.edition == "verify":
            from ..paper_review.stages.orchestrator import run_all

            review = run_all(str(monograph), auto_rebuild=False, digest=False)
            _write_receipt(asdict(review), output)
            return 0 if review.overall_status == "PASS" else 1

        from ..paper_review.stages.stages_4_to_gate import run_republication_gate

    except ModuleNotFoundError as error:
        if error.name != "yaml":
            raise
        raise ValueError("Paper review requires PyYAML. Install omega_engine_applications/omega_codex_apps/codex_papers/requirements.txt.") from error
    except PaperRulesUnavailableError as error:
        _write_receipt({"status": "BLOCKED", "errors": [str(error)], "authority_effect": "None"}, output)
        return 1

    if args.edition == "publish":
        rebuilt = rebuild_package(paper_dir)
        if not rebuilt["success"]:
            _write_receipt({"status": "BLOCKED", "authority_effect": "None", "rebuild": rebuilt}, output)
            return 1

    try:
        gate = run_republication_gate(paper_dir, monograph, args.evidence)
    except PaperRulesUnavailableError as error:
        _write_receipt({"status": "BLOCKED", "errors": [str(error)], "authority_effect": "None"}, output)
        return 1
    if args.edition == "publish" and gate.status == "PASS":
        _write_receipt({
            "receipt_schema": "omega.paper_publication_envelope.v1",
            "paper_dir": str(paper_dir),
            "monograph": str(monograph),
            "gate_status": gate.status,
            "promotion_firewall": "READY_FOR_AUTHOR_SIGN_OFF",
            "authority_effect": "None",
        }, output)
    else:
        _write_receipt(asdict(gate), output)
    return 0 if gate.status == "PASS" else 1


def main() -> int:
    from ...controllers.codex_cli import main as codex_main

    return codex_main(["edition", *sys.argv[1:]])


if __name__ == "__main__":
    raise SystemExit(main())
