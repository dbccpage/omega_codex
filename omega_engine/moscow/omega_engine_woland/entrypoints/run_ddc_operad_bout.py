"""End-to-End Runner: Woland Swarm Bout -> DDC Tape -> Operad Composition.

Demonstrates:
1. Executing a dialectic bout using OmegaEngineWolandSwarm as the base swarm gateway.
2. Emitting the UNS/UTS bundle (uns.md, ddc.jsonl, uts.jsonl, summary.json, receipt.json).
3. Appending intelligence events to unified_oe_trace.jsonl.
4. Parsing ddc.jsonl through DdcOperadParser to extract planar colored operad morphisms.
5. Registering verified transitions into ColouredOperad multicategory.

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import intelligence_path
from omega_engine_woland.domain.models import WolandBoutRequestV1
from omega_engine_woland.runtime import build_woland_service
from omega_engine.moscow.operads.skill_operad.coloured_operad import ColouredOperad
from omega_engine.moscow.operads.skill_operad.ddc_operad_parser import DdcOperadParser
from omega_engine.moscow.operads.structurebench.evaluator import (
    ConstraintOutcome,
    StructureBenchEvaluator,
)


def run_bout_and_parse_operad(
    objective: str,
    task_key: str = "ddc_operad_bout_demo",
    repo_root: Path | str | None = None,
    output_dir: Path | str | None = None,
    fixture_mode: bool = True,
) -> int:
    root = Path(repo_root) if repo_root else Path.cwd()
    out = Path(output_dir) if output_dir else intelligence_path(root, "_intelligence/_woland")

    print("================================================================================")
    print("  WOLAND BASE SWARM -> DDC TAPE -> OEWAS OPERAD ENGINE")
    print("================================================================================")
    print(f"Objective : {objective}")
    print(f"Task Key  : {task_key}")
    print(f"Repo Root : {root}")
    print(f"Output Dir: {out}")
    print("--------------------------------------------------------------------------------")

    # 1. Initialize Woland service
    service = build_woland_service(root)

    req = WolandBoutRequestV1(
        objective=objective,
        task_key=task_key,
        fixture_mode=fixture_mode,
        max_rounds=4,
    )

    print("[1/4] Executing Woland Dialectic Bout...")
    bout_res = service.execute_bout(req)
    if bout_res.is_err:
        refusal = bout_res.unwrap_err()
        print(f"[-] Bout execution REFUSED: {refusal.code} - {refusal.message}", file=sys.stderr)
        return 2

    outcome = bout_res.unwrap()
    print(f"[+] Bout finished with status: {outcome.status}")
    print(f"    Receipt ID : {outcome.receipt_id}")
    print(f"    Receipt Path: {outcome.receipt_path}")
    print(f"    Novella Path: {outcome.novella_path}")
    print(f"    DDC Path: {outcome.ddc_path}")

    if outcome.receipt_path is None:
        print(f"[-] Reporting {outcome.reporting_status}: {outcome.reporting_failure_code}; "
              f"task outcome retained in {outcome.working_state_path}", file=sys.stderr)
        return 2
    run_dir = Path(outcome.receipt_path).parent
    if not run_dir.is_dir():
        print(f"[-] Run directory missing: {run_dir}", file=sys.stderr)
        return 1

    # 2. Verify the single merged execution tape and requested report names.
    ddc_file = run_dir / "ddc.jsonl"
    if not ddc_file.is_file():
        print(f"[-] Error: ddc.jsonl was not materialized in {run_dir}", file=sys.stderr)
        return 1

    if not (run_dir / "uns.md").is_file() or not (run_dir / "uts.jsonl").is_file():
        print(f"[-] Error: uns.md or uts.jsonl was not materialized in {run_dir}", file=sys.stderr)
        return 1
    if list(run_dir.glob("dda*")):
        print("[-] Error: duplicate DDA tape materialized", file=sys.stderr)
        return 1
    print(f"[+] Verified single ddc.jsonl ({ddc_file.stat().st_size} bytes)")

    # 3. StructureBench Relational Contract Evaluation
    print("[2/4] Running StructureBench Evaluation over Run Folder...")
    sb_evaluator = StructureBenchEvaluator(run_dir)
    sb_report = sb_evaluator.evaluate()
    decided, declared = sb_report.coverage()
    print(f"[+] StructureBench Coverage: {decided}/{declared} constraints decided")
    if sb_report.by_outcome(ConstraintOutcome.VIOLATED):
        print("STRUCTURE_VIOLATED: registration refused.")
        print(sb_report.render())
        return 2
    if not sb_report.is_clean():
        print("STRUCTURE_UNVERIFIED: incomplete structural evidence; registration held.")
        print(sb_report.render())
        return 1
    print("STRUCTURE_CLEAN: declared structural constraints passed; no semantic admission.")

    # 4. Parse DDC Tape into Colored Operad Morphisms
    print("[3/4] Parsing DDC Tape into Colored Operad Morphisms via DdcOperadParser...")
    parser = DdcOperadParser(run_dir)
    parser_res = parser.parse()
    if parser_res.is_err:
        ref = parser_res.unwrap_err()
        print(f"[-] DDC Parser REFUSED: {ref.code} - {ref.message}", file=sys.stderr)
        return 2

    receipt = parser_res.unwrap()
    print("[+] DDC Tape Parsed Successfully:")
    print(f"    Tape Sequence   : {receipt.tape_str}")
    print(f"    Step Count      : {receipt.step_count}")
    print(f"    Hash Chain Valid: {receipt.hash_chain_valid}")
    print(f"    DDC Laws Valid  : {receipt.ddc_laws_valid}")
    print(f"    Initial Residual: {receipt.initial_residual}")
    print(f"    Terminal Residual: {receipt.terminal_residual}")
    print(f"    Residual Delta  : {receipt.residual_delta}")
    print(f"    Residual Effect : {receipt.residual_effect}")

    # 5. Register in ColouredOperad multicategory
    print("[4/4] Registering in ColouredOperad Registry...")
    operad = ColouredOperad(f"Operad_{task_key}")
    reg_stats = parser.register_in_operad(operad)
    print(f"[+] Operations Registered: {reg_stats['operations_registered']}")
    print(f"[+] Sequential Compositions Registered: {reg_stats['compositions_registered']}")
    print(f"[+] Operad Colours: {list(operad.colours.keys())}")

    print("--------------------------------------------------------------------------------")
    print("COMPLETED: Woland -> DDC -> Operad structural checks passed; AuthorityEffect: None.")
    print("================================================================================")
    return 0


def main(args: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Execute a Woland Bout, emit a five-file bundle, and parse into Colored Operads"
    )
    parser.add_argument(
        "--objective",
        type=str,
        default="Demonstrate domain-agnostic DDC tape emission and operad parsing",
        help="Dialectic bout objective",
    )
    parser.add_argument(
        "--task-key",
        type=str,
        default="ddc_operad_bout_demo",
        help="Explicit task key for run folder",
    )
    parser.add_argument(
        "--output-dir",
        type=str,
        default=None,
        help="Custom intelligence root directory",
    )
    parser.add_argument(
        "--repo-root",
        type=str,
        default=None,
        help="Repository root directory",
    )
    parser.add_argument(
        "--no-fixture",
        action="store_true",
        help="Disable fixture mode",
    )

    parsed = parser.parse_args(args)
    return run_bout_and_parse_operad(
        objective=parsed.objective,
        task_key=parsed.task_key,
        repo_root=parsed.repo_root,
        output_dir=parsed.output_dir,
        fixture_mode=not parsed.no_fixture,
    )


if __name__ == "__main__":
    sys.exit(main())
