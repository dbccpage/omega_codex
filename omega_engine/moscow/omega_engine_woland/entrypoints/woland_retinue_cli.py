"""
woland_retinue_cli.py
=====================

CLI Entrypoint for Woland's Retinue & Truth Council Scene Execution.

Origin: omega_engine_woland.entrypoints.woland_retinue_cli.
Printed scene receipts are proposals and do not claim gate authority.
AuthorityEffect: None.
Executes 100% locally in Antigravity without external API or network calls.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import List, Optional

from omega_engine_woland.controllers.woland_bout_controller import (
    WolandBoutController,
)
from omega_engine_woland.domain.residual_algebra.scene_models import (
    SceneExecutionReceipt,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort

# ANSI Color Codes for Rich Terminal Output
RESET = "\033[0m"
BOLD = "\033[1m"
RED = "\033[91m"
GREEN = "\033[92m"
YELLOW = "\033[93m"
BLUE = "\033[94m"
MAGENTA = "\033[95m"
CYAN = "\033[96m"
WHITE = "\033[97m"
GRAY = "\033[90m"

_EXACT_SPEAKER_COLORS = {
    "Woland": MAGENTA,
    "Yeshua": GREEN,
    "Yeshua Ha-Nozri": GREEN,
    "Pontius Pilate": YELLOW,
    "Pilate": YELLOW,
}
_LATER_SPEAKER_COLORS = {
    "Begemot": CYAN,
    "Koroviev": BLUE,
    "Jeremy": WHITE,
    "Polina": YELLOW,
    "Liudmila": GREEN,
    "Luda": GREEN,
    "Yaroslava": CYAN,
}
_DEBATE_SPEAKER_COLORS = {
    "Woland": MAGENTA,
    "Yeshua": GREEN,
    "Yeshua Ha-Nozri": GREEN,
    "Koroviev": BLUE,
    "Jeremy": WHITE,
    "Polina": YELLOW,
    "Liudmila": GREEN,
    "Luda": GREEN,
    "Yaroslava": CYAN,
}


def _scene_speaker_color(speaker: str) -> str:
    named = _EXACT_SPEAKER_COLORS.get(speaker)
    if named is not None:
        return named
    if "Ratslayer" in speaker:
        return RED
    return _LATER_SPEAKER_COLORS.get(speaker, CYAN)


def _debate_speaker_color(speaker: str) -> str:
    return _DEBATE_SPEAKER_COLORS.get(speaker, CYAN)


def print_banner():
    print(
        f"\n{MAGENTA}{BOLD}========================================================================{RESET}"
    )
    print(
        f"{CYAN}{BOLD}   WOLAND'S RETINUE & TRUTH COUNCIL — RUNTIME SCENE EXECUTION ENGINE   {RESET}"
    )
    print(f"{GRAY}   Free Multicategory Term Evaluation | Gate-11 Rational Exactness (ℚ) {RESET}")
    print(f"{GRAY}   AuthorityEffect: None | 100% Local In-Memory Antigravity Execution   {RESET}")
    print(
        f"{MAGENTA}{BOLD}========================================================================{RESET}\n"
    )


def print_scene_receipt(receipt: SceneExecutionReceipt, verbose: bool = True):
    print(f"{YELLOW}{BOLD}▶ SCENE [{receipt.scene_id}]: {receipt.title}{RESET}")
    print(f"  {GRAY}Multicategory Term:{RESET} {CYAN}{receipt.multicategory_term}{RESET}")
    print(f"  {GRAY}Evidence SHA-256:{RESET}   {receipt.evidence_sha256}")
    print(
        f"  {GRAY}Residual Norm Φ₁:{RESET}   {GREEN}{receipt.valuation.residual_norm_phi_1}{RESET}"
    )
    print(
        f"  {GRAY}Exact Coboundary:{RESET}   {GREEN}{receipt.valuation.is_exact_coboundary}{RESET}"
    )
    print(f"  {GRAY}Licensing Verdict:{RESET}  {MAGENTA}{BOLD}{receipt.licensing_verdict}{RESET}")
    print(f"  {GRAY}AuthorityEffect:{RESET}    {WHITE}None (Proposal Only){RESET}\n")

    if verbose:
        _print_scene_beats(receipt)


def _print_scene_beats(receipt: SceneExecutionReceipt) -> None:
    print(f"{WHITE}{BOLD}--- DRAMATIC & TECHNICAL DIALOGUE BEATS ---{RESET}")
    for idx, beat in enumerate(receipt.beats_executed, start=1):
        spk_color = _scene_speaker_color(beat.speaker)
        print(
            f"  {GRAY}[Beat {idx}]{RESET} {spk_color}{BOLD}{beat.speaker}{RESET} {GRAY}({beat.operator_tag}){RESET}"
        )
        print(f"    {beat.dialogue}\n")
    print(f"{GRAY}{'-' * 72}{RESET}\n")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="woland-retinue",
        description="Execute Woland Retinue Scenes, Symbol Game Spine, and FreeMulticategory Terms in Antigravity",
    )
    group = parser.add_mutually_exclusive_group(required=False)
    group.add_argument("--list", action="store_true", help="List all registered canonical scenes")
    group.add_argument("--list-roles", action="store_true", help="List selectable scene role IDs")
    group.add_argument("--routes", action="store_true", help="Show the executable scene route inventory")
    parser.add_argument(
        "--roles", help="Comma-separated scene role IDs; hella and woland are required"
    )
    group.add_argument(
        "--scene", type=str, help="Execute a specific scene by id (e.g. yershalaim_balcony_trial)"
    )
    group.add_argument(
        "--all", action="store_true", help="Execute all 10 canonical scenes in sequence"
    )
    group.add_argument(
        "--symbol-game",
        action="store_true",
        help="Run the Symbol Game Control Spine with live character debate",
    )
    group.add_argument(
        "--mt000", action="store_true", help="Run specimen mt_000 reduction under character debate"
    )
    group.add_argument(
        "--refactor",
        action="store_true",
        help="Run multi-step code refactoring packet reduction under continuous debate",
    )
    group.add_argument(
        "--ast-refactor",
        action="store_true",
        help="Run live Python AST refactoring with dynamic (Phi_1, Gamma_2) extraction via functional kernel",
    )
    group.add_argument(
        "--uts-trace",
        action="store_true",
        help="View recent execution records from master UTS stream (_ic/nara/legacy/unified_oe_trace.jsonl)",
    )
    group.add_argument(
        "--farm-antibodies",
        action="store_true",
        help="Farm active defect antibodies and compile pharmacy_catalog.json under omega_engine_epistemic_immune_system/antibodies/",
    )
    group.add_argument(
        "--digest-intelligence",
        action="store_true",
        help="Digest active run queues, extract antibodies, and archive to _ic/nara/_archive/",
    )
    group.add_argument(
        "--audit-diff",
        type=str,
        help="Audit a PR unified diff or code diff through Symbol Game cochain evaluator",
    )

    parser.add_argument(
        "--input", type=str, help="Path to input text or problem description for Symbol Game"
    )
    parser.add_argument("--steps", type=int, default=4, help="Max step budget for Symbol Game")
    parser.add_argument(
        "--save-receipts",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Save scene receipts and traces to _ic/woland/ (default: True)",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit raw JSON receipts to stdout",
    )
    parser.add_argument(
        "--quiet",
        action="store_true",
        help="Suppress dialogue beat output and show summary table only",
    )

    return parser


def _reconfigure_stdout() -> None:
    if hasattr(sys.stdout, "reconfigure"):
        try:
            sys.stdout.reconfigure(encoding="utf-8", errors="replace")
        except Exception:
            pass


def _selected_roles(args: argparse.Namespace):
    if args.roles is None:
        return None
    return tuple(args.roles.split(","))


def _non_scene_route(args: argparse.Namespace) -> bool:
    return any((
        args.symbol_game, args.mt000, args.refactor, args.ast_refactor, args.uts_trace,
        args.farm_antibodies, args.digest_intelligence, args.audit_diff is not None,
        args.list, args.list_roles, args.routes,
    ))


def _guard_roles(parser: argparse.ArgumentParser, args: argparse.Namespace):
    selected = _selected_roles(args)
    if selected is not None and _non_scene_route(args):
        parser.error("--roles applies only to --scene, --all, or the default scene sequence")
    return selected


def _symbol_route_selected(args: argparse.Namespace) -> bool:
    return bool(args.symbol_game or args.mt000 or args.refactor or args.ast_refactor)


def _print_symbol_route_banner(args: argparse.Namespace) -> None:
    if args.json or args.quiet:
        return
    print_banner()
    if args.mt000:
        print(
            f"{YELLOW}{BOLD}▶ RUNNING SYMBOL GAME CONTROL SPINE ON SPECIMEN mt_000...{RESET}\n"
        )
    elif args.ast_refactor:
        print(
            f"{YELLOW}{BOLD}▶ RUNNING LIVE AST PYTHON REFACTORING (4 ROUNDS) WITH FUNCTIONAL KERNEL EXTRACTION...{RESET}\n"
        )
    elif args.refactor:
        print(
            f"{YELLOW}{BOLD}▶ RUNNING CONTINUOUS MULTI-STEP CODE REFACTORING PACKET REDUCTION (6 ROUNDS)...{RESET}\n"
        )
    else:
        print(f"{YELLOW}{BOLD}▶ RUNNING SYMBOL GAME CONTROL SPINE ON INPUT...{RESET}\n")


def _symbol_problem_text(args: argparse.Namespace) -> str:
    input_text = "Verify claims and reduce 1-cochains across cell boundaries."
    if not args.input:
        return input_text
    input_path = Path(args.input)
    if input_path.exists():
        return input_path.read_text(encoding="utf-8")
    return args.input


def _invoke_symbol_route(controller, args: argparse.Namespace):
    if args.mt000:
        return controller.run_specimen_mt000()
    if args.ast_refactor:
        return controller.run_live_ast_refactoring_specimen()
    if args.refactor:
        return controller.run_refactoring_packet(
            max_steps=args.steps if args.steps != 4 else 6
        )
    return controller.run_problem(_symbol_problem_text(args), max_steps=args.steps)


def _print_symbol_rounds(res) -> None:
    for step_res in res["step_results"]:
        print(
            f"{WHITE}{BOLD}--- ROUND {step_res.step_index}: PACKET [{step_res.packet.task_id}] ---{RESET}"
        )
        print(
            f"  {GRAY}Obstruction Score:{RESET} Φ₁={step_res.obstruction_score.phi_1:.3f}, γ₂={step_res.obstruction_score.gamma_2:.3f}, count={step_res.obstruction_score.active_count}"
        )
        print(
            f"  {GRAY}Descent Verified:{RESET}  {GREEN}{step_res.strict_descent_passed}{RESET}"
        )
        print(f"  {GRAY}Action Taken:{RESET}      {YELLOW}{step_res.action_taken}{RESET}\n")
        for beat_index, beat in enumerate(step_res.character_debates, start=1):
            spk_color = _debate_speaker_color(beat.speaker)
            print(
                f"  {GRAY}[Beat {beat_index}]{RESET} {spk_color}{BOLD}{beat.speaker}{RESET} {GRAY}({beat.operator_tag}){RESET}"
            )
            print(f"    {beat.dialogue}\n")
        print(f"{GRAY}{'-' * 72}{RESET}\n")


def _print_symbol_game_result(res, args: argparse.Namespace) -> int:
    if args.json:
        print(json.dumps(res, indent=2, default=str))
        return 0
    print(f"  {GRAY}Task ID:{RESET}          {res['task_id']}")
    print(f"  {GRAY}Terminal Status:{RESET}  {MAGENTA}{BOLD}{res['terminal_status']}{RESET}")
    print(f"  {GRAY}Rounds Run:{RESET}       {GREEN}{res['rounds_completed']}{RESET}")
    print(f"  {GRAY}Evidence SHA-256:{RESET} {res['evidence_sha256']}")
    print(f"  {GRAY}UNS Trace File:{RESET}   {CYAN}{res['uns_trace_path']}{RESET}\n")
    if not args.quiet:
        _print_symbol_rounds(res)
    print(
        f"{GREEN}{BOLD}✔ Symbol Game Run Completed. Continuous UNS Markdown saved to:{RESET}\n  {res['uns_trace_path']}"
    )
    return 0


def _route_symbol_game(args: argparse.Namespace) -> Optional[int]:
    if not _symbol_route_selected(args):
        return None
    from omega_engine_pfp.controllers.symbol_game_controller import SymbolGameController

    controller = SymbolGameController()
    _print_symbol_route_banner(args)
    return _print_symbol_game_result(_invoke_symbol_route(controller, args), args)


def _audit_diff_text(args: argparse.Namespace) -> str:
    diff_text = args.audit_diff
    diff_path = Path(diff_text)
    if diff_path.exists() and diff_path.is_file():
        return diff_path.read_text(encoding="utf-8")
    return diff_text


def _route_audit_diff(args: argparse.Namespace) -> Optional[int]:
    if not args.audit_diff:
        return None
    from omega_engine_pfp.controllers.symbol_game_controller import SymbolGameController

    controller = SymbolGameController()
    res = controller.audit_pr_diff(_audit_diff_text(args), pr_title="CLI PR Diff Audit")
    if args.json:
        print(json.dumps(res, indent=2))
        return 0
    print_banner()
    print(f"{CYAN}{BOLD}▶ PULL REQUEST DIFF COCHAIN AUDIT (Symbol Game Spine):{RESET}\n")
    print(f"  {GRAY}Task ID:{RESET}         {WHITE}{res['task_id']}{RESET}")
    status_color = GREEN if res["terminal_status"] == "PASS_TO_MASTER" else YELLOW
    print(f"  {GRAY}Terminal Status:{RESET} {status_color}{res['terminal_status']}{RESET}")
    print(f"  {GRAY}UNS Trace Path:{RESET}  {res['uns_trace_path']}")
    print(f"  {GRAY}Evidence Digest:{RESET} {res['evidence_sha256']}")
    return 0


def _print_uts_records(records) -> None:
    print_banner()
    print(
        f"{CYAN}{BOLD}▶ UNIFIED OE TRACE STREAM (UTS) — {len(records)} Records Found:{RESET}\n"
    )
    for rec in records[-10:]:
        status_color = GREEN if rec.get("residuals", {}).get("is_exact") else YELLOW
        print(
            f"  {GRAY}[{rec.get('timestamp')}]{RESET} {WHITE}{BOLD}{rec.get('task_id')}{RESET} ({CYAN}{rec.get('model')}{RESET})"
        )
        print(
            f"    {GRAY}Verdict:{RESET}   {status_color}{rec.get('verdict', {}).get('verdict')}{RESET} ({rec.get('verdict', {}).get('terminal_status')})"
        )
        print(
            f"    {GRAY}Residuals:{RESET} Φ₁={rec.get('residuals', {}).get('phi1', 0.0):.3f}, γ₂={rec.get('residuals', {}).get('gamma2', 0.0):.3f}, Active={rec.get('residuals', {}).get('active_count', 0)}"
        )
        ab_list = rec.get("antibodies_mined", [])
        if ab_list:
            print(f"    {GRAY}Antibodies:{RESET} {MAGENTA}{', '.join(ab_list)}{RESET}")
        print(f"    {GRAY}Digest:{RESET}    {rec.get('evidence_sha256', '')[:24]}...\n")


def _route_uts_trace(args: argparse.Namespace) -> Optional[int]:
    if not args.uts_trace:
        return None
    from omega_engine_operating_system.adapters.intelligence_custody.intelligence_root import (
        resolve_intelligence_repo_root,
    )
    from omega_engine_pfp.domain.bridge.unified_oe_trace import (
        UnifiedOETraceStore,
    )
    from omega_engine_pfp.infrastructure.persistence.run_artifact_sink import (
        FilesystemRunArtifactSink,
    )

    sink = FilesystemRunArtifactSink(resolve_intelligence_repo_root())
    records = UnifiedOETraceStore(sink).read_all_traces()
    if args.json:
        print(json.dumps(records, indent=2))
        return 0
    _print_uts_records(records)
    return 0


def _farmed_defect_names(records) -> List[str]:
    defects: List[str] = []
    for rec in records:
        defects.extend(rec.get("verdict", {}).get("failure_modes", []))
    return list(dict.fromkeys(defects))


def _print_pharmacy_catalog(seeder, catalog) -> None:
    print_banner()
    print(f"{MAGENTA}{BOLD}▶ PHARMACY CATALOG & ANTIBODY HARVEST:{RESET}")
    print(f"  {GRAY}Catalog Path:{RESET} {seeder.catalog_file}")
    print(f"  {GRAY}Total Antibodies:{RESET} {GREEN}{len(catalog.get('antibodies', {}))}{RESET}")
    print(f"  {GRAY}Status:{RESET}           {WHITE}candidate (AuthorityEffect: None){RESET}\n")
    for antibody_id, antibody in catalog.get("antibodies", {}).items():
        print(
            f"  {YELLOW}{BOLD}• {antibody_id}{RESET} [{CYAN}{antibody.get('failure_class')}{RESET}] ({RED}{antibody.get('severity')}{RESET})"
        )
        print(
            f"    {GRAY}Action:{RESET}      {antibody.get('action')} ({antibody.get('constraint_type')})"
        )
        print(f"    {GRAY}Description:{RESET} {antibody.get('description')}")
        print(f"    {GRAY}Times Seen:{RESET}  {antibody.get('times_seen')}\n")


def _route_farm_antibodies(args: argparse.Namespace) -> Optional[int]:
    if not args.farm_antibodies:
        return None
    from omega_engine_epistemic_immune_system.domain.pharmacy_seeder import PharmacySeeder
    from omega_engine_epistemic_immune_system.infrastructure.pharmacy_writer import (
        filesystem_byte_writer,
        filesystem_catalog_bytes,
    )
    from omega_engine_operating_system.adapters.intelligence_custody.intelligence_root import (
        resolve_intelligence_repo_root,
    )
    from omega_engine_pfp.domain.bridge.unified_oe_trace import (
        UnifiedOETraceStore,
    )
    from omega_engine_pfp.infrastructure.persistence.run_artifact_sink import (
        FilesystemRunArtifactSink,
    )

    seeder = PharmacySeeder(
        byte_writer=filesystem_byte_writer,
        byte_source=filesystem_catalog_bytes,
    )
    sink = FilesystemRunArtifactSink(resolve_intelligence_repo_root())
    records = UnifiedOETraceStore(sink).read_all_traces()
    seeder.farm_antibodies_from_defects(
        _farmed_defect_names(records), run_id="cli_manual_farm", task_id="batch_farm_all_runs"
    )
    catalog = seeder.load_catalog()
    if args.json:
        print(json.dumps(catalog, indent=2))
        return 0
    _print_pharmacy_catalog(seeder, catalog)
    return 0


def _route_digest_intelligence(args: argparse.Namespace) -> Optional[int]:
    if not args.digest_intelligence:
        return None
    from omega_engine_woland.use_cases.intelligence_digestion.digestion_service import (
        digest_and_archive_intelligence,
    )

    receipt = digest_and_archive_intelligence(native_support=DefaultNativeOperationPort())
    if args.json:
        print(json.dumps(receipt.to_dict(), indent=2))
        return 0
    print_banner()
    print(f"{MAGENTA}{BOLD}▶ INTELLIGENCE DIGESTION & ARCHIVE:{RESET}")
    print(f"  {GRAY}Examined Runs:{RESET} {receipt.total_runs_examined}")
    print(f"  {GRAY}Archived Runs:{RESET} {GREEN}{receipt.total_runs_archived}{RESET}")
    print(f"  {GRAY}Status:{RESET}        PASS (AuthorityEffect: None)\n")
    return 0


def _dispatch_early_routes(args: argparse.Namespace) -> Optional[int]:
    for route in (
        _route_symbol_game,
        _route_audit_diff,
        _route_uts_trace,
        _route_farm_antibodies,
        _route_digest_intelligence,
    ):
        code = route(args)
        if code is not None:
            return code
    return None


def _route_routes(args: argparse.Namespace, controller: WolandBoutController, _selected) -> Optional[int]:
    if not args.routes:
        return None
    print(json.dumps(controller.route_inventory(), indent=2))
    return 0


def _route_list_roles(args: argparse.Namespace, controller: WolandBoutController, _selected) -> Optional[int]:
    if not args.list_roles:
        return None
    roles = controller.list_roles()
    if args.json:
        print(json.dumps(list(roles), indent=2))
    else:
        print("\n".join(roles))
    return 0


def _scene_catalog_rows(controller: WolandBoutController, scenes):
    rows = []
    for scene in scenes:
        rows.append(
            {
                "id": scene.id,
                "title": scene.title,
                "term": scene.multicategory_term_str,
                "fits": scene.fits,
                "roles": list(controller.list_roles(scene.id)),
            }
        )
    return rows


def _print_scene_catalog(scenes) -> None:
    print_banner()
    print(f"{WHITE}{BOLD}Registered Canonical Scenes ({len(scenes)} total):{RESET}\n")
    for scene in scenes:
        print(f"  {YELLOW}{BOLD}• {scene.id:32}{RESET} {WHITE}{scene.title}{RESET}")
        print(f"    {GRAY}Location:{RESET} {scene.location}")
        print(f"    {GRAY}Term:{RESET}     {CYAN}{scene.multicategory_term_str}{RESET}")
        print(f"    {GRAY}Residual:{RESET} {scene.residual_sort}\n")


def _route_list(args: argparse.Namespace, controller: WolandBoutController, _selected) -> Optional[int]:
    if not args.list:
        return None
    scenes = controller.list_scenes()
    if args.json:
        print(json.dumps(_scene_catalog_rows(controller, scenes), indent=2))
        return 0
    _print_scene_catalog(scenes)
    return 0


def _route_scene(args: argparse.Namespace, controller: WolandBoutController, selected_roles) -> Optional[int]:
    if not args.scene:
        return None
    receipt = controller.run_scene(
        args.scene, save_receipt=args.save_receipts, selected_roles=selected_roles
    )
    if receipt is None:
        err_msg = f"Error: Scene '{args.scene}' not found in canonical scenes.yaml"
        print(f"{RED}{err_msg}{RESET}")
        print(err_msg, file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(receipt.to_dict(), indent=2))
        return 0
    if not args.quiet:
        print_banner()
    print_scene_receipt(receipt, verbose=not args.quiet)
    return 0


def _dispatch_scene_routes(args, controller, selected_roles) -> Optional[int]:
    for route in (_route_routes, _route_list_roles, _route_list, _route_scene):
        code = route(args, controller, selected_roles)
        if code is not None:
            return code
    return None


def _run_default_scenes(args, controller, selected_roles) -> int:
    receipts = controller.run_all(
        save_receipts=args.save_receipts, selected_roles=selected_roles
    )
    if args.json:
        print(json.dumps([receipt.to_dict() for receipt in receipts], indent=2))
        return 0
    if not args.quiet:
        print_banner()
        print(
            f"{GREEN}{BOLD}Executing All {len(receipts)} Canonical Scenes in Sequence...{RESET}\n"
        )
    for receipt in receipts:
        print_scene_receipt(receipt, verbose=not args.quiet)
    if not args.quiet:
        print(f"{GREEN}{BOLD}✔ Completed execution of all {len(receipts)} scenes.{RESET}")
        if args.save_receipts:
            print(f"{GRAY}Trace artifacts saved to _ic/woland/{RESET}")
    return 0


def _run(argv: Optional[List[str]] = None) -> int:
    _reconfigure_stdout()
    parser = build_parser()
    args = parser.parse_args(argv)
    selected_roles = _guard_roles(parser, args)
    early = _dispatch_early_routes(args)
    if early is not None:
        return early
    controller = WolandBoutController()
    scene_code = _dispatch_scene_routes(args, controller, selected_roles)
    if scene_code is not None:
        return scene_code
    return _run_default_scenes(args, controller, selected_roles)


def main(argv: Optional[List[str]] = None) -> int:
    from omega_engine_pfp.functional_boundary import RustFunctionalRequired
    from omega_engine_woland.domain.residual_algebra.errors import ResidualAlgebraDomainError

    try:
        return _run(argv)
    except (RustFunctionalRequired, ResidualAlgebraDomainError) as exc:
        print(str(exc), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
