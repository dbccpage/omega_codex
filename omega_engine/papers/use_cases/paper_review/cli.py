#!/usr/bin/env python3
"""Unified CLI Runner for omega-paper-review-swarm.

Canonical entrypoint implementing the 8-stage paper review, falsification, and
verification pipeline across research papers.

Stages:
  Stage 0: Preflight, Deposit Envelope Purity & Layout
  Stage 1: Mathematical Foundations, Dialect Firewall & Red-Team
  Stage 2: Formal Mechanization & Lean 4 Verification
  Stage 3: Exact Computational Engine & Techne Code Swarm
  Stage 4: Interactive Pedagogy & Companion Replay
  Stage 5: Documentation, Formatting & Monograph
  Stage 6: Packaging, Release ZIP Bundling & Checksum Witness
  Stage Ω: Canonical Severe Zenodo Republication Gate

AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import sys
import tempfile
from dataclasses import asdict

from .checklist import CACHES, audit
from .stages import (
    StageResult,
    SwarmReviewReceipt,
    _configure_console_utf8,
    _get_python_runner,
    _run_cmd,
    extract_paper_metadata,
    find_repo_root,
    resolve_paper_paths,
    run_all,
    run_republication_gate,
    run_stage_0,
    run_stage_1,
    run_stage_2,
    run_stage_3,
    run_stage_4,
    run_stage_5,
    run_stage_6,
    trigger_autop_handoff,
    trigger_paper_review_digestion,
)


def main() -> int:
    _configure_console_utf8()
    parser = argparse.ArgumentParser(
        description="Unified Single Point of Entry (SPOE) for Paper Review & Falsification Swarm"
    )
    subparsers = parser.add_subparsers(dest="subcommand", required=True)

    # run-all
    run_all_parser = subparsers.add_parser("run-all", help="Execute Stages 0 through 6 end-to-end")
    run_all_parser.add_argument("--paper-path", required=True, help="Path to paper directory or monograph markdown")
    run_all_parser.add_argument("--output", help="Path to write swarm review receipt JSON")
    run_all_parser.add_argument("--fuel", type=int, default=3, help="Bounded self-healing fuel cycles")
    run_all_parser.add_argument("--dev-only", action="store_true", help="Fast iterative loop skipping heavy stages")
    run_all_parser.add_argument("--verbose", action="store_true", help="Print verbose execution logging")
    run_all_parser.add_argument("--auto-rebuild", action=argparse.BooleanOptionalAction, default=True, help="Auto-rebuild derived assets via paper_edition when defects are found")
    run_all_parser.add_argument("--farm", action="store_true", help="Post-review dispatch: immediately harvest failure obstructions into OEEIS candidate antibodies")
    run_all_parser.add_argument("--no-digest", dest="digest", action="store_false", default=True, help="Disable post-review digestion into paper_reviews_digest.jsonl")

    # preflight
    pf_parser = subparsers.add_parser("preflight", help="Stage 0: Preflight, Deposit Envelope Purity & Layout")
    pf_parser.add_argument("--paper-path", required=True, help="Path to paper directory or monograph markdown")
    pf_parser.add_argument("--output", help="Path to write receipt JSON")

    # republication-gate
    rg_parser = subparsers.add_parser("republication-gate", help="Stage Ω: Canonical Severe Zenodo Republication Gate")
    rg_parser.add_argument("--paper-path", required=True, help="Path to paper directory or monograph markdown")
    rg_parser.add_argument("--output", help="Path to write receipt JSON")
    rg_parser.add_argument("--evidence", type=pathlib.Path, help="Optional hash-bound evidence bundle; recorded provenance never auto-passes a check")
    rg_parser.add_argument("--farm", action="store_true", help="Post-review dispatch: immediately harvest failure obstructions into OEEIS candidate antibodies")
    rg_parser.add_argument("--no-digest", dest="digest", action="store_false", default=True, help="Disable post-review digestion into paper_reviews_digest.jsonl")

    # gates
    gt_parser = subparsers.add_parser("gates", help="Execute deterministic unskippable Python gate engine rules")
    gt_parser.add_argument("--paper-path", required=True, help="Path to paper directory or monograph markdown")
    gt_parser.add_argument("--output", help="Path to write receipt JSON")
    gt_parser.add_argument("--format", choices=["json", "markdown"], default="json", help="Output format (default: json)")

    # old-man
    om_parser = subparsers.add_parser("old-man", help="Execute Old Man ChatGPT Red Team Natural Science Adversarial Audit")
    om_parser.add_argument("--paper-path", required=True, help="Path to paper directory or monograph markdown")
    om_parser.add_argument("--output-dir", help="Directory to write paired omc_report_{id}.jsonl and .md")

    args = parser.parse_args()

    if args.subcommand == "run-all":
        receipt = run_all(
            paper_path_input=args.paper_path,
            output_path=args.output,
            dev_only=getattr(args, "dev_only", False),
            fuel=getattr(args, "fuel", 3),
            verbose=getattr(args, "verbose", False),
            auto_rebuild=getattr(args, "auto_rebuild", True),
            farm=getattr(args, "farm", False),
            digest=getattr(args, "digest", True),
        )
        if not args.output:
            print(json.dumps(asdict(receipt), indent=2))
        return 0 if receipt.overall_status == "PASS" else 1

    elif args.subcommand == "preflight":
        paper_dir, monograph = resolve_paper_paths(args.paper_path)
        st0 = run_stage_0(paper_dir, monograph)
        rendered = json.dumps(asdict(st0), indent=2)
        if args.output:
            out_p = pathlib.Path(args.output).resolve()
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_text(rendered + "\n", encoding="utf-8")
        print(rendered)
        return 0 if st0.status == "PASS" else 1

    elif args.subcommand == "old-man":
        paper_dir, monograph = resolve_paper_paths(args.paper_path)
        from .old_man_red_team import OldManRedTeam
        out_dir = pathlib.Path(args.output_dir).resolve() if args.output_dir else None
        elder = OldManRedTeam(output_dir=out_dir)
        res = elder.audit_paper(paper_dir, monograph)
        print(f"[OldManRedTeam] Audit complete for {paper_dir.name}")
        print(f"[OldManRedTeam] Verdict: {res.verdict}")
        print(f"[OldManRedTeam] Machine line: {res.jsonl_path}")
        print(f"[OldManRedTeam] Human report: {res.markdown_path}")
        if res.decisive_blockers:
            print(f"[OldManRedTeam] Decisive Blockers ({len(res.decisive_blockers)}):")
            for b in res.decisive_blockers:
                print(f"  - {b}")
        return 0 if res.verdict in ("GO", "GO_WITH_OBLIGATIONS") else 1

    elif args.subcommand == "republication-gate":
        try:
            paper_dir, monograph = resolve_paper_paths(args.paper_path)
            output = pathlib.Path(args.output).resolve() if args.output else None
            if output is not None and output.is_relative_to(paper_dir):
                raise ValueError("Write the gate receipt outside the immutable paper package")
            if output is not None and output.exists():
                raise ValueError("Choose a new receipt path; existing files are never overwritten")
            gate = run_republication_gate(paper_dir, monograph, args.evidence)
            rendered = json.dumps(asdict(gate), indent=2)
            if output is not None:
                output.parent.mkdir(parents=True, exist_ok=True)
                with output.open("x", encoding="utf-8", newline="\n") as stream:
                    stream.write(rendered + "\n")
                if getattr(args, "digest", True):
                    try:
                        trigger_paper_review_digestion(
                            output,
                            repo_root=find_repo_root(output),
                            farm=getattr(args, "farm", False),
                        )
                    except Exception:
                        pass
            elif getattr(args, "farm", False):
                try:
                    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as tmp_f:
                        tmp_f.write(rendered + "\n")
                        tmp_p = pathlib.Path(tmp_f.name)
                    trigger_paper_review_digestion(
                        tmp_p,
                        repo_root=find_repo_root(paper_dir),
                        farm=True,
                    )
                except Exception:
                    pass
                finally:
                    try:
                        tmp_p.unlink(missing_ok=True)
                    except Exception:
                        pass
        except (OSError, ValueError) as error:
            parser.error(str(error))
        print(rendered)
        return 0 if gate.status == "PASS" else 1

    elif args.subcommand == "gates":
        try:
            paper_dir, _ = resolve_paper_paths(args.paper_path)
            from ..paper_gate_engine import PaperGateEngine
            engine = PaperGateEngine()
            receipt = engine.evaluate_directory(paper_dir)
            output_format = getattr(args, "format", "json")
            rendered = json.dumps(receipt.to_dict(), indent=2) if output_format == "json" else receipt.to_markdown()
            if args.output:
                out_p = pathlib.Path(args.output).resolve()
                out_p.parent.mkdir(parents=True, exist_ok=True)
                with out_p.open("w", encoding="utf-8", newline="\n") as stream:
                    stream.write(rendered + "\n")
            print(rendered)
            return 0 if receipt.overall_status == "PASS" else 1
        except Exception as error:
            parser.error(str(error))

    return 0


if __name__ == "__main__":
    sys.exit(main())
