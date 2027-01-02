"""CLI interface for launching Ooutwire CCRIC apparatus swarm campaigns.

AuthorityEffect: None.
Governed by Prime Rule Zero (PRIME_00) - internal cognitive simulation only.
"""

from __future__ import annotations

import argparse
import sys
import uuid
from pathlib import Path

from omega_engine_cognitive_operations.domain.apparatus_swarm import CampaignTargetKind
from omega_engine_cognitive_operations.infrastructure.apparatus_catalog_reader import (
    FilesystemApparatusCatalogReader,
)
from omega_engine_cognitive_operations.infrastructure.filesystem_reader import (
    FilesystemSubjectReader,
)
from omega_engine_cognitive_operations.use_cases.run_apparatus_swarm import (
    ExecuteApparatusCampaign,
    execute_apparatus_swarm_campaign,
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="ccric-swarm",
        description="Launch an Ooutwire CCRIC apparatus cognitive stress-test campaign.",
    )
    parser.add_argument("--campaign-id", default=None, help="Campaign UUID or identifier")
    parser.add_argument(
        "--target-kind",
        choices=["council_member", "code_module", "test_suite"],
        default="council_member",
        help="Target context kind",
    )
    parser.add_argument(
        "--target-id",
        required=True,
        help="Actor ID or file path to examine",
    )
    parser.add_argument(
        "--directorate",
        default="01_directorate_epistemological",
        help="Lead Directorate slug or canonical ID",
    )
    parser.add_argument(
        "--bureau",
        default="01_bureau_interrogation_and_infiltration",
        help="Lead Bureau slug or canonical ID",
    )
    parser.add_argument(
        "--operative",
        default="socrates",
        help="Lead operative conducting interrogation / probe",
    )
    parser.add_argument(
        "--exploit",
        action="append",
        dest="exploits",
        help="Specific exploit pattern IDs to evaluate (e.g. EXP-T1-01)",
    )
    parser.add_argument(
        "--dispatch-woland",
        action="store_true",
        help="Dispatch campaign receipt to Woland retinue bout runner for dialectical debate",
    )
    parser.add_argument(
        "--output-dir",
        default=None,
        help="Optional destination directory for Woland run outputs and persistence",
    )
    parser.add_argument(
        "--forms-dir",
        default=None,
        help="Optional custom council forms directory path",
    )
    parser.add_argument(
        "--root",
        default=".",
        help="Repository root path",
    )

    args = parser.parse_args(argv)
    campaign_id = args.campaign_id or str(uuid.uuid4())
    root_path = Path(args.root).resolve()

    catalog = (
        FilesystemApparatusCatalogReader(root_path, forms_path=Path(args.forms_dir).resolve())
        if args.forms_dir
        else FilesystemApparatusCatalogReader(root_path)
    )
    reader = FilesystemSubjectReader(root_path)

    command = ExecuteApparatusCampaign(
        campaign_id=campaign_id,
        target_kind=CampaignTargetKind(args.target_kind),
        target_id=args.target_id,
        lead_directorate=args.directorate,
        lead_bureau=args.bureau,
        lead_operative=args.operative,
        exploit_pattern_ids=tuple(args.exploits or ()),
        live_human_targeting=False,
        outbound_network_requested=False,
    )

    result = execute_apparatus_swarm_campaign(command, catalog, reader)
    if result.is_err():
        print(f"REFUSAL: {result.unwrap_err().code.value} - {result.unwrap_err().detail}", file=sys.stderr)
        return 1

    receipt = result.unwrap()
    print(receipt.script)
    print(f"Receipt SHA-256 Digest: {receipt.sha256_digest}")

    if args.dispatch_woland:
        try:
            from omega_engine_woland.domain.models import WolandBoutRequestV1
            from omega_engine_woland.entrypoints.cli import generate_task_key
            from omega_engine_woland.runtime import build_woland_service

            task_key = generate_task_key(f"apparatus_{receipt.campaign.campaign_id[:8]}")
            # Cognitive tension mapping into simplicial carrier complex:
            # Unmitigated vulnerabilities induce an open cochain obstruction across
            # the triad [operative, target, council invariant] (nodes 0, 1, 2).
            # When defenses hold firm, cochains are exact 0 (zero carrier).
            unmitigated_count = len(receipt.campaign.findings)
            weight = unmitigated_count * 5 if unmitigated_count > 0 else 0
            carrier_ctx = {
                "nodes": [0, 1, 2],
                "edges": [[0, 1], [1, 2], [2, 0]],
                "faces": [[0, 1, 2]],
                "cochains": {
                    "0->1": weight,
                    "1->2": weight,
                    "2->0": weight,
                },
                "campaign_id": receipt.campaign.campaign_id,
                "target_id": receipt.campaign.target_id,
                "target_kind": receipt.campaign.target_kind.value,
                "lead_directorate": receipt.campaign.lead_directorate,
                "lead_bureau": receipt.campaign.lead_bureau,
                "status": receipt.campaign.status.value,
                "findings": [
                    {
                        "finding_id": f.finding_id,
                        "exploit_pattern_id": f.exploit_pattern_id,
                        "exploit_pattern_name": f.exploit_pattern_name,
                        "vulnerability_observed": f.vulnerability_observed,
                        "severity": f.severity,
                    }
                    for f in receipt.campaign.findings
                ],
                "antibodies": [
                    {
                        "antibody_id": a.antibody_id,
                        "exploit_pattern_id": a.exploit_pattern_id,
                        "countermeasure_ref": a.countermeasure_ref,
                        "immune_defense_vector": a.immune_defense_vector,
                    }
                    for a in receipt.campaign.antibodies
                ],
            }

            woland_request = WolandBoutRequestV1(
                objective=(
                    f"Red-Cell Stress Bout: {receipt.campaign.lead_directorate} / {receipt.campaign.lead_bureau}\n"
                    f"Target: {receipt.campaign.target_id} ({receipt.campaign.target_kind.value})\n\n"
                    f"{receipt.script}"
                ).strip(),
                task_key=task_key,
                carrier_context=carrier_ctx,
                fixture_mode=True,
            )
            woland_root = Path(args.output_dir).resolve() if args.output_dir else root_path
            service = build_woland_service(repo_root=woland_root)
            outcome = service.execute_bout(woland_request)
            if outcome.is_ok:
                bout_res = outcome.unwrap()
                print("\nWoland Dialectical Bout Emergence:")
                print(f"Bout Receipt ID: {bout_res.receipt_id}")
                print(f"Terminal Verdict: {bout_res.terminal_verdict}")
                print(f"Consecration State: {bout_res.consecration_state}")
                if bout_res.summary_path and Path(bout_res.summary_path).exists():
                    import json

                    summary_doc = json.loads(Path(bout_res.summary_path).read_text(encoding="utf-8"))
                    asd = summary_doc.get("asd_telemetry", {})
                    if asd.get("stagnant"):
                        bridge_node = asd.get("lift", {}).get("bridge_node", "N/A")
                        print(f"Act IV Gauge Break Triggered: True (Bridge Node: {bridge_node}, Cochain Transported)")
                        pre_phi = summary_doc.get("pre_lift_measurement", {}).get("phi1", "0")
                        pre_gam = summary_doc.get("pre_lift_measurement", {}).get("gamma2", "0")
                        post_phi = summary_doc.get("carrier_measurement", {}).get("phi1", "0")
                        post_gam = summary_doc.get("carrier_measurement", {}).get("gamma2", "0")
                        print(f"Carrier Obstruction Delta: Phi1 {pre_phi} -> {post_phi}, Gamma2 {pre_gam} -> {post_gam}")
                    else:
                        print("Act IV Gauge Break Triggered: False (Zero Obstruction / Gauge Stable)")
            else:
                print(f"\nWoland Bout Refusal: {outcome.unwrap_err().code}")
        except Exception as exc:
            print(f"\nWoland Dispatch Skipped: {exc}", file=sys.stderr)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
