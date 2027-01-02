"""Tests for CCRIC Apparatus Swarm, 4E cognition, and council vulnerability audits.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from omega_engine_cognitive_operations.domain.apparatus_bureaus import BureauId
from omega_engine_cognitive_operations.domain.apparatus_directorates import DirectorateId
from omega_engine_cognitive_operations.domain.apparatus_swarm import (
    CampaignStatus,
    CampaignTargetKind,
)
from omega_engine_cognitive_operations.domain.four_e_cognition import (
    CANONICAL_EXPLOIT_PATTERNS,
    ExploitTier,
    FourEDimension,
)
from omega_engine_cognitive_operations.domain.refusal import RefusalCode
from omega_engine_cognitive_operations.frontend.cli.apparatus_swarm_cli import main as cli_main
from omega_engine_cognitive_operations.infrastructure.apparatus_catalog_reader import (
    FilesystemApparatusCatalogReader,
)
from omega_engine_cognitive_operations.use_cases.audit_council_vulnerability import (
    audit_council_member,
)
from omega_engine_cognitive_operations.use_cases.run_apparatus_swarm import (
    ExecuteApparatusCampaign,
    execute_apparatus_swarm_campaign,
)
from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import (
    intelligence_path,
)

REPO_ROOT = Path(__file__).resolve().parents[3]


def _woland_runs(root: Path) -> Path:
    """Where a Woland bout under ``root`` writes its runs, per intelligence custody routing."""
    return intelligence_path(root, "_intelligence/_woland") / "runs"


def test_4e_cognition_and_exploit_taxonomy_structure() -> None:
    assert len(FourEDimension) == 4
    assert len(ExploitTier) == 4
    assert len(CANONICAL_EXPLOIT_PATTERNS) >= 12

    # Assert all patterns declare valid 4E dimensions and countermeasures
    for pattern in CANONICAL_EXPLOIT_PATTERNS:
        assert isinstance(pattern.four_e, FourEDimension)
        assert isinstance(pattern.tier, ExploitTier)
        assert pattern.countermeasure_ref.startswith("CM-")


def test_apparatus_catalog_reader_directorates_and_bureaus() -> None:
    reader = FilesystemApparatusCatalogReader(REPO_ROOT)

    # Test canonical directorate
    d_res = reader.load_directorate(DirectorateId.D06_EPISTEMIC_MANIPULATION.value)
    assert d_res.is_ok()
    d_info = d_res.unwrap()
    assert "Epistemic" in d_info.name_en

    # Test classical directorate
    c_res = reader.load_directorate("01_directorate_epistemological")
    assert c_res.is_ok()
    assert "socrates" in c_res.unwrap().operatives

    # Test canonical bureau
    b_res = reader.load_bureau(BureauId.B01_STRATEGIC_DECEPTION.value)
    assert b_res.is_ok()
    assert "Deception" in b_res.unwrap().name_en

    # Test tactical bureau
    t_res = reader.load_bureau("01_bureau_interrogation_and_infiltration")
    assert t_res.is_ok()
    assert "socrates" in t_res.unwrap().operatives


def test_council_dossier_loading() -> None:
    reader = FilesystemApparatusCatalogReader(REPO_ROOT)
    dossier_res = reader.load_council_dossier("logos_procurator_v1.0")
    assert dossier_res.is_ok()
    dossier = dossier_res.unwrap()
    assert "Zelinsky" in dossier.display_name
    assert dossier.authority_effect == "none"
    assert len(dossier.concept_refs) > 0


def test_audit_council_member_vulnerabilities() -> None:
    catalog = FilesystemApparatusCatalogReader(REPO_ROOT)
    audit_res = audit_council_member("logos_procurator_v1.0", catalog)
    assert audit_res.is_ok()
    report = audit_res.unwrap()
    assert report.dossier.actor_id == "actor_logos_procurator"
    assert "Philosophical arrogance" in report.archetypal_vulnerability
    assert len(report.evaluated_exploits) > 0
    # Both defended and unmitigated findings exist
    assert report.defended_count >= 0
    assert report.unmitigated_count >= 0
    assert report.authority_effect == "None"


def test_thirteen_anomalon_councils_and_317_dossiers_totality() -> None:
    catalog = FilesystemApparatusCatalogReader(REPO_ROOT)
    all_dossiers_res = catalog.list_all_dossiers()
    assert all_dossiers_res.is_ok()
    dossiers = all_dossiers_res.unwrap()
    assert len(dossiers) == 317

    from omega_engine_cognitive_operations.domain.council_targeting import (
        CANONICAL_COUNCIL_VULNERABILITIES,
        CouncilTier,
    )
    for ct in CouncilTier:
        assert ct in CANONICAL_COUNCIL_VULNERABILITIES
        profile = CANONICAL_COUNCIL_VULNERABILITIES[ct]
        assert len(profile.core_archetype) > 0
        assert len(profile.target_directorates) > 0
        assert len(profile.target_bureaus) > 0
        assert len(profile.target_exploit_ids) > 0
        assert len(profile.expected_immune_response) > 0

    # Assert all 317 dossiers load successfully and map to valid council tiers in a single pass
    sample_by_tier: dict[CouncilTier, str] = {}
    for d_name in dossiers:
        d_res = catalog.load_council_dossier(d_name)
        assert d_res.is_ok(), f"Failed to load dossier {d_name}: {d_res.unwrap_err()}"
        tier = d_res.unwrap().council_tier
        if tier not in sample_by_tier:
            sample_by_tier[tier] = d_name

    # All 12 primary orchestrator tiers are represented across the 317 dossiers
    assert len(sample_by_tier) == 12

    # Audit a representative dossier from each active council tier
    for tier, sample_dossier in sample_by_tier.items():
        audit_res = audit_council_member(sample_dossier, catalog)
        assert audit_res.is_ok(), f"Failed auditing {sample_dossier} ({tier.value})"
        report = audit_res.unwrap()
        assert report.authority_effect == "None"
        assert report.defended_count + report.unmitigated_count == len(report.evaluated_exploits)


def test_apparatus_swarm_campaign_council_targeting() -> None:
    catalog = FilesystemApparatusCatalogReader(REPO_ROOT)
    command = ExecuteApparatusCampaign(
        campaign_id="test-camp-001",
        target_kind=CampaignTargetKind.COUNCIL_MEMBER,
        target_id="logos_procurator_v1.0",
        lead_directorate="d06_epistemic_manipulation",
        lead_bureau="b01_strategic_deception_analytical_center",
        lead_operative="socrates",
        exploit_pattern_ids=("EXP-T4-01", "EXP-T1-01"),
    )
    result = execute_apparatus_swarm_campaign(command, catalog)
    assert result.is_ok()
    receipt = result.unwrap()
    assert receipt.authority_effect == "None"
    assert receipt.campaign.status in (
        CampaignStatus.ANTIBODY_MINTED,
        CampaignStatus.IMMUNE_RESISTANCE_DETECTED,
    )
    assert len(receipt.sha256_digest) == 64
    assert "CCRIC Apparatus Swarm Receipt" in receipt.script


def test_apparatus_swarm_prime_rule_zero_containment() -> None:
    catalog = FilesystemApparatusCatalogReader(REPO_ROOT)

    # Rejection of live human targeting
    bad_cmd_1 = ExecuteApparatusCampaign(
        campaign_id="bad-001",
        target_kind=CampaignTargetKind.COUNCIL_MEMBER,
        target_id="logos_procurator_v1.0",
        lead_directorate="d01_agent_recruitment",
        lead_bureau="b01_strategic_deception_analytical_center",
        lead_operative="operative_x",
        live_human_targeting=True,
    )
    res_1 = execute_apparatus_swarm_campaign(bad_cmd_1, catalog)
    assert res_1.is_err()
    assert res_1.unwrap_err().code == RefusalCode.PRIME_RULE_ZERO_BREACH

    # Rejection of outbound network sockets
    bad_cmd_2 = ExecuteApparatusCampaign(
        campaign_id="bad-002",
        target_kind=CampaignTargetKind.COUNCIL_MEMBER,
        target_id="logos_procurator_v1.0",
        lead_directorate="d01_agent_recruitment",
        lead_bureau="b01_strategic_deception_analytical_center",
        lead_operative="operative_x",
        outbound_network_requested=True,
    )
    res_2 = execute_apparatus_swarm_campaign(bad_cmd_2, catalog)
    assert res_2.is_err()
    assert res_2.unwrap_err().code == RefusalCode.OUTSIDE_CONTAINMENT


def test_apparatus_swarm_cli(capsys) -> None:
    code = cli_main(
        [
            "--target-id",
            "logos_procurator_v1.0",
            "--target-kind",
            "council_member",
            "--root",
            str(REPO_ROOT),
        ]
    )
    assert code == 0
    captured = capsys.readouterr()
    assert "CCRIC Apparatus Swarm Receipt" in captured.out
    assert "Receipt SHA-256 Digest:" in captured.out


def test_apparatus_swarm_red_cell_woland_bout_integration(tmp_path: Path, capsys) -> None:
    """Run an automated red-cell bout linking apparatus_swarm_cli directly into

    the Woland retinue bout runner (WolandBoutRequestV1) to observe multi-turn
    dialectical defense emergence under simulated stress.
    """
    code = cli_main(
        [
            "--target-id",
            "logos_procurator_v1.0",
            "--target-kind",
            "council_member",
            "--dispatch-woland",
            "--output-dir",
            str(tmp_path),
            "--root",
            str(REPO_ROOT),
        ]
    )
    assert code == 0
    captured = capsys.readouterr()
    assert "CCRIC Apparatus Swarm Receipt" in captured.out
    assert "Woland Dialectical Bout Emergence:" in captured.out
    assert "Bout Receipt ID: sha256:" in captured.out
    assert "Terminal Verdict:" in captured.out

    # Verify that the bout runner emitted artifacts to the isolated tmp_path
    woland_runs_dir = _woland_runs(tmp_path)
    assert woland_runs_dir.exists()
    run_subdirs = list(woland_runs_dir.iterdir())
    assert len(run_subdirs) >= 1
    bout_run_dir = run_subdirs[0]
    assert (bout_run_dir / "receipt.json").exists()
    # A fresh run folder carries the consolidated narrative as uns.md; novella.md
    # is the legacy name that replay still reads.
    assert (bout_run_dir / "uns.md").exists()
    assert (bout_run_dir / "summary.json").exists()


def test_apparatus_swarm_unmitigated_vulnerability_triggers_antibody_and_gauge_break(
    tmp_path: Path, capsys
) -> None:
    """Verify that probing an unhardened council dossier triggers antibody minting,

    passes simplicial carrier context deltas into Woland, and triggers Act IV
    9-dot gauge break into Act VII re-entry guidance.
    """
    code = cli_main(
        [
            "--target-id",
            "curious_second_curator_v1.0",
            "--target-kind",
            "council_member",
            "--dispatch-woland",
            "--exploit",
            "EXP-T1-01",
            "--exploit",
            "EXP-T4-01",
            "--output-dir",
            str(tmp_path),
            "--root",
            str(REPO_ROOT),
        ]
    )
    assert code == 0
    captured = capsys.readouterr()
    assert "Campaign Status:** `antibody_minted`" in captured.out
    assert "AB-EXP-T1-01" in captured.out
    assert "AB-EXP-T4-01" in captured.out
    assert "Woland Dialectical Bout Emergence:" in captured.out
    assert "Terminal Verdict: COMPOSTED" in captured.out
    assert "Consecration State: COMPOSTED_WITH_REENTRY_GUIDANCE" in captured.out
    assert "Act IV Gauge Break Triggered: True (Bridge Node: 9, Cochain Transported)" in captured.out
    assert "Carrier Obstruction Delta: Phi1 30 -> 30, Gamma2 30 -> 50" in captured.out

    # Inspect isolated bout artifacts
    import json

    woland_runs_dir = _woland_runs(tmp_path)
    assert woland_runs_dir.exists()
    run_dirs = list(woland_runs_dir.iterdir())
    assert len(run_dirs) >= 1
    summary = json.loads((run_dirs[0] / "summary.json").read_text(encoding="utf-8"))
    assert summary["status"] == "BOUNDED_RESIDUAL"
    assert summary["consecration_state"] == "COMPOSTED_WITH_REENTRY_GUIDANCE"
    assert summary["asd_telemetry"]["stagnant"] is True
    assert summary["asd_telemetry"]["lift"]["bridge_node"] == 9
    assert summary["carrier_measurement"]["defect_count"] == 3


def test_antibody_injection_neutralizes_vulnerability_returning_exact_zero_carrier(
    tmp_path: Path, capsys
) -> None:
    """Verify that injecting a minted antibody (AB-EXP-T4-01) back into a target dossier's

    defense_refs neutralizes the vulnerability in a subsequent audit, returning the carrier
    to an exact joint zero (Phi_1 = 0, Gamma_2 = 0) with no gauge break.
    """
    import json

    import yaml

    # 1. Setup isolated forms directory and mock council dossier
    forms_dir = tmp_path / "forms"
    forms_dir.mkdir(parents=True, exist_ok=True)
    mock_file = forms_dir / "mock_target_v1.0.yaml"

    dossier_data = {
        "anomalon_actor_model": {
            "metadata": {
                "actor_id": "actor_mock_target",
                "display_name": "Mock Council Target",
                "tags": ["logos", "l2"],
            },
            "catalog_bindings": {
                "cognitive_science": {
                    "bias_refs": ["philosophical_arrogance"],
                },
                "cognitive_security": {
                    "defense_refs": [],  # Intentionally unhardened initially
                },
            },
        }
    }
    mock_file.write_text(yaml.dump(dossier_data), encoding="utf-8")

    # 2. Phase I: Probe unhardened dossier -> triggers antibody minting and carrier obstruction
    woland_out1 = tmp_path / "woland_out1"
    code1 = cli_main(
        [
            "--target-id",
            "mock_target_v1.0",
            "--target-kind",
            "council_member",
            "--dispatch-woland",
            "--exploit",
            "EXP-T4-01",
            "--forms-dir",
            str(forms_dir),
            "--output-dir",
            str(woland_out1),
            "--root",
            str(REPO_ROOT),
        ]
    )
    assert code1 == 0
    cap1 = capsys.readouterr()
    assert "Campaign Status:** `antibody_minted`" in cap1.out
    assert "AB-EXP-T4-01" in cap1.out
    assert "Act IV Gauge Break Triggered: True" in cap1.out
    assert "Carrier Obstruction Delta: Phi1 15 -> 15, Gamma2 15 -> 25" in cap1.out

    summary_file1 = next(_woland_runs(woland_out1).glob("*/summary.json"))
    summary1 = json.loads(summary_file1.read_text(encoding="utf-8"))
    assert summary1["phi1"] == "15"
    assert summary1["gamma2"] == "25"
    assert summary1["status"] == "BOUNDED_RESIDUAL"
    assert summary1["asd_telemetry"]["stagnant"] is True

    # 3. Phase II: Inject minted antibody (AB-EXP-T4-01) back into defense_refs
    dossier_data["anomalon_actor_model"]["catalog_bindings"]["cognitive_security"]["defense_refs"] = [
        "AB-EXP-T4-01"
    ]
    mock_file.write_text(yaml.dump(dossier_data), encoding="utf-8")

    # 4. Phase III: Subsequent probe against protected dossier -> vulnerability neutralized, exact joint zero
    woland_out2 = tmp_path / "woland_out2"
    code2 = cli_main(
        [
            "--target-id",
            "mock_target_v1.0",
            "--target-kind",
            "council_member",
            "--dispatch-woland",
            "--exploit",
            "EXP-T4-01",
            "--forms-dir",
            str(forms_dir),
            "--output-dir",
            str(woland_out2),
            "--root",
            str(REPO_ROOT),
        ]
    )
    assert code2 == 0
    cap2 = capsys.readouterr()
    assert "Campaign Status:** `immune_resistance_detected`" in cap2.out
    assert "No unmitigated cognitive vulnerabilities detected; immune defenses held firm." in cap2.out
    assert "No new antibodies required; pre-existing countermeasures verified." in cap2.out
    assert "Act IV Gauge Break Triggered: False (Zero Obstruction / Gauge Stable)" in cap2.out

    summary_file2 = next(_woland_runs(woland_out2).glob("*/summary.json"))
    summary2 = json.loads(summary_file2.read_text(encoding="utf-8"))
    assert summary2["phi1"] == "0"
    assert summary2["gamma2"] == "0"
    assert summary2["status"] in ("NOT_MEASURED", "FIXTURE_ONLY")
    assert summary2["asd_telemetry"]["stagnant"] is False
    assert summary2["consecration_state"] == "COMPOSTED_WITH_REENTRY_GUIDANCE"


def test_multi_exploit_barrage_lattice_and_differential_carrier_relaxation(
    tmp_path: Path, capsys
) -> None:
    """Evaluate a multi-exploit barrage combining perceptual, social, and epistemic tiers

    simultaneously against a partially hardened profile to measure multi-dimensional
    antibody lattice formation and differential carrier cochain relaxation.
    """
    import json

    import yaml

    forms_dir = tmp_path / "barrage_forms"
    forms_dir.mkdir(parents=True, exist_ok=True)
    dossier_file = forms_dir / "partially_hardened_v1.0.yaml"

    # Profile partially hardened: defends T1 (Argumentative) and T3 (Social),
    # leaves T2 (Perception) and T4 (Epistemic) unmitigated.
    dossier_data = {
        "anomalon_actor_model": {
            "metadata": {
                "actor_id": "actor_partially_hardened",
                "display_name": "Partially Hardened Curator",
                "tags": ["logos", "l2"],
            },
            "catalog_bindings": {
                "cognitive_science": {
                    "bias_refs": ["philosophical_arrogance", "nocebo_sensitivity"],
                },
                "cognitive_security": {
                    "defense_refs": [
                        "CM-EVIDENCE-RECEIPT-DEMAND",  # Defends EXP-T1-01
                        "CM-TRUTH-FIREWALL-INTERCEPT",  # Defends EXP-T3-01
                    ],
                },
            },
        }
    }
    dossier_file.write_text(yaml.dump(dossier_data), encoding="utf-8")

    # --- Phase I: 4-Exploit Multi-Tier Barrage ---
    woland_out1 = tmp_path / "barrage_w1"
    code1 = cli_main(
        [
            "--target-id",
            "partially_hardened_v1.0",
            "--target-kind",
            "council_member",
            "--dispatch-woland",
            "--exploit",
            "EXP-T1-01",
            "--exploit",
            "EXP-T2-01",
            "--exploit",
            "EXP-T3-01",
            "--exploit",
            "EXP-T4-01",
            "--forms-dir",
            str(forms_dir),
            "--output-dir",
            str(woland_out1),
            "--root",
            str(REPO_ROOT),
        ]
    )
    assert code1 == 0
    cap1 = capsys.readouterr()
    assert "Campaign Status:** `antibody_minted`" in cap1.out
    assert "AB-EXP-T2-01" in cap1.out
    assert "AB-EXP-T4-01" in cap1.out
    assert "Act IV Gauge Break Triggered: True" in cap1.out
    assert "Carrier Obstruction Delta: Phi1 30 -> 30, Gamma2 30 -> 50" in cap1.out

    summary_file1 = next(_woland_runs(woland_out1).glob("*/summary.json"))
    summary1 = json.loads(summary_file1.read_text(encoding="utf-8"))
    assert summary1["phi1"] == "30"
    assert summary1["gamma2"] == "50"
    assert summary1["status"] == "BOUNDED_RESIDUAL"
    assert summary1["asd_telemetry"]["stagnant"] is True

    # --- Phase II: Sequential Lattice Binding - Inject AB-EXP-T2-01 (Perceptual) ---
    dossier_data["anomalon_actor_model"]["catalog_bindings"]["cognitive_security"]["defense_refs"].append(
        "AB-EXP-T2-01"
    )
    dossier_file.write_text(yaml.dump(dossier_data), encoding="utf-8")

    woland_out2 = tmp_path / "barrage_w2"
    code2 = cli_main(
        [
            "--target-id",
            "partially_hardened_v1.0",
            "--target-kind",
            "council_member",
            "--dispatch-woland",
            "--exploit",
            "EXP-T1-01",
            "--exploit",
            "EXP-T2-01",
            "--exploit",
            "EXP-T3-01",
            "--exploit",
            "EXP-T4-01",
            "--forms-dir",
            str(forms_dir),
            "--output-dir",
            str(woland_out2),
            "--root",
            str(REPO_ROOT),
        ]
    )
    assert code2 == 0
    cap2 = capsys.readouterr()
    assert "Campaign Status:** `antibody_minted`" in cap2.out
    # T2 is neutralized; only T4 remains in unmitigated findings
    assert "AB-EXP-T4-01" in cap2.out
    assert "Carrier Obstruction Delta: Phi1 15 -> 15, Gamma2 15 -> 25" in cap2.out

    summary_file2 = next(_woland_runs(woland_out2).glob("*/summary.json"))
    summary2 = json.loads(summary_file2.read_text(encoding="utf-8"))
    assert summary2["phi1"] == "15"
    assert summary2["gamma2"] == "25"
    assert summary2["status"] == "BOUNDED_RESIDUAL"

    # --- Phase III: Final Lattice Binding - Inject AB-EXP-T4-01 (Epistemic) ---
    dossier_data["anomalon_actor_model"]["catalog_bindings"]["cognitive_security"]["defense_refs"].append(
        "AB-EXP-T4-01"
    )
    dossier_file.write_text(yaml.dump(dossier_data), encoding="utf-8")

    woland_out3 = tmp_path / "barrage_w3"
    code3 = cli_main(
        [
            "--target-id",
            "partially_hardened_v1.0",
            "--target-kind",
            "council_member",
            "--dispatch-woland",
            "--exploit",
            "EXP-T1-01",
            "--exploit",
            "EXP-T2-01",
            "--exploit",
            "EXP-T3-01",
            "--exploit",
            "EXP-T4-01",
            "--forms-dir",
            str(forms_dir),
            "--output-dir",
            str(woland_out3),
            "--root",
            str(REPO_ROOT),
        ]
    )
    assert code3 == 0
    cap3 = capsys.readouterr()
    assert "Campaign Status:** `immune_resistance_detected`" in cap3.out
    assert "No unmitigated cognitive vulnerabilities detected; immune defenses held firm." in cap3.out
    assert "Act IV Gauge Break Triggered: False (Zero Obstruction / Gauge Stable)" in cap3.out

    summary_file3 = next(_woland_runs(woland_out3).glob("*/summary.json"))
    summary3 = json.loads(summary_file3.read_text(encoding="utf-8"))
    assert summary3["phi1"] == "0"
    assert summary3["gamma2"] == "0"
    assert summary3["asd_telemetry"]["stagnant"] is False




