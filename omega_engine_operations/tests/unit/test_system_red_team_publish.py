"""Publication artifacts must not launder incomplete receipts into evidence."""

import json
import sys

from omega_engine_operations.use_cases.verification.system_red_team import publish


def write_json(path, payload):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(payload), encoding="utf-8")


def write_jsonl(path, rows):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        "".join(json.dumps(row, sort_keys=True) + "\n" for row in rows),
        encoding="utf-8",
    )


def test_contract_packet_and_woland_topology_summaries_are_decisive(tmp_path):
    report = tmp_path / "report"
    source = tmp_path / "source"
    source.mkdir()
    write_jsonl(
        report / "baseline" / "contract_obligations.jsonl",
        [
            {
                "path": "omega_engine/moscow/govt/contracts/a.yaml",
                "status": "ENFORCEMENT_REVIEW_REQUIRED",
            },
            {
                "path": "omega_engine/crates_rs/omega_contracts/native/b.yaml",
                "status": "PARSE_REFUSED",
            },
        ],
    )
    write_jsonl(
        report / "baseline" / "inventory.jsonl",
        [
            {"record_type": "header", "source_commit": "fixture"},
            {
                "record_type": "file",
                "path": "omega_engine/moscow/woland/runtime.py",
                "blob_oid": "1" * 40,
                "sha256": "a" * 64,
            },
            {
                "record_type": "file",
                "path": "omega_engine/moscow/woland/facade.py",
                "blob_oid": "2" * 40,
                "sha256": "b" * 64,
            },
            {
                "record_type": "file",
                "path": "omega_engine/moscow/woland/profile/topology.py",
                "blob_oid": "3" * 40,
                "sha256": "c" * 64,
            },
            {
                "record_type": "file",
                "path": "omega_engine/moscow/woland/profile/profile_loader.py",
                "blob_oid": "4" * 40,
                "sha256": "d" * 64,
            },
        ],
    )
    topology_source = source / "omega_engine_woland" / "profile" / "topology.py"
    topology_source.parent.mkdir(parents=True)
    topology_source.write_text(
        "\n".join(["def woland_scene_graph_v1():", *("SceneSpecV1()" for _ in range(8)), *("SceneTransitionV1()" for _ in range(12)), 'entry_scene_id="patriarchs-ponds"']),
        encoding="utf-8",
    )
    loader_source = source / "omega_engine_woland" / "profile" / "profile_loader.py"
    loader_source.write_text(
        "\n".join(
            [
                '"act1_perception"',
                '"act2_retinue_debate"',
                '"act3_epistemic_sieve"',
                '"act4_sandbox"',
                '"act5_terminal_verdict"',
                '"act6_intern_report"',
                '"act7_crystallization"',
                'entry_scene_id="act1_perception"',
            ]
        ),
        encoding="utf-8",
    )
    runtime_source = source / "omega_engine_woland" / "runtime.py"
    runtime_source.write_text("load_woland_council_profile()\n", encoding="utf-8")
    service_source = source / "omega_engine_woland" / "use_cases" / "bout_service.py"
    service_source.parent.mkdir(parents=True)
    service_source.write_text(
        "def execute_7act_woland_bout(): pass\nscene_steps=7\n", encoding="utf-8"
    )

    contract_summary = publish.contract_packet_summary(report)
    assert contract_summary["total_rows"] == 2
    assert contract_summary["verified_rows"] == 0
    assert contract_summary["by_status"]["PARSE_REFUSED"] == 1
    assert publish.contract_packet_findings(contract_summary)[0]["id"] == "SYSRT-20260905-020"

    woland_summary = publish.woland_topology_summary(source, report)
    assert woland_summary["tracked_canonical_woland_files"] == 4
    assert woland_summary["tracked_legacy_agentic_woland_files"] == 0
    assert len(woland_summary["council_profile_loader"]["unique_act_scene_ids"]) == 7
    assert woland_summary["engineering_scene_graph"]["scene_spec_occurrences"] == 8
    assert woland_summary["external_production_callers"]["woland_scene_graph_v1"] == []
    assert publish.woland_topology_findings(woland_summary)[0]["id"] == "SYSRT-20260905-021"


def test_http_route_map_reports_provider_and_auth_gaps(tmp_path):
    report = tmp_path / "report"
    source = tmp_path / "source"
    source.mkdir()
    write_jsonl(
        report / "baseline" / "inventory.jsonl",
        [
            {
                "record_type": "file",
                "path": "server.ts",
                "blob_oid": "1" * 40,
                "sha256": "a" * 64,
            },
            {
                "record_type": "file",
                "path": "omega_engine/moscow/operads/controllers/router.py",
                "blob_oid": "2" * 40,
                "sha256": "b" * 64,
            },
        ],
    )
    (source / "server.ts").write_text(
        """
const app = express();
app.use(express.json({ limit: "50mb" }));
app.post("/api/extract-dag", async (req, res) => {
  const textResponse = await callNvidiaNIM(req.body.content, "system");
  res.json(JSON.parse(textResponse || "{}"));
});
""",
        encoding="utf-8",
    )
    router = source / "omega_engine/moscow/operads" / "controllers" / "router.py"
    router.parent.mkdir(parents=True)
    router.write_text(
        """
router = APIRouter(prefix="/api/oeop/v3", tags=["OEWAS V3"])
@router.post("/terms:compile", status_code=status.HTTP_200_OK)
def compile_licensed_term(req: CompileLicensedTermRequest):
    return api.compile_licensed_term(agent_id=req.agent_id, term_expr=req.term_expr)
""",
        encoding="utf-8",
    )

    summary = publish.route_map_summary(source, report)
    assert summary["total_routes"] == 2
    assert summary["routes_without_caller_auth_observed"] == 2
    assert summary["by_request_limit"]["express-json-50mb"] == 1
    assert summary["by_request_limit"]["dto-validation-no-route-byte-ceiling-observed"] == 1
    assert summary["provider_dispatch_routes"][0]["path"] == "/api/extract-dag"
    assert publish.route_map_findings(summary)[0]["id"] == "SYSRT-20260905-022"


def test_recovery_summary_promotes_missing_oewas_positive_witness():
    attacks = {
        "cases": [
            {
                "id": "RT-OEWAS-002",
                "execution_status": "EXECUTED",
                "security_status": "PASS",
                "positive_control": "UNVERIFIED",
                "recovery_status": "UNVERIFIED",
                "observed": {"cases": []},
            },
            {
                "id": "RT-NET-001",
                "execution_status": "EXECUTED",
                "security_status": "FAIL",
                "positive_control": "PASS",
                "recovery_status": "PASS",
            },
        ]
    }
    summary = publish.recovery_summary(attacks, {"cases": []})
    assert summary["total_attack_cases"] == 2
    assert summary["counts"]["positive_control"] == {"PASS": 1, "UNVERIFIED": 1}
    assert [case["id"] for case in summary["missing_recovery_observation"]] == [
        "RT-OEWAS-002"
    ]
    finding = publish.recovery_findings(summary)[0]
    assert finding["id"] == "SYSRT-20260905-023"
    assert finding["recovery_outcome"] == "UNVERIFIED"


def test_rust_surface_summary_reports_external_and_non_omega_members(tmp_path):
    report = tmp_path / "report"
    source = tmp_path / "source"
    write_jsonl(
        report / "baseline" / "inventory.jsonl",
        [
            {
                "record_type": "file",
                "path": "omega_engine/crates_rs/constants/src/lib.rs",
                "blob_oid": "1" * 40,
                "sha256": "a" * 64,
            },
            {
                "record_type": "file",
                "path": "_ooutwire/product_backlog/example/src/lib.rs",
                "blob_oid": "2" * 40,
                "sha256": "b" * 64,
            },
        ],
    )
    manifest = source / "omega_engine" / "crates_rs" / "Cargo.toml"
    manifest.parent.mkdir(parents=True)
    manifest.write_text('[workspace]\nmembers = ["constants"]\n', encoding="utf-8")
    member = source / "omega_engine" / "crates_rs" / "constants" / "Cargo.toml"
    member.parent.mkdir(parents=True)
    member.write_text('[package]\nname = "constants"\nversion = "0.0.0"\n', encoding="utf-8")

    summary = publish.rust_surface_summary(source, report)
    assert summary["tracked_rust_sources"] == 2
    assert summary["by_bucket"] == {
        "canonical_crates_rs": 1,
        "external_rust_outside_crates_rs": 1,
    }
    assert summary["workspace_member_count"] == 1
    assert summary["non_omega_workspace_members"][0]["package_name"] == "constants"
    assert publish.rust_surface_findings(summary)[0]["id"] == "SYSRT-20260905-024"


def test_skill_host_surface_summary_distinguishes_source_parity_from_projection_drift(tmp_path):
    report = tmp_path / "report"
    hosts = (".agents", ".codex", ".claude")
    rows = []
    for host in hosts:
        rows.extend(
            [
                {
                    "record_type": "file",
                    "path": f"{host}/skills/woland/SKILL.md",
                    "blob_oid": "1" * 40,
                    "sha256": "a" * 64,
                    "byte_count": 7,
                },
                {
                    "record_type": "file",
                    "path": f"{host}/agents/blackrod.md",
                    "blob_oid": "2" * 40,
                    "sha256": "b" * 64,
                    "byte_count": 9,
                },
            ]
        )
    write_jsonl(report / "baseline" / "inventory.jsonl", rows)

    summary = publish.skill_host_surface_summary(report)
    assert summary["host_counts"] == {
        ".agents": {"agents": 1, "skills": 1},
        ".codex": {"agents": 1, "skills": 1},
        ".claude": {"agents": 1, "skills": 1},
    }
    assert summary["parity"]["skills"]["missing_mirrors"] == []
    assert summary["parity"]["skills"]["hash_drift"] == []
    assert summary["related_open_finding"] == "SYSRT-20260905-018"
    assert "generated projections" in summary["nonclaim"]


def test_publish_skips_in_progress_cargo_and_preserves_failed_test_names(tmp_path, monkeypatch):
    evidence = tmp_path / "evidence"
    report = tmp_path / "report"
    stale = report / "evidence" / "cargo_remaining_baseline.json"
    stale.parent.mkdir(parents=True)
    stale.write_text("stale", encoding="utf-8")
    write_json(
        evidence / "baseline-remaining-cargo-001" / "baseline.json",
        {"schema": "omega.system-red-team.baseline.v1", "status": "IN_PROGRESS"},
    )
    write_json(
        evidence / "native-contracts-001" / "baseline.json",
        {
            "schema": "omega.system-red-team.baseline.v1",
            "authority_effect": "None",
            "status": "EXECUTED_WITH_FINDINGS",
            "commands": [
                {
                    "name": "omega_contracts",
                    "exit_code": 101,
                    "test_results": [
                        {"name": "contract_holds", "status": "ok"},
                        {"name": "contract_fails_closed", "status": "FAILED"},
                    ],
                    "suite_summaries": ["test result: FAILED. 1 passed; 1 failed"],
                    "compile_failure": False,
                }
            ],
        },
    )

    monkeypatch.setattr(
        sys,
        "argv",
        [
            "publish.py",
            "--evidence-root",
            str(evidence),
            "--report-root",
            str(report),
        ],
    )
    assert publish.main() == 0
    assert not stale.exists()
    blocked = [
        json.loads(line)
        for line in (report / "failures" / "blocked_checks.jsonl").read_text(
            encoding="utf-8"
        ).splitlines()
    ]
    assert blocked == [
        {
            "authority_effect": "None",
            "command": None,
            "exit_code": None,
            "id": "SYSRT-BLOCKED-20260905-001",
            "kind": None,
            "reason": "INCOMPLETE_RECEIPT_WITHOUT_COMMAND_STATUS",
            "receipt": "cargo_remaining_baseline.json",
            "receipt_status": "IN_PROGRESS",
            "state": "IN_PROGRESS",
            "status": "OPEN_VERIFICATION_BLOCKER",
        }
    ]

    rows = [
        json.loads(line)
        for line in (report / "failures" / "known_failures.jsonl").read_text(
            encoding="utf-8"
        ).splitlines()
    ]
    assert rows[-1]["failed_tests"] == ["contract_fails_closed"]
    assert rows[-1]["test_records"] == 2
    summary = json.loads((report / "coverage" / "failure_summary.json").read_text())
    assert summary["total_failure_rows"] == 1
    assert summary["by_kind"] == {"cargo": 1}
    assert summary["blocked_reasons"] == {"INCOMPLETE_RECEIPT_WITHOUT_COMMAND_STATUS": 1}
