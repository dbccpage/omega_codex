"""Falsifying tests for the Act I-V dry-run contract migrator.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import importlib.util
import json
import subprocess
import sys
from pathlib import Path

import pytest

_ESTATE_THINNED = pytest.mark.skip(
    reason=(
        "Act IV partition asserts a corpus this branch thins: 267 governance "
        "contracts deleted, including the whole contracts_oeos vault. The plan "
        "enumerates files that are gone. Re-pin only after the plan is reworked "
        "-- it still has 19 targets landing on files it deletes and 5 collapse "
        "parents that exist nowhere (see PR #129)."
    )
)

_REPO_ROOT = Path(__file__).resolve().parents[3]
_SCRIPT = (
    _REPO_ROOT
    / "omega_engine_ppo"
    / "receipts"
    / "oegov_planning_20261010"
    / "legacy_artifacts"
    / "labyrinth_of_scribes"
    / "migrate_contracts.py"
)
_CONTRACTS = _REPO_ROOT / "omega_engine_governance" / "contracts"
_WINDOWS_COPY = (
    _CONTRACTS
    / "contracts_omega_engine_crates"
    / "functional"
    / "quotient_mass.contract copy.yaml"
)
_HOMOLOGY_BOUNDARY = (
    _CONTRACTS
    / "contracts_omega_engine_crates"
    / "mathematics"
    / "homology"
    / "boundary.contract.yaml"
)
_COHOMOLOGY_BOUNDARY = (
    _CONTRACTS
    / "contracts_omega_engine_crates"
    / "mathematics"
    / "cohomology"
    / "boundary.contract.yaml"
)


def _load_migrator():
    spec = importlib.util.spec_from_file_location("migrate_contracts", _SCRIPT)
    assert spec is not None
    assert spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


@pytest.fixture(scope="module")
def migrator():
    return _load_migrator()


@pytest.fixture(scope="module")
def plan(migrator):
    return migrator.build_plan(_CONTRACTS, "dry-run")


def _row_by_suffix(plan, suffix: str):
    matches = [row for row in plan.rows if row.source_path.endswith(suffix)]
    assert matches, f"no row ending with {suffix}"
    return matches


def test_default_cli_is_dry_run(migrator) -> None:
    parser = migrator.build_parser()
    args = parser.parse_args([])
    assert args.dry_run is True
    assert args.apply_writes is False
    assert migrator.resolve_mode(args.apply_writes) == "dry-run"
    assert migrator.APPLY_WRITES is False


def test_apply_writes_cli_exits_refused_and_does_not_copy(tmp_path: Path) -> None:
    marker = tmp_path / "estate.yaml"
    marker.write_text("untouched\n", encoding="utf-8")
    dest_copy = _CONTRACTS / "migrate_contracts.py"
    existed_before = dest_copy.exists()
    completed = subprocess.run(
        [sys.executable, str(_SCRIPT), "--apply-writes"],
        cwd=_REPO_ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    assert completed.returncode == 2
    assert "APPLY_WRITES_REFUSED" in completed.stderr
    assert marker.read_text(encoding="utf-8") == "untouched\n"
    assert dest_copy.exists() is existed_before
    if not existed_before:
        assert not dest_copy.exists()


def test_every_vault_yaml_has_exactly_one_manifest_row(migrator, plan) -> None:
    sources = migrator.discover_sources(_CONTRACTS)
    assert sources, "eight-vault walk returned no YAML"
    assert len(plan.rows) == len(sources)
    source_paths = [migrator.repo_relative(path) for _vault, path in sources]
    row_paths = [row.source_path for row in plan.rows]
    assert sorted(row_paths) == sorted(source_paths)
    assert len(set(row_paths)) == len(row_paths)


def test_refuse_manifest_when_a_source_has_no_row(migrator) -> None:
    present = _CONTRACTS / "contracts_base" / "base_contract.contract.yaml"
    missing = _CONTRACTS / "contracts_base" / "ghost.contract.yaml"
    assert present.is_file()
    assert not missing.exists()
    present_row = migrator.ManifestRow(
        source_path=migrator.repo_relative(present),
        sha256="0" * 64,
        target_path="x",
        action="keep",
        loss=False,
        bucket="keep",
        vault="contracts_base",
        source_rel="contracts_base/base_contract.contract.yaml",
        schema_version="omega.contract.v2",
        contract_id="urn:omega:constitution:base_contract:v2.0.0",
        newline="LF",
        bom=False,
        cr_present=False,
        filename_space=False,
        parseable=True,
        invented_laws=False,
        legacy_top_level_keys=(),
        residuals=(),
        dual_home_unicode_equal=None,
        winning_bytes=None,
    )
    with pytest.raises(migrator.MigrationRefusal, match="MANIFEST_INCOMPLETE_REFUSED"):
        migrator.completeness_or_refuse(
            [
                ("contracts_base", present),
                ("contracts_base", missing),
            ],
            (present_row,),
        )


@_ESTATE_THINNED
def test_act_iv_buckets_partition_the_estate(plan, migrator) -> None:
    buckets = migrator.bucket_counts(plan.rows)
    assert buckets["alias"] == 39
    assert buckets["collapse"] == 126
    assert buckets["encyclopedia"] == 561
    assert buckets["keep"] == 160
    assert sum(buckets.values()) == len(plan.rows)
    assert all(row.loss is False for row in plan.rows)
    assert all(row.invented_laws is False for row in plan.rows)


def test_windows_copy_is_gone_and_canonical_is_kept(plan) -> None:
    # The plan classified this Windows "copy" as an alias of the canonical
    # contract. It was deleted on 2026-09-25 (dbccpage/the_symbol_game PR 72);
    # it must not come back, and the canonical contract must survive.
    assert not _WINDOWS_COPY.exists()
    assert not [
        row
        for row in plan.rows
        if row.source_path.endswith(
            "contracts_omega_engine_crates/functional/quotient_mass.contract copy.yaml"
        )
    ]
    canonical = [
        r
        for r in plan.rows
        if r.source_rel == "contracts_omega_engine_crates/quotient_mass.contract.yaml"
    ]
    assert len(canonical) == 1
    assert canonical[0].action != "alias"


def test_homology_and_cohomology_boundary_stay_distinct(plan) -> None:
    assert _HOMOLOGY_BOUNDARY.is_file()
    assert _COHOMOLOGY_BOUNDARY.is_file()
    homology = _row_by_suffix(
        plan,
        "contracts_omega_engine_crates/mathematics/homology/boundary.contract.yaml",
    )[0]
    cohomology = _row_by_suffix(
        plan,
        "contracts_omega_engine_crates/mathematics/cohomology/boundary.contract.yaml",
    )[0]
    assert homology.action == "keep"
    assert cohomology.action == "keep"
    assert homology.bucket == "encyclopedia"
    assert cohomology.bucket == "encyclopedia"
    assert homology.contract_id != cohomology.contract_id
    assert homology.target_path != cohomology.target_path
    assert homology.contract_id == "urn:omega:math:boundary:v0.1.0"
    assert cohomology.contract_id == "urn:omega:state:boundary:v1.0.0"


@_ESTATE_THINNED
def test_oeos_dual_home_is_alias_and_os_host_is_keep(plan) -> None:
    oeos = _row_by_suffix(
        plan, "contracts_oeos/cas_store.contract.yaml"
    )[0]
    os_store = _row_by_suffix(
        plan,
        "contracts_omega_engine_operating_system/cas_store.contract.yaml",
    )[0]
    os_storage = _row_by_suffix(
        plan,
        "contracts_omega_engine_operating_system/cas_storage.contract.yaml",
    )[0]
    assert oeos.action == "alias"
    assert oeos.winning_bytes == "oeos_lf_source_of_truth"
    assert os_store.action == "keep"
    assert os_store.bucket == "keep"
    assert os_store.contract_id == oeos.contract_id
    assert os_storage.action == "keep"
    assert os_storage.contract_id != os_store.contract_id
    assert os_store.dual_home_unicode_equal is True


@_ESTATE_THINNED
def test_crate_group_husk_is_not_math_encyclopedia_group(plan) -> None:
    husk = _row_by_suffix(
        plan, "contracts_omega_engine_crates/group.contract.yaml"
    )[0]
    encyclopedia = _row_by_suffix(
        plan,
        "contracts_omega_engine_crates/mathematics/abstract_algebra/group.contract.yaml",
    )[0]
    assert husk.action == "collapse"
    assert encyclopedia.action == "keep"
    assert encyclopedia.bucket == "encyclopedia"
    assert husk.contract_id != encyclopedia.contract_id
    assert husk.contract_id == "urn:omega:crate:group:v2.0.0"
    assert encyclopedia.contract_id == "urn:omega:math:group:v0.1.0"


def test_rest_verbs_collapse_to_rest_api(plan) -> None:
    verbs = [
        _row_by_suffix(
            plan,
            f"contracts_omega_engine_operating_system/rest_verb_{verb}.contract.yaml",
        )[0]
        for verb in ("get", "post", "put", "patch", "delete")
    ]
    assert {row.action for row in verbs} == {"collapse"}
    targets = {row.target_path for row in verbs}
    assert len(targets) == 1
    assert targets.pop().endswith("20_os_kernel/services/rest_api.contract.yaml")


def test_upgrade_preserves_fields_and_does_not_invent_laws(migrator) -> None:
    original = {
        "schema_version": "omega.contract.v1",
        "contract_id": "urn:omega:products:packetization:v1.0.0",
        "title": "Packetization",
        "kind": "product_contract",
        "laws": ["existing law must survive"],
        "math": {"object_kind": "packetization"},
        "custom_extra": {"kept": True},
    }
    planned, residuals = migrator.plan_header_upgrade(original)
    assert migrator.fields_preserved(original, planned) is True
    assert planned["_invented_laws"] is False
    assert planned["legacy_document"]["custom_extra"] == {"kept": True}
    assert planned["legacy_document"]["laws"] == ["existing law must survive"]
    algebraic = (planned.get("specification") or {}).get("algebraic_structure") or {}
    assert algebraic.get("operations") != []
    assert "OPERATIONS_EMPTY_IS_NOT_A_LAW" not in residuals
    invented = migrator.plan_header_upgrade(
        {
            "schema_version": "omega.contract.v1",
            "contract_id": "urn:omega:x:y:v1.0.0",
            "title": "Bare",
        }
    )[0]
    spec = invented.get("specification") or {}
    algebraic = spec.get("algebraic_structure") or {}
    assert "operations" not in algebraic


def test_lf_normalize_refuses_bom_and_lone_cr(migrator) -> None:
    with pytest.raises(migrator.MigrationRefusal, match="UTF8_BOM_REFUSED"):
        migrator.lf_normalize_bytes(b"\xef\xbb\xbfschema_version: omega.contract.v1\n")
    with pytest.raises(migrator.MigrationRefusal, match="CRLF_REFUSED"):
        migrator.lf_normalize_bytes(b"schema_version: omega.contract.v1\r")
    assert migrator.lf_normalize_bytes(b"a\r\nb\r\n") == b"a\nb\n"


def test_dry_run_cli_writes_manifest_not_estate(
    migrator, tmp_path: Path
) -> None:
    contracts_root = tmp_path / "contracts"
    source = contracts_root / "contracts_base" / "review_fixture.contract.yaml"
    source.parent.mkdir(parents=True)
    source.write_bytes(
        b"schema_version: omega.contract.v1\n"
        b"contract_id: urn:omega:review:dry_run:v1.0.0\n"
        b"title: Dry-run source witness\n"
        b"kind: product_contract\n"
        b"custom_extra:\n  retained: true\n"
    )
    before = {path.relative_to(contracts_root).as_posix(): path.read_bytes()
              for path in contracts_root.rglob("*") if path.is_file()}
    manifest = tmp_path / "contract_migration_manifest.json"
    copy_probe = _CONTRACTS / "migrate_contracts.py"
    existed = copy_probe.exists()
    completed = subprocess.run(
        [
            sys.executable,
            str(_SCRIPT),
            "--dry-run",
            "--contracts-root",
            str(contracts_root),
            "--manifest",
            str(manifest),
        ],
        cwd=_REPO_ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert completed.returncode == 0, completed.stderr
    assert manifest.is_file()
    payload = json.loads(manifest.read_text(encoding="utf-8"))
    assert payload["apply_writes"] is False
    assert payload["estate_rewritten"] is False
    assert payload["copied_to_contracts_home"] is False
    assert payload["loss_any"] is False
    assert payload["row_count"] == len(payload["rows"])
    assert payload["row_count"] == payload["source_yaml_count"]
    assert payload["row_count"] == 1
    row = payload["rows"][0]
    assert row["source_rel"] == "contracts_base/review_fixture.contract.yaml"
    assert row["contract_id"] == "urn:omega:review:dry_run:v1.0.0"
    assert row["parseable"] is True
    assert row["sha256"] == hashlib.sha256(before[row["source_rel"]]).hexdigest()
    required = {"source_path", "sha256", "target_path", "action", "loss"}
    allowed_actions = {"keep", "upgrade", "alias", "collapse", "skip"}
    for row in payload["rows"]:
        assert required <= set(row)
        assert row["action"] in allowed_actions
        assert row["loss"] is False
        assert len(row["sha256"]) == 64
    assert copy_probe.exists() is existed
    after = {path.relative_to(contracts_root).as_posix(): path.read_bytes()
             for path in contracts_root.rglob("*") if path.is_file()}
    assert after == before
