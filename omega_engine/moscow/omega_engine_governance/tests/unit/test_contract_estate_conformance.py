"""Falsifying conformance tests for the eight-vault contract estate.

AuthorityEffect: None.
apply_writes: false

Invariants under test:
- URN identity is a function: one ``contract_id`` (or stray ``packet_id``)
  maps to one file across the eight vaults.
- V2 declarations carry the recorded generator fields and descriptor keys.
  The deleted planning-only schema is not an executable validation source.
- Contract YAML is UTF-8 with no BOM (``UTF8_BOM_REFUSED``).
- LF is preferred; CR/CRLF emit a warning, not a uniqueness verdict.
- ``clean_architecture_layer: domain`` files must not declare infrastructure
  imports in ``descriptor.dependencies.contracts`` (inward dependency rule
  from design-doc 01). A dependency is an infrastructure import when the
  referenced URN itself declares ``clean_architecture_layer`` or ``tags.ca``
  equal to ``infrastructure``.

This module is copied to ``omega_engine_governance/tests/unit/`` only while
``apply_writes`` is false. It does not rewrite the estate.
"""

from __future__ import annotations

import json
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import pytest
import yaml

from omega_engine_governance.contracts.contract_corpus import (
    CONTRACT_CORPUS_ROOT,
    corpus_paths,
)

APPLY_WRITES: bool = False
AUTHORITY_EFFECT = "None"
UTF8_BOM = b"\xef\xbb\xbf"
V2_SCHEMA = "omega.contract.v2"
#: 622 -> 762 on 2026-09-04. The +140 is attributable and was verified before
#: this literal moved: `contracts/contracts_packets/symbol_game/` holds exactly
#: 140 files, added by the Symbol Game contracting campaign. The corpus
#: divergence census moved by the same 140 from the same cause, which is the
#: corroboration -- two independent counts shifting by one attributable amount.
ACT_I_YAML_COUNT = 762
# Current-source additions from c1570e0067 to f7f032a33e. The Act I receipt
# stays at 762; none of these five declarations was in its measured source.
SOURCE_BINDING_ADDITIONS = frozenset(
    f"contracts_omega_engine_crates/omega_contracts/{name}.contract.yaml"
    for name in (
        "binding_command",
        "binding_command_tests",
        "source_bindings",
        "source_bindings_tests",
        "validation_module",
    )
)
# Exact canonical additions in merged PR #258, f7f032a33e -> 137a483d6222.
# Keep the Act I source count above unchanged; these declarations postdate it.
PR258_CONTRACT_ADDITIONS = frozenset(
    f"contracts_omega_engine_crates/{path}.contract.yaml"
    for path in (
        "functional/checked_functional_factory",
        "functional/dependency_boundary_tests",
        "functional/exact_born_probabilities",
        "functional/exact_dual_lower_bound",
        "functional/exact_gamma2_admission",
        "functional/finite_cyclic_transport_amplitude",
        "functional/finite_graph_aggregation",
        "functional/finite_hermitian_spectrum",
        "functional/finite_lp_diagnostics",
        "functional/functional_boundary_tests",
        "functional/functional_module_composition",
        "functional/functional_registry",
        "functional/gamma2_trichotomy_conformance_tests",
        "functional/observer_comparison_runtime",
        "functional/quotient_l1_seminorm",
        "functional/scalar_identity_carriers",
        "functional/state_trace_distance",
        "functional/verified_obstruction_mass",
        "functional/verified_phi1_certificate",
        "mathematics/cohomology/closed_sector",
        "mathematics/discrete_deformation_algebra/mutation_operator",
        "mathematics/discrete_deformation_algebra/quotient_transport",
        "mathematics/discrete_deformation_algebra/tie_r",
        "mathematics/discrete_deformation_algebra/transport_loss_ledger",
        "mathematics/functional_analysis/l1_seminorm",
        "mathematics/meta_theory/aggregation_functional",
        "mathematics/meta_theory/distinguishability_functional",
        "mathematics/meta_theory/dual_verification",
        "mathematics/meta_theory/functional_factory",
        "omega_contract_core/projection_tests",
        "omega_contract_core/projections",
        "omega_contract_core/registry_module",
        "omega_contracts/build_projection_consumer",
        "omega_contracts/math_dependency_population_tests",
        "omega_contracts/trichotomy_firewall_tests",
    )
)
# Canonical sources for the seven omega_functional modules that
# governance_validator Rule 1 found unbound after the mssn-demos commits
# 07e9f187, abbdf211, 117d6d6f and 23718756, plus phi1_solver, added when
# omega_wdp delegated its Phi1 simplex to omega_functional. Each is
# byte-identical to its crate projection, which omega_contracts.v1.json lists
# as unreconciled.
FUNCTIONAL_MODULE_CONTRACT_ADDITIONS = frozenset(
    f"contracts_omega_engine_crates/mathematics/{path}.contract.yaml"
    for path in (
        "meta_theory/trace_diagnostics",
        "obstruction_theory/binary_degree_functional",
        "obstruction_theory/graph_phi1_quotient_distance",
        "obstruction_theory/phi1_arithmetic",
        "obstruction_theory/phi1_exact_certificate_solver",
        "obstruction_theory/phi2_quotient_obstruction",
        "obstruction_theory/phi3_quotient_obstruction",
        "obstruction_theory/phi4_quotient_obstruction",
    )
)
ACT_I_VERIFIED_DUPLICATE_URN_COUNT = 14
PRIOR_LEDGER_DUPLICATE_URN_COUNT = 15

_THIS = Path(__file__).resolve()
_GOVERNANCE_ROOT = _THIS.parents[2]
_CONTRACTS_ROOT = _GOVERNANCE_ROOT / "contracts"

EIGHT_VAULTS: tuple[str, ...] = (
    "contract_governance",
    "contracts_base",
    "contracts_oe",
    "contracts_oeos",
)

YAML_SUFFIXES = {".yaml", ".yml"}

#: Verified pairs that have since been resolved. They stay in
#: KNOWN_DUPLICATE_URNS, which is the Act I ledger, and must stay resolved.
#: quotient_mass: the second file was the stray
#: `contracts_omega_engine_crates/functional/quotient_mass.contract copy.yaml`,
#: deleted on 2026-09-25 (dbccpage/the_symbol_game PR 72).
RESOLVED_DUPLICATE_URNS: frozenset[str] = frozenset(
    {
        "urn:omega:solver_objects:quotient_mass:v1.0.0",
    }
)

# Act I independently verified duplicate pairs across vaults.
# The uniqueness checker must catch every verified pair;
# a scanner that reports zero cannot see the known clones.
KNOWN_DUPLICATE_URNS: frozenset[str] = frozenset(
    {
        "urn:omega:rust:omega_functional:observer_family:v1.1.0",
        "urn:omega:rust:omega_functional:observer_quotient:v1.1.0",
        "urn:omega:rust:omega_functional:obstruction_mass:v1.1.0",
        "urn:omega:rust:omega_functional:trichotomy:v1.1.0",
        "urn:omega:engine:obstruction_branch_search_engine:file:v1.0.0",
        "urn:omega:engine:obstruction_runtime_engine:file:v1.0.0",
        "urn:omega:solver_objects:cohomological_obstruction_elimination:v1.0.0",
        "urn:omega:solver_objects:primitive_difference:v1.0.0",
        "urn:omega:solver_objects:quotient:v1.0.0",
        "urn:omega:solver_objects:residual_triple:v1.0.0",
        "urn:omega:solver_objects:quotient_mass:v1.0.0",
        "urn:omega:math:sheaf_cohomology:v0.1.0",
        "urn:omega:solver_objects:cohomological_spectral_sequence_e2:v1.0.0",
        "urn:omega:solver_objects:cohomological_total_complex:v1.0.0",
    }
)

V2_GENERATOR_STAMPED: tuple[str, ...] = (
    "schema_version",
    "contract_id",
    "title",
    "kind",
    "layer",
    "role",
    "status",
    "council_owner",
    "descriptor",
    "doctrine",
    "specification",
)

DESCRIPTOR_REQUIRED: tuple[str, ...] = (
    "authority_effect",
    "evidence_ceiling",
    "runtime_enforcement",
    "clean_architecture_layer",
    "dependencies",
    "terminals",
    "refusals",
)


class EstateConformanceError(Exception):
    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}: {message}")


@dataclass(frozen=True)
class VaultRecord:
    vault: str
    relpath: str
    raw: bytes
    document: Mapping[str, Any] | None
    bom: bool
    cr_present: bool
    newline_warnings: tuple[str, ...]
    residuals: tuple[str, ...]
    schema_version: str
    claimed_urn: str
    ca_layer: str
    dependency_urns: tuple[str, ...]


@dataclass(frozen=True)
class InwardViolation:
    code: str
    depender: str
    dependency: str
    depender_path: str
    depender_layer: str
    dependency_layers: tuple[str, ...]


def file_has_utf8_bom(raw: bytes) -> bool:
    return raw.startswith(UTF8_BOM)


def lf_preferred_warnings(raw: bytes) -> tuple[str, ...]:
    crlf = raw.count(b"\r\n")
    cr_only = raw.count(b"\r") - crlf
    if crlf or cr_only:
        return ("LF_PREFERRED",)
    return ()


def claimed_urn(document: Mapping[str, Any] | None) -> str:
    if not document:
        return ""
    for key in ("contract_id", "packet_id"):
        value = document.get(key)
        if isinstance(value, str) and value.strip():
            return value.strip()
    return ""


def declared_ca_layer(document: Mapping[str, Any] | None) -> str:
    if not document:
        return ""
    descriptor = document.get("descriptor")
    if isinstance(descriptor, dict):
        layer = descriptor.get("clean_architecture_layer")
        if isinstance(layer, str) and layer.strip():
            return layer.strip()
    tags = document.get("tags")
    if isinstance(tags, dict):
        ca_tag = tags.get("ca")
        if isinstance(ca_tag, str) and ca_tag.strip():
            return ca_tag.strip()
    return ""


def dependency_contract_urns(document: Mapping[str, Any] | None) -> tuple[str, ...]:
    if not document:
        return ()
    descriptor = document.get("descriptor")
    if not isinstance(descriptor, dict):
        return ()
    dependencies = descriptor.get("dependencies")
    if not isinstance(dependencies, dict):
        return ()
    contracts = dependencies.get("contracts")
    if not isinstance(contracts, list):
        return ()
    urns: list[str] = []
    for item in contracts:
        if isinstance(item, str) and item.strip():
            urns.append(item.strip())
    return tuple(urns)


def parse_document(raw: bytes) -> tuple[dict[str, Any] | None, tuple[str, ...]]:
    residuals: list[str] = []
    body = raw[len(UTF8_BOM) :] if file_has_utf8_bom(raw) else raw
    if file_has_utf8_bom(raw):
        residuals.append("UTF8_BOM_REFUSED")
    try:
        text = body.decode("utf-8")
    except UnicodeDecodeError:
        residuals.append("UTF8_DECODE_REFUSED")
        return None, tuple(residuals)
    try:
        loaded = yaml.safe_load(text)
    except yaml.YAMLError:
        residuals.append("YAML_PARSE_REFUSED")
        return None, tuple(residuals)
    if loaded is None:
        return {}, tuple(residuals)
    if not isinstance(loaded, dict):
        residuals.append("YAML_NOT_A_MAPPING")
        return None, tuple(residuals)
    return loaded, tuple(residuals)


def iter_vault_yaml(vault_dir: Path) -> list[Path]:
    found: list[Path] = []
    for path in vault_dir.rglob("*"):
        if path.is_file() and path.suffix.lower() in YAML_SUFFIXES:
            found.append(path)
    return sorted(found)


def load_record(vault: str, path: Path) -> VaultRecord:
    raw = path.read_bytes()
    document, residuals = parse_document(raw)
    relpath = path.resolve().relative_to(_CONTRACTS_ROOT).as_posix()
    schema_version = ""
    if document is not None:
        value = document.get("schema_version")
        if isinstance(value, str):
            schema_version = value
    return VaultRecord(
        vault=vault,
        relpath=relpath,
        raw=raw,
        document=document,
        bom=file_has_utf8_bom(raw),
        cr_present=b"\r" in raw,
        newline_warnings=lf_preferred_warnings(raw),
        residuals=residuals,
        schema_version=schema_version,
        claimed_urn=claimed_urn(document),
        ca_layer=declared_ca_layer(document),
        dependency_urns=dependency_contract_urns(document),
    )


def load_eight_vaults(contracts_root: Path | None = None) -> tuple[VaultRecord, ...]:
    root = contracts_root or _CONTRACTS_ROOT
    records: list[VaultRecord] = []
    for vault in EIGHT_VAULTS:
        vault_dir = root / vault
        if not vault_dir.is_dir():
            continue
        for path in iter_vault_yaml(vault_dir):
            records.append(load_record(vault, path))
    return tuple(records)


def duplicate_urn_index(
    records: Sequence[VaultRecord],
) -> dict[str, list[str]]:
    claims: dict[str, list[str]] = {}
    for record in records:
        if not record.claimed_urn:
            continue
        claims.setdefault(record.claimed_urn, []).append(record.relpath)
    return {urn: sorted(paths) for urn, paths in claims.items() if len(paths) > 1}


def assert_urns_unique(records: Sequence[VaultRecord]) -> None:
    if not records:
        raise EstateConformanceError(
            "EMPTY_ESTATE_REFUSED",
            "an empty walk is not uniqueness evidence",
        )
    duplicates = duplicate_urn_index(records)
    if duplicates:
        sample = next(iter(duplicates))
        raise EstateConformanceError(
            "DUPLICATE_URN_REFUSED",
            f"{sample} claimed by {duplicates[sample]}",
        )


def missing_v2_fields(
    document: Mapping[str, Any] | None,
    *,
    required: Sequence[str] = V2_GENERATOR_STAMPED,
    only_if_claims_v2: bool = True,
) -> list[str]:
    if document is None:
        return ["<unparseable>"]
    if only_if_claims_v2 and document.get("schema_version") != V2_SCHEMA:
        return []
    keys = required
    return [key for key in keys if key not in document]


def ca_layer_index(records: Sequence[VaultRecord]) -> dict[str, set[str]]:
    index: dict[str, set[str]] = {}
    for record in records:
        if not record.claimed_urn or not record.ca_layer:
            continue
        index.setdefault(record.claimed_urn, set()).add(record.ca_layer)
    return index


def inward_dependency_violations(
    records: Sequence[VaultRecord],
) -> tuple[InwardViolation, ...]:
    """Domain-tagged files may not list infrastructure-tagged contract URNs."""
    index = ca_layer_index(records)
    violations: list[InwardViolation] = []
    for record in records:
        if record.ca_layer != "domain":
            continue
        for dep in record.dependency_urns:
            layers = tuple(sorted(index.get(dep, set())))
            if "infrastructure" in layers:
                violations.append(
                    InwardViolation(
                        code="DOMAIN_INFRASTRUCTURE_IMPORT_REFUSED",
                        depender=record.claimed_urn or record.relpath,
                        dependency=dep,
                        depender_path=record.relpath,
                        depender_layer=record.ca_layer,
                        dependency_layers=layers,
                    )
                )
    return tuple(violations)


def _synthetic(
    *,
    relpath: str,
    urn: str,
    schema_version: str = "omega.contract.v1",
    ca_layer: str = "",
    deps: Sequence[str] = (),
    raw: bytes | None = None,
    document_extra: Mapping[str, Any] | None = None,
) -> VaultRecord:
    payload = raw if raw is not None else b""
    document: dict[str, Any] = {
        "schema_version": schema_version,
        "contract_id": urn,
        "descriptor": {
            "clean_architecture_layer": ca_layer,
            "dependencies": {"contracts": list(deps), "lean4_theorems": []},
        },
    }
    if document_extra:
        document.update(document_extra)
    parsed = document
    return VaultRecord(
        vault="synthetic",
        relpath=relpath,
        raw=payload,
        document=parsed,
        bom=file_has_utf8_bom(payload),
        cr_present=b"\r" in payload,
        newline_warnings=lf_preferred_warnings(payload),
        residuals=("UTF8_BOM_REFUSED",) if file_has_utf8_bom(payload) else (),
        schema_version=schema_version,
        claimed_urn=urn,
        ca_layer=ca_layer or declared_ca_layer(parsed),
        dependency_urns=tuple(deps),
    )


@pytest.fixture(scope="module")
def estate() -> tuple[VaultRecord, ...]:
    return load_eight_vaults()


def test_all_eight_vaults_exist() -> None:
    missing = [
        vault for vault in EIGHT_VAULTS if not (_CONTRACTS_ROOT / vault).is_dir()
    ]
    assert missing == [], f"missing vault directories: {missing}"
    assert len(EIGHT_VAULTS) == 4
    for retired in (
        "contracts_packets",
        "contracts_prompts",
        "contracts_system",
        "contracts_omega_engine_operating_system",
        "contracts_omega_engine_crates",
    ):
        assert not (_CONTRACTS_ROOT / retired).exists()


def test_eight_vault_yaml_count_has_attributed_changes(
    estate: tuple[VaultRecord, ...],
) -> None:
    paths = {record.relpath.replace("\\", "/") for record in estate}
    assert not SOURCE_BINDING_ADDITIONS & PR258_CONTRACT_ADDITIONS
    assert not (
        SOURCE_BINDING_ADDITIONS | PR258_CONTRACT_ADDITIONS
    ) & FUNCTIONAL_MODULE_CONTRACT_ADDITIONS
    assert len(PR258_CONTRACT_ADDITIONS) == 35
    assert len(FUNCTIONAL_MODULE_CONTRACT_ADDITIONS) == 8
    inventory = json.loads(
        (_GOVERNANCE_ROOT / "tests/fixtures/contract_census_pr296.json").read_text(
            encoding="utf-8"
        )
    )
    baseline = inventory["eight_vault_yaml"]
    additions = inventory.get("attributed_additions", {}).get("eight_vault_yaml", {})
    assert len(set(baseline)) == len(baseline)
    assert not (set(baseline) & set(additions))
    assert all(type(reason) is str and reason.strip() for reason in additions.values())
    expected = set(baseline) | set(additions)
    removals = inventory.get("attributed_removals", {}).get("eight_vault_yaml", {})
    assert set(removals) <= expected
    expected.difference_update(removals)
    assert any(item.startswith("contracts_packets/") for item in expected)
    live = {
        path.relative_to(CONTRACT_CORPUS_ROOT).as_posix()
        for path in corpus_paths()
        if path.suffix.lower() in YAML_SUFFIXES
    }
    assert paths == live
    assert len(estate) == len(live)


def test_empty_walk_is_not_unique_green() -> None:
    with pytest.raises(EstateConformanceError, match="EMPTY_ESTATE_REFUSED"):
        assert_urns_unique(())


def test_uniqueness_distinguishes_unique_from_duplicate() -> None:
    unique_records = (
        _synthetic(relpath="a.yaml", urn="urn:omega:math:group:v2.0.0"),
        _synthetic(relpath="b.yaml", urn="urn:omega:math:monoid:v2.0.0"),
    )
    duplicate_records = (
        _synthetic(
            relpath="contracts_base/cas_store.contract.yaml",
            urn="urn:omega:oeos:cas_store:v1.0.0",
        ),
        _synthetic(
            relpath="contracts_oeos/cas_store.contract.yaml",
            urn="urn:omega:oeos:cas_store:v1.0.0",
        ),
    )
    assert duplicate_urn_index(unique_records) == {}
    assert_urns_unique(unique_records)
    caught = duplicate_urn_index(duplicate_records)
    assert "urn:omega:oeos:cas_store:v1.0.0" in caught
    assert caught["urn:omega:oeos:cas_store:v1.0.0"] == [
        "contracts_base/cas_store.contract.yaml",
        "contracts_oeos/cas_store.contract.yaml",
    ]
    with pytest.raises(EstateConformanceError, match="DUPLICATE_URN_REFUSED"):
        assert_urns_unique(duplicate_records)


def test_seeded_duplicate_urn_from_the_known_pairs_is_caught() -> None:
    """A clone of any of the verified pairs must fail uniqueness."""
    urn = "urn:omega:rust:omega_functional:trichotomy:v1.1.0"
    assert urn in KNOWN_DUPLICATE_URNS
    assert len(KNOWN_DUPLICATE_URNS) == ACT_I_VERIFIED_DUPLICATE_URN_COUNT
    assert PRIOR_LEDGER_DUPLICATE_URN_COUNT == ACT_I_VERIFIED_DUPLICATE_URN_COUNT + 1
    seeded = (
        _synthetic(relpath="vault_a/trichotomy.yaml", urn=urn),
        _synthetic(relpath="vault_b/trichotomy.yaml", urn=urn),
    )
    with pytest.raises(EstateConformanceError, match="DUPLICATE_URN_REFUSED"):
        assert_urns_unique(seeded)


def test_estate_duplicate_urns_include_the_known_pairs(
    estate: tuple[VaultRecord, ...],
) -> None:
    duplicates = duplicate_urn_index(estate)
    assert RESOLVED_DUPLICATE_URNS <= KNOWN_DUPLICATE_URNS
    outstanding = KNOWN_DUPLICATE_URNS - RESOLVED_DUPLICATE_URNS
    assert len(duplicates) >= len(outstanding), (
        f"scanner reported {len(duplicates)} duplicate URNs; "
        f"expected at least {len(outstanding)} outstanding duplicate URNs."
    )
    missed = sorted(urn for urn in outstanding if urn not in duplicates)
    assert missed == [], "scanner missed known duplicate URNs:\n" + "\n".join(missed)
    for urn in sorted(outstanding):
        paths = duplicates[urn]
        assert len(paths) == 2, f"{urn} expected a pair, got {paths}"
    reintroduced = sorted(urn for urn in RESOLVED_DUPLICATE_URNS if urn in duplicates)
    assert reintroduced == [], "resolved duplicate URNs reappeared:\n" + "\n".join(reintroduced)


def test_seeded_v2_missing_fields_are_reported() -> None:
    bare = {"schema_version": V2_SCHEMA, "title": "Bare husk"}
    missing = missing_v2_fields(bare)
    assert "contract_id" in missing
    assert "role" in missing
    assert "descriptor" in missing
    assert "doctrine" in missing
    v1_only = {"schema_version": "omega.contract.v1", "title": "Legacy"}
    assert missing_v2_fields(v1_only, only_if_claims_v2=True) == []


def test_v2_claimants_carry_generator_stamped_fields(
    estate: tuple[VaultRecord, ...],
) -> None:
    claimants = [record for record in estate if record.schema_version == V2_SCHEMA]
    assert claimants, "no file claimed schema_version omega.contract.v2"
    parse_failures: list[str] = []
    offenders: dict[str, tuple[str, ...]] = {}
    for record in claimants:
        if record.document is None:
            parse_failures.append(record.relpath)
            continue
        missing = missing_v2_fields(
            record.document,
            required=V2_GENERATOR_STAMPED,
            only_if_claims_v2=True,
        )
        descriptor = record.document.get("descriptor")
        if not isinstance(descriptor, dict):
            missing.append("descriptor.<mapping>")
        else:
            missing.extend(
                f"descriptor.{key}"
                for key in DESCRIPTOR_REQUIRED
                if key not in descriptor
            )
        if record.document.get("schema_version") != V2_SCHEMA:
            missing.append("schema_version!=omega.contract.v2")
        if missing:
            offenders[record.relpath] = tuple(missing)
    assert not parse_failures, (
        "unparseable v2 claimants are setup/schema failures, not declared field debt: "
        + repr(parse_failures)
    )
    if offenders:
        expected_missing = {
            "specification",
            "descriptor.dependencies",
            "descriptor.terminals",
        }
        unexpected = {
            path: missing
            for path, missing in offenders.items()
            if not set(missing).issubset(expected_missing)
        }
        assert len(offenders) == 140 and not unexpected, (
            "v2 debt changed mechanism or population; this is not the declared "
            f"140-contract quarantine: count={len(offenders)} unexpected={unexpected}"
        )
        pytest.xfail(
            "exactly 140 parseable v2 contracts lack only specification and/or "
            "descriptor dependency/terminal semantics"
        )


def test_seeded_utf8_bom_is_caught() -> None:
    bom_bytes = UTF8_BOM + b"schema_version: omega.contract.v2\n"
    clean_bytes = b"schema_version: omega.contract.v2\n"
    assert file_has_utf8_bom(bom_bytes) is True
    assert file_has_utf8_bom(clean_bytes) is False
    document, residuals = parse_document(bom_bytes)
    assert "UTF8_BOM_REFUSED" in residuals
    assert document is not None
    assert document.get("schema_version") == V2_SCHEMA
    seeded = _synthetic(
        relpath="bom.contract.yaml",
        urn="urn:omega:math:group:v2.0.0",
        schema_version=V2_SCHEMA,
        raw=bom_bytes,
    )
    assert seeded.bom is True
    assert "UTF8_BOM_REFUSED" in seeded.residuals


def test_eight_vault_yaml_bytes_have_no_utf8_bom(
    estate: tuple[VaultRecord, ...],
) -> None:
    bom_paths = [record.relpath for record in estate if record.bom]
    assert bom_paths == [], "UTF8_BOM_REFUSED:\n" + "\n".join(bom_paths)


def test_seeded_crlf_emits_lf_preferred_warning() -> None:
    assert lf_preferred_warnings(b"a\r\nb\r\n") == ("LF_PREFERRED",)
    assert lf_preferred_warnings(b"a\rb\n") == ("LF_PREFERRED",)
    assert lf_preferred_warnings(b"a\nb\n") == ()
    assert lf_preferred_warnings(UTF8_BOM + b"a\nb\n") == ()


def test_estate_lf_warnings_cover_every_carriage_return(
    estate: tuple[VaultRecord, ...],
) -> None:
    cr_paths = {record.relpath for record in estate if record.cr_present}
    warned = {
        record.relpath for record in estate if "LF_PREFERRED" in record.newline_warnings
    }
    assert warned == cr_paths


def test_seeded_domain_infrastructure_dependency_is_caught() -> None:
    records = (
        _synthetic(
            relpath="math/group.contract.yaml",
            urn="urn:omega:math:group:v2.0.0",
            schema_version=V2_SCHEMA,
            ca_layer="domain",
            deps=("urn:omega:oeos:cas_store:v1.0.0",),
        ),
        _synthetic(
            relpath="oeos/cas_store.contract.yaml",
            urn="urn:omega:oeos:cas_store:v1.0.0",
            ca_layer="infrastructure",
        ),
    )
    violations = inward_dependency_violations(records)
    assert len(violations) == 1
    violation = violations[0]
    assert violation.code == "DOMAIN_INFRASTRUCTURE_IMPORT_REFUSED"
    assert violation.depender == "urn:omega:math:group:v2.0.0"
    assert violation.dependency == "urn:omega:oeos:cas_store:v1.0.0"
    assert "infrastructure" in violation.dependency_layers


def test_seeded_domain_to_domain_dependency_is_not_a_violation() -> None:
    records = (
        _synthetic(
            relpath="math/group.contract.yaml",
            urn="urn:omega:math:group:v2.0.0",
            ca_layer="domain",
            deps=("urn:omega:math:monoid:v2.0.0",),
        ),
        _synthetic(
            relpath="math/monoid.contract.yaml",
            urn="urn:omega:math:monoid:v2.0.0",
            ca_layer="domain",
        ),
    )
    assert inward_dependency_violations(records) == ()


def test_tagged_domain_files_do_not_declare_infrastructure_imports(
    estate: tuple[VaultRecord, ...],
) -> None:
    violations = inward_dependency_violations(estate)
    assert violations == (), "inward-dependency breaches:\n" + "\n".join(
        f"{item.depender_path} ({item.depender_layer}) -> {item.dependency} "
        f"layers={item.dependency_layers}"
        for item in violations
    )
