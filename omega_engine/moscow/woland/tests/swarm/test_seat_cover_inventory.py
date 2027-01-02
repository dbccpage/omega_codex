"""Public, offline W01 seat-cover inventory contracts."""

import json
import subprocess
from itertools import product
from pathlib import Path
from zipfile import ZipFile

import pytest

ROOT = Path(__file__).resolve().parents[3]
CORRESPONDENCE = ROOT / "omega_engine_woland/documentation/seat_cover_correspondence.md"
SCOPE_PATH = ROOT / "omega_engine_woland/documentation/swarm_rc_scope.json"
PROPOSAL = "dag/derivations/integration/woland_seat_cover_2026-11-16/PROPOSAL.md"
LEAN = "lean4/WitnessedDifference/SeatCoverGluing.lean"
RUST = "code/rust/src/checks/checks_g09/tests/test_woland_seat_cover_proposal.rs"
CODEX_REV = "447152ae177badf34cf890346231051eee4df7b0"
PRIMARY_BLOBS = {
    PROPOSAL: "cac4612474523db0d3aad6c3566d7494fd768250",
    LEAN: "4d8d6b9100d1e67a13331d2f82de1445f5be0a20",
    RUST: "bc779bb1f2b9dbcbea9dfcd68b56a446036c9d5d",
    "lean4/WitnessedDifference/ComponentReports.lean": "27eacfa7c034e2130427985bdfddab6c128ac377",
    "lean4/WitnessedDifference/F2WitnessTrichotomy.lean": "3fc8db56738833ee72230194e889385be7770bbb",
}


def _git(root, *args):
    result = subprocess.run(
        ["git", "-C", str(root), *args], check=True, capture_output=True, text=True,
        timeout=30, encoding="utf-8",
    )
    return result.stdout.strip()


def _frozen_checkout(upstream, *, changed=None):
    """Rebuild just the five public source blobs. Git assigns this fixture its own commit."""
    _git(upstream, "init", "--quiet", "--object-format=sha1")
    fixture = Path(__file__).parent / "fixtures/seat_cover_sources.zip"
    with ZipFile(fixture) as archive:
        assert {info.filename for info in archive.infolist() if not info.is_dir()} == set(PRIMARY_BLOBS)
        for name in PRIMARY_BLOBS:
            data = archive.read(name)
            dest = upstream / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data + (b"\n// Changed fixture source\n" if name == changed else b""))
    _git(upstream, "-c", "core.autocrlf=false", "add", "--", *PRIMARY_BLOBS)
    _git(upstream, "-c", "user.name=W01 fixture", "-c", "user.email=fixture@example.invalid",
         "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "Seed offline W01 fixture")
    return _git(upstream, "rev-parse", "HEAD")


@pytest.fixture(scope="session")
def seat_cover_inputs(tmp_path_factory):
    upstream = tmp_path_factory.mktemp("seat-cover-upstream")
    revision = _frozen_checkout(upstream)
    doc = CORRESPONDENCE.read_text(encoding="utf-8").replace(CODEX_REV, revision)
    for name, original in PRIMARY_BLOBS.items():
        assert _git(upstream, "rev-parse", f"HEAD:{name}") == original
    frozen = tmp_path_factory.mktemp("seat-cover-map") / "correspondence.md"
    frozen.write_bytes(doc.encode("utf-8"))
    return upstream, frozen


def _changed(tmp_path, seat_cover_inputs, before, after):
    text = seat_cover_inputs[1].read_text(encoding="utf-8")
    assert text.count(before) == 1, before
    altered = tmp_path / "changed-correspondence.md"
    altered.write_bytes(text.replace(before, after).encode("utf-8"))
    return altered


def _refused(run_inventory_cli, tmp_path, inputs, old, new, reason):
    changed = _changed(tmp_path, inputs, old, new)
    status, receipt = run_inventory_cli(codex_root=inputs[0], correspondence=changed)
    assert status != 0, receipt
    assert receipt["status"] == "REFUSED", receipt
    assert receipt["reason"] == reason, receipt


def test_upstream_wsc_inventory_pins_resolve_with_expected_status(run_inventory_cli, seat_cover_inputs):
    upstream, document = seat_cover_inputs
    status, receipt = run_inventory_cli(codex_root=upstream, correspondence=document)
    assert status == 0, receipt
    checked = receipt["correspondence"]
    assert checked["upstream_revision"] == _git(upstream, "rev-parse", "HEAD")
    assert checked["source_blobs"] == {
        name: _git(upstream, "rev-parse", f"HEAD:{name}") for name in PRIMARY_BLOBS
    }
    assert set(checked["claims"]) == {f"WSC-{n:02d}" for n in range(1, 19)}
    assert set(checked["gaps"]) == {f"G{n}" for n in range(1, 11)}
    assert checked["claims"]["WSC-10"] == "proved theorem"
    assert checked["claims"]["WSC-11"] == "conjecture"
    assert checked["parser_status"] == "seat parser"


def test_upstream_wsc_inventory_open_converse_is_rejected(run_inventory_cli, seat_cover_inputs, tmp_path):
    _refused(run_inventory_cli, tmp_path, seat_cover_inputs, "| conjecture | paper argument above",
             "| proved theorem | paper argument above", "CLAIM_GRADE_MISMATCH:WSC-11")


def test_inventory_rejects_reversed_wsc10(run_inventory_cli, seat_cover_inputs, tmp_path):
    _refused(run_inventory_cli, tmp_path, seat_cover_inputs,
             "seats cannot glue when the instance has a separator",
             "seats that cannot glue imply the instance has a separator", "WSC10_DIRECTION")


def test_inventory_rejects_wsc10_missing_edge_coverage(run_inventory_cli, seat_cover_inputs, tmp_path):
    _refused(run_inventory_cli, tmp_path, seat_cover_inputs, "Edge-covering, locally valid seats",
             "Locally valid seats", "WSC10_EDGE_COVERAGE")


def test_inventory_rejects_wsc10_missing_local_validity(run_inventory_cli, seat_cover_inputs, tmp_path):
    _refused(run_inventory_cli, tmp_path, seat_cover_inputs, "Edge-covering, locally valid seats",
             "Edge-covering seats", "WSC10_LOCAL_VALIDITY")


def test_inventory_bounds_connected_converse(run_inventory_cli, seat_cover_inputs, tmp_path):
    _refused(run_inventory_cli, tmp_path, seat_cover_inputs,
             "three seats on three points over the path and triangle instances",
             "all finite covers over all instances", "WSC11_FINITE_SCOPE")


def _independent_join(ac_rule):
    equal = {("0", "0"), ("1", "1")}
    edges = equal if ac_rule == "equal" else {("0", "1"), ("1", "0")}
    result = {a + b + c for a, b in equal for d, c in equal if b == d and (a, c) in edges}
    return sorted(result)


def test_seat_cover_correspondence_enumerates_both_joins(run_inventory_cli, seat_cover_inputs):
    upstream, doc = seat_cover_inputs
    status, receipt = run_inventory_cli(codex_root=upstream, correspondence=doc)
    assert status == 0, receipt
    cases = receipt["correspondence"]["fixtures"]
    for case, rule in [("equality", "equal"), ("twist", "different")]:
        actual = cases[case]
        assert actual["assignments_checked"] == 8
        assert actual["sections"] == _independent_join(rule)
        assert actual["overlaps"] == {"A": [0, 1], "B": [0, 1], "C": [0, 1]}
    assert cases["equality"]["rejected_witness"] == {"bits": "001", "failed_pairs": ["BC", "AC"]}


def test_seat_cover_correspondence_seat_conflict_does_not_obstruct_instance(
    run_inventory_cli, seat_cover_inputs, tmp_path
):
    root, document = seat_cover_inputs
    status, receipt = run_inventory_cli(codex_root=root, correspondence=document)
    assert status == 0, receipt
    actual = receipt["correspondence"]["fixtures"]["solvable_path"]
    assert actual["sections"] == ["000", "111"]
    assert actual["seat_finding"] == "SEATS_DISAGREE"
    assert actual["seat_gauge_glues"] is False
    _refused(run_inventory_cli, tmp_path, seat_cover_inputs, "| SEATS_DISAGREE |",
             "| INSTANCE_OBSTRUCTED |", "SEAT_FINDING_MISMATCH:solvable_path")


def test_inventory_refuses_missing_implementation_symbol(run_inventory_cli, seat_cover_inputs, tmp_path):
    _refused(run_inventory_cli, tmp_path, seat_cover_inputs, "| FunctionCover |",
             "| MissingFunctionCover |", "IMPLEMENTATION_SYMBOL_MISSING:function_cover")


def test_upstream_wsc_inventory_decision_vectors():
    from omega_engine_woland.tools.seat_cover_correspondence import checked_claims

    row = ["Edge-covering, locally valid seats cannot glue when the instance has a separator", "proved theorem", "formal"]
    assert checked_claims({"WSC-10": row}, {"WSC-10": row}) == {"WSC-10": "proved theorem"}
    with pytest.raises(ValueError, match="^WSC10_LOCAL_VALIDITY$"):
        checked_claims({"WSC-10": [row[0].replace(", locally valid", ""), *row[1:]]}, {"WSC-10": row})


def test_seat_cover_correspondence_decision_vectors():
    from omega_engine_woland.tools.seat_cover_correspondence import evaluate_case

    result = evaluate_case("solvable_path", ["equal", "equal", "free"], ["00", "00", "01"], "-")
    assert result["seat_gauge_glues"] is False
    assert result["sections"] == [
        "".join(bits) for bits in product("01", repeat=3) if bits[0] == bits[1] == bits[2]
    ]


def test_inventory_rejects_an_edited_source_even_when_the_map_repins_it(tmp_path):
    from omega_engine_woland.tools.seat_cover_correspondence import verify_correspondence

    root = tmp_path / "edited-source"
    root.mkdir()
    revision = _frozen_checkout(root, changed=RUST)
    changed_oid = _git(root, "rev-parse", f"HEAD:{RUST}")
    assert changed_oid != PRIMARY_BLOBS[RUST]
    text = CORRESPONDENCE.read_text(encoding="utf-8")
    altered = tmp_path / "repinned.md"
    altered.write_bytes(text.replace(CODEX_REV, revision).replace(PRIMARY_BLOBS[RUST], changed_oid).encode("utf-8"))
    with pytest.raises(ValueError) as error:
        verify_correspondence(ROOT, root, altered)
    assert str(error.value) == f"UNTRUSTED_SOURCE_BLOB:{RUST}"


def test_inventory_cli_replays_pinned_map(run_inventory_cli, seat_cover_inputs, tmp_path):
    """Verify the complete inventory and a missing relay binding through the operator CLI."""
    import json
    import os

    codex_root, document = seat_cover_inputs
    release_root = os.environ.get("WOLAND_W01_CODEX_ROOT")
    if release_root:
        codex_root, document = Path(release_root), CORRESPONDENCE
    status, result = run_inventory_cli(codex_root=codex_root, correspondence=document)
    assert (status, result["status"], result["authority_effect"]) == (0, "PASS", "None")
    math = result["correspondence"]
    scope = result["scope"]
    assert scope["anomalon_revision"] == math["anomalon_revision"] == "47ea67f90983dbe590c0fbea7325b1f17f17f9e6"
    assert math["source_revision_matches_release"] is bool(release_root)
    assert math["reviewed_upstream_revision"] == CODEX_REV
    assert math["claims"]["WSC-11"] == "conjecture"
    assert math["fixtures"]["equality"]["sections"] == ["000", "111"]
    assert math["fixtures"]["twist"]["sections"] == []
    assert math["fixtures"]["solvable_path"]["seat_finding"] == "SEATS_DISAGREE"
    assert scope["interface_grades"]["native_v4_triangle"] == "pending_wiring"
    assert scope["release_gates"] == [f"RC-{i:02d}" for i in range(1, 18)]

    manifest = json.loads((ROOT / "omega_engine_woland/documentation/swarm_rc_scope.json").read_bytes())
    del manifest["routes"]["relay.verify_pfp_post"]
    missing = tmp_path / "missing-relay.json"
    missing.write_text(json.dumps(manifest), encoding="utf-8")
    status, result = run_inventory_cli(codex_root=codex_root, correspondence=document, scope=missing)
    assert status == 1
    assert result == {
        "status": "REFUSED", "authority_effect": "None",
        "reason": "SCOPE_ROUTE_SET_MISMATCH: missing=relay.verify_pfp_post extra=",
    }


def test_inventory_cli_refuses_scope_and_math_from_different_commits(
    run_inventory_cli, seat_cover_inputs, tmp_path
):
    codex_root, document = seat_cover_inputs
    newer = "47ea67f90983dbe590c0fbea7325b1f17f17f9e6"
    older = "57bfc3f7c54793a047aa0a1f3e2816c0adc493ce"
    assert _git(ROOT, "rev-parse", newer + "^{tree}") == _git(ROOT, "rev-parse", older + "^{tree}")
    mixed = tmp_path / "other-commit.md"
    mixed.write_text(document.read_text(encoding="utf-8").replace(newer, older), encoding="utf-8")
    status, result = run_inventory_cli(codex_root=codex_root, correspondence=mixed)
    assert status == 1
    assert result == {
        "status": "REFUSED", "authority_effect": "None",
        "reason": "scope and correspondence refer to different Anomalon revisions",
    }


def _changed_scope(tmp_path, edit):
    supplied = json.loads(SCOPE_PATH.read_text(encoding="utf-8"))
    edit(supplied)
    changed = tmp_path / "scope.json"
    changed.write_text(json.dumps(supplied), encoding="utf-8")
    return changed


def test_rc_scope_inventory_all_reachable_edges_have_owners(run_inventory_cli, seat_cover_inputs):
    codex, correspondence = seat_cover_inputs
    status, receipt = run_inventory_cli(codex_root=codex, correspondence=correspondence)
    assert status == 0, receipt
    assert receipt["status"] == "PASS"
    scoped = receipt["scope"]
    assert scoped["profile"] == "woland.research"
    assert scoped["observed_routes"]["spine.PROMPT_GENEALOGY"] == "PromptCivGenealogyAdapter"
    assert scoped["observed_routes"]["host.recheck"] == "admitted_recheck"
    assert scoped["observed_routes"]["host.ddc_complete"] == "complete_ddc_program"
    assert scoped["observed_routes"]["relay.verify_pfp_post"] == "verify_pfp_post_with_schema(body, None)"
    assert scoped["interface_grades"]["native_v4_triangle"] == "pending_wiring"
    assert scoped["interface_grades"]["retained_v3_triangle"] == "off_main_reference"
    assert scoped["interface_evidence_revisions"]["host_verdict"] == "989e1e9d6314017f56c186859ada6685b6b627f4"
    assert scoped["interface_evidence_revisions"]["native_v4_triangle"] is None
    assert scoped["route_writers"]["spine.PROMPT_GENEALOGY"] == "PCIV"
    assert scoped["route_writers"]["relay.verify_pfp_post"] == "PFP"
    assert set(scoped["route_writers"]) == set(scoped["observed_routes"])
    assert scoped["release_gates"] == [f"RC-{number:02d}" for number in range(1, 18)]


def _scope_refusal(run_inventory_cli, seat_cover_inputs, changed, reason):
    codex, correspondence = seat_cover_inputs
    status, receipt = run_inventory_cli(codex_root=codex, correspondence=correspondence, scope=changed)
    assert status == 1, receipt
    assert receipt["status"] == "REFUSED", receipt
    assert receipt["reason"] == reason


def test_rc_scope_inventory_unbound_reachable_route_fails(run_inventory_cli, seat_cover_inputs, tmp_path):
    route = "relay.verify_pfp_post"
    changed = _changed_scope(tmp_path, lambda scope: scope["routes"].pop(route))
    _scope_refusal(run_inventory_cli, seat_cover_inputs, changed,
                   "SCOPE_ROUTE_SET_MISMATCH: missing=relay.verify_pfp_post extra=")


def test_inventory_refuses_unqualified_adapter_promotion(run_inventory_cli, seat_cover_inputs, tmp_path):
    def promote(scope):
        scope["interfaces"]["native_v4_triangle"]["grade"] = "checked_host_behavior"

    changed = _changed_scope(tmp_path, promote)
    _scope_refusal(run_inventory_cli, seat_cover_inputs, changed,
                   "SCOPE_EVIDENCE_GRADE: native_v4_triangle requires pending_wiring")


@pytest.mark.parametrize(("interface", "routes"), [
    ("eis", ["spine.PROMPT_GENEALOGY"]),
    ("native_v4_triangle", ["host.recheck"]),
    ("eis", ["spine.IMMUNE_ANTIBODIES", "spine.IMMUNE_ANTIBODIES"]),
    ("eis", [{"edge": "spine.IMMUNE_ANTIBODIES"}]),
])
def test_inventory_refuses_misattributed_scope_route(run_inventory_cli, seat_cover_inputs, tmp_path, interface, routes):
    changed = _changed_scope(tmp_path, lambda scope: scope["interfaces"][interface].update(routes=routes))
    _scope_refusal(run_inventory_cli, seat_cover_inputs, changed, f"SCOPE_INTERFACE_ROUTES: {interface}")


@pytest.mark.parametrize(("update", "issue"), [
    (lambda scope: scope["routes"]["spine.IMMUNE_ANTIBODIES"].update(writer=""), "SCOPE_ROUTE_WRITER"),
    (lambda scope: scope["routes"]["host.recheck"].update(target="execute_native_gates"), "SCOPE_ROUTE_TARGET"),
    (lambda scope: scope["interfaces"]["native_v4_triangle"].update(rc_enabled=True), "SCOPE_RC_UNQUALIFIED"),
    (lambda scope: scope["interfaces"]["eis"].update(evidence_revision=None), "SCOPE_EVIDENCE_REVISION"),
    (lambda scope: scope["release_gates"].remove("RC-17"), "SCOPE_RELEASE_GATE_SET_MISMATCH"),
])
def test_rc_scope_inventory_decision_vectors(tmp_path, update, issue):
    from omega_engine_woland.tools.seat_cover_scope import verify_scope

    changed = _changed_scope(tmp_path, update)
    with pytest.raises(ValueError, match="^" + issue):
        verify_scope(ROOT, changed)


def test_scope_inventory_distinguishes_host_relay_and_native_client(run_inventory_cli, seat_cover_inputs):
    codex, correspondence = seat_cover_inputs
    status, receipt = run_inventory_cli(codex_root=codex, correspondence=correspondence)
    assert status == 0, receipt
    routes = receipt["scope"]["observed_routes"]
    assert routes["relay.provider_http"] == "omega_woland::providers::transport::relay"
    assert routes["relay.provider_http_schema"] == 'payload.get("pfp_answer_schema")'
    assert routes["relay.provider_http_check"] == "verify_pfp_post_custody_with_route(bytes, answer_schema, routed)"
    assert routes["relay.post_with_status"] == "verified_body(body)"
    assert routes["relay.verify_pfp_post"] == "verify_pfp_post_with_schema(body, None)"


def test_scope_inventory_refuses_collapsed_rust_sends(run_inventory_cli, seat_cover_inputs, tmp_path):
    def substitute_direct_client(scope):
        scope["routes"]["relay.provider_http_check"]["target"] = "verify_pfp_post_with_schema(body, None)"

    changed = _changed_scope(tmp_path, substitute_direct_client)
    _scope_refusal(run_inventory_cli, seat_cover_inputs, changed, "SCOPE_ROUTE_TARGET: relay.provider_http_check")



@pytest.mark.parametrize(("table", "old", "new"), [
    ("Revisions", "| Estate | Commit |", "| Commit | Estate |"),
    ("Source objects", "| Path in omega_codex | Git blob |", "| Git blob | Path in omega_codex |"),
    ("Claims", "| Id | Upstream statement |", "| Upstream statement | Id |"),
    ("Gaps", "| Id | Upstream gap |", "| Upstream gap | Id |"),
    ("Runtime bindings", "| Source path | Declaration |", "| Declaration | Source path |"),
    ("Finite controls", "| AB | BC | AC |", "| AC | BC | AB |"),
])
def test_inventory_refuses_reordered_table_terms(run_inventory_cli, tmp_path, seat_cover_inputs, table, old, new):
    _refused(run_inventory_cli, tmp_path, seat_cover_inputs, old, new, f"TABLE_SCHEMA_MISMATCH:{table}")



@pytest.mark.parametrize("replacement", ["erase_requirement", "borrow_v3"])
def test_scope_inventory_refuses_changed_evidence_obligation(run_inventory_cli, seat_cover_inputs, tmp_path, replacement):
    def change_obligation(scope):
        rows = scope["interfaces"]
        substitute = (
            "No native triangle check is required."
            if replacement == "erase_requirement"
            else rows["retained_v3_triangle"]["obligation"]
        )
        rows["native_v4_triangle"]["obligation"] = substitute

    changed = _changed_scope(tmp_path, change_obligation)
    _scope_refusal(run_inventory_cli, seat_cover_inputs, changed, "SCOPE_INTERFACE_OBLIGATION: native_v4_triangle")


def test_scope_inventory_binds_verified_obligations_to_receipt(run_inventory_cli, seat_cover_inputs):
    import hashlib

    codex, correspondence = seat_cover_inputs
    status, receipt = run_inventory_cli(codex_root=codex, correspondence=correspondence)
    assert status == 0, receipt
    expected_v4 = (
        "The selected native-v4 triangle requires linked host and native receipts for the same case. "
        "Source inventory alone supplies no execution receipt."
    )
    digests = receipt["scope"]["interface_obligation_sha256"]
    assert digests["native_v4_triangle"] == hashlib.sha256(expected_v4.encode("utf-8")).hexdigest()
    assert set(digests) == set(receipt["scope"]["interface_grades"])
    assert len(set(digests.values())) == 12



@pytest.mark.parametrize(("edit", "diagnostic"), [
    (lambda scope: scope.update(scope_note="Native execution is already qualified."),
     "SCOPE_BOUNDARY_DESCRIPTION"),
    (lambda scope: scope.update(rc_enabled=True),
     "SCOPE_FIELDS: missing= extra=rc_enabled"),
])
def test_scope_inventory_refuses_changed_qualification_boundary(run_inventory_cli, seat_cover_inputs, tmp_path, edit, diagnostic):
    changed = _changed_scope(tmp_path, edit)
    _scope_refusal(run_inventory_cli, seat_cover_inputs, changed, diagnostic)
