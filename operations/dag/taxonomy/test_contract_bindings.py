"""Adversarial fixtures for the Git-tree governance binding join."""

import hashlib
import json
import unittest

try:
    from .contract_bindings import ContractBindings, LEAN_CUSTODY, LEAN_RECEIPTS, MUB_SOURCES, RUST_DIRECTORIES
    from .source_coverage import coverage
except ImportError:
    from contract_bindings import ContractBindings, LEAN_CUSTODY, LEAN_RECEIPTS, MUB_SOURCES, RUST_DIRECTORIES
    from source_coverage import coverage


OLD = "code/rust/src/spine/information/local_observation.rs"
MIDDLE = "code/rust/spine/information/local_observation.rs"
NEW = "code/rust/math/information_theory/information/local_observation.rs"
RUST_RECORD = "governance/rust/records/src/spine/information/local_observation.rs/record.contract.score.yaml"
LEAN_OLD = "lean4/Old/Probe.lean"
LEAN_NEW = "fm/lean/Math/Probe.lean"
LEAN_RECORD = "governance/lean4/Old/Probe.contract.score.yaml"
FLATTEN = "code/rust/physics_inventory/flattening_map.jsonl"
SOURCE = b"source bytes\r\n"


def encoded(obj):
    return json.dumps(obj, ensure_ascii=False).encode()


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def oid(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


class Tree:
    def __init__(self, files):
        self.files = files
        self.paths = {path: oid(raw) for path, raw in files.items()}
        self.reads = []

    def read(self, path):
        self.reads.append(path)
        return self.files[path]

    def sha256(self, path):
        return digest(self.read(path))


def history(payload, raw=None):
    raw = encoded(payload) if raw is None else raw
    return {"record": payload, "raw_utf8": raw.decode(), "bytes": len(raw), "sha256": digest(raw)}


def envelope(path, *, score_path=None, contract_sha=None, score_sha=None, legacy_contract=False):
    language = "Rust" if path.endswith(".rs") else "Lean 4"
    art = {"path": path, "language": language, "sha256": contract_sha or digest(SOURCE)}
    contract = {"subject": path, "source_sha256": art["sha256"]} if legacy_contract else {"artifact": art}
    score = {
        "schema_version": "2.0.0",
        "is_complete": False,
        "artifact": {**art, "path": score_path or path, "sha256": score_sha or digest(SOURCE)},
    }
    c, s = history(contract), history(score)
    return {
        "schema_version": "tfqm.contract-score.v1",
        "artifact": path,
        "contract": contract,
        "current_contract": c["sha256"],
        "current_scoring": s["sha256"],
        "contract_history": [c],
        "scoring_history": [s],
    }


def lean_row(placement="placed", source_blob=None):
    return (
        "source\tsource_blob\tsource_sha256\tcurrent_home\tcurrent_blob\tplacement\tproposed_home\n"
        f"{LEAN_OLD}\t{source_blob or oid(SOURCE)}\t{digest(SOURCE)}\t"
        f"{LEAN_NEW if placement == 'placed' else LEAN_OLD}\t{oid(SOURCE)}\t{placement}\t{LEAN_NEW}\n"
    ).encode()


def rust_files():
    return {
        NEW: SOURCE,
        RUST_RECORD: encoded(envelope(OLD)),
        RUST_DIRECTORIES: (b"previous_directory\tcurrent_directory\n"
                           b"code/rust/src/spine\tcode/rust/spine\n"
                           b"code/rust/spine\tcode/rust/math/information_theory\n"),
    }


class BindingTests(unittest.TestCase):
    def test_current_canonical_rust_with_old_contract_shape_and_incomplete_score(self):
        tree = Tree({OLD: SOURCE, RUST_RECORD: encoded(envelope(OLD, legacy_contract=True))})
        self.assertEqual(ContractBindings(tree).lookup(OLD), {
            "status": "current", "records": [RUST_RECORD], "bound_path": OLD,
        })

    def test_lean_sibling_uses_full_filename_when_its_stem_collides(self):
        record = "lean4/Old/Probe.lean.contract.score.yaml"
        tree = Tree({LEAN_OLD: SOURCE, "lean4/Old/Probe.rs": SOURCE, record: encoded(envelope(LEAN_OLD))})
        self.assertEqual(ContractBindings(tree).lookup(LEAN_OLD)["records"], [record])
        self.assertEqual(ContractBindings(tree).lookup(LEAN_OLD)["status"], "current")

    def test_historical_collision_spelling_survives_removal_of_both_original_files(self):
        record = "governance/lean4/Old/Probe.lean.contract.score.yaml"
        tree = Tree({LEAN_NEW: SOURCE, record: encoded(envelope(LEAN_OLD)), LEAN_CUSTODY: lean_row()})
        self.assertEqual(ContractBindings(tree).lookup(LEAN_NEW), {
            "status": "relocated", "records": [record], "bound_path": LEAN_OLD,
        })

    def test_ambiguous_canonical_and_sibling_records(self):
        sibling = "lean4/Old/Probe.contract.score.yaml"
        tree = Tree({LEAN_OLD: SOURCE, sibling: encoded(envelope(LEAN_OLD)), LEAN_RECORD: encoded(envelope(LEAN_OLD))})
        self.assertEqual(ContractBindings(tree).lookup(LEAN_OLD), {
            "status": "ambiguous", "records": sorted([sibling, LEAN_RECORD]), "bound_path": None,
        })

    def test_chained_rust_directory_moves(self):
        other = "code/rust/wdp_genesis_bridges/local_observation.rs"
        unrelated = "governance/rust/records/wdp_genesis_bridges/local_observation.rs/record.contract.score.yaml"
        tree = Tree({**rust_files(), other: SOURCE, unrelated: b"invalid unrelated document"})
        bindings = ContractBindings(tree)
        self.assertEqual(bindings.current_path(OLD), NEW)
        self.assertEqual(bindings.current_path(MIDDLE), NEW)
        self.assertEqual(bindings.lookup(NEW), {"status": "relocated", "records": [RUST_RECORD], "bound_path": OLD})
        self.assertNotIn(unrelated, tree.reads)
        self.assertNotIn(other, tree.reads)
        self.assertEqual(bindings.lookup(OLD)["status"], "source_missing")

    def test_directory_move_respects_component_boundary(self):
        other = MIDDLE.replace("spine/", "spines/")
        bindings = ContractBindings(Tree(rust_files()))
        self.assertEqual(bindings.current_path(other), other)

    def test_duplicate_bytes_and_proposed_locations_are_not_custody(self):
        tree = Tree({LEAN_OLD: SOURCE, LEAN_NEW: SOURCE, LEAN_RECORD: encoded(envelope(LEAN_OLD)),
                     LEAN_CUSTODY: lean_row("at_original"), LEAN_RECEIPTS: encoded({LEAN_OLD: LEAN_NEW})})
        bindings = ContractBindings(tree)
        self.assertEqual(bindings.current_path(LEAN_OLD), LEAN_OLD)
        self.assertEqual(bindings.lookup(LEAN_NEW), {"status": "missing", "records": [], "bound_path": None})
        self.assertNotIn(LEAN_NEW, tree.reads)
        self.assertEqual(bindings.lookup(LEAN_OLD)["status"], "current")

    def test_completed_custody_requires_both_source_and_destination_editions(self):
        for source_blob, status in ((oid(SOURCE), "relocated"), ("123" * 13 + "4", "stale")):
            with self.subTest(status=status):
                tree = Tree({LEAN_NEW: SOURCE, LEAN_RECORD: encoded(envelope(LEAN_OLD)),
                             LEAN_CUSTODY: lean_row(source_blob=source_blob)})
                bindings = ContractBindings(tree)
                self.assertEqual(bindings.current_path(LEAN_OLD), LEAN_NEW)
                self.assertEqual(bindings.lookup(LEAN_NEW)["status"], status)
                self.assertEqual(bindings.matches_edition(LEAN_OLD, LEAN_NEW), status == "relocated")

    def test_current_envelope_does_not_repair_the_origin_edition(self):
        direct = "fm/lean/Math/Probe.contract.score.yaml"
        files = {LEAN_NEW: SOURCE, direct: encoded(envelope(LEAN_NEW)), LEAN_CUSTODY: lean_row(source_blob="f" * 40)}
        bindings = ContractBindings(Tree(files))
        self.assertEqual(bindings.current_path(LEAN_OLD), LEAN_NEW)
        self.assertEqual(bindings.lookup(LEAN_NEW)["status"], "current")
        self.assertTrue(bindings.matches_edition(LEAN_NEW, LEAN_NEW))
        self.assertFalse(bindings.matches_edition(LEAN_OLD, LEAN_NEW))
        self.assertFalse(bindings.matches_edition("missing.lean", "missing.lean"))
        self.assertFalse(bindings.matches_edition("unrelated.lean", LEAN_NEW))

    def test_mub_map_and_dag_receipt_maps_resolve_chains_from_documented_destinations(self):
        intermediate = "fm/lean/mub/Old/Probe.lean"
        doc = "docs/old_receipt.json"
        target = "dag/derivations/evidence/current_receipt.json"
        mub = f"original_path\tcurrent_path\tsha256\n{intermediate}\t{LEAN_NEW}\t{digest(SOURCE)}\n".encode()
        tree = Tree({LEAN_NEW: SOURCE, LEAN_RECORD: encoded(envelope(LEAN_OLD)), target: b"{}",
                     MUB_SOURCES: mub, LEAN_RECEIPTS: encoded({LEAN_OLD: intermediate, doc: target})})
        bindings = ContractBindings(tree)
        self.assertEqual(bindings.current_path(LEAN_OLD), LEAN_NEW)
        self.assertEqual(bindings.current_path(doc), target)
        self.assertEqual(bindings.lookup(LEAN_NEW)["status"], "relocated")

    def test_retired_flattening_ledger_does_not_bind_a_rust_contract(self):
        tree = Tree({NEW: SOURCE, RUST_RECORD: encoded(envelope(OLD)),
                     FLATTEN: encoded({"source": OLD, "target": NEW, "before_sha256": digest(SOURCE),
                                      "after_sha256": digest(SOURCE)})})
        bindings = ContractBindings(tree)
        self.assertEqual(bindings.current_path(OLD), OLD)
        self.assertEqual(bindings.lookup(NEW)["status"], "missing")
        self.assertNotIn(FLATTEN, tree.reads)

    def test_one_lean_envelope_cannot_count_as_both_rust_and_lean_through_a_move(self):
        direct = "fm/lean/Math/Probe.contract.score.yaml"
        node = {"artifacts": [
            {"kind": "lean_decl", "role": "primary_lean_proof", "file": LEAN_NEW, "source_sha256": digest(SOURCE)},
            {"kind": "local_disk", "role": "rust_implementation", "path": OLD, "content_sha256": digest(SOURCE)},
        ]}
        for moves in ({OLD: LEAN_NEW}, {OLD: "intake/untyped", "intake/untyped": LEAN_NEW}):
            with self.subTest(moves=moves):
                files = {LEAN_NEW: SOURCE, direct: encoded(envelope(LEAN_NEW)), LEAN_RECEIPTS: encoded(moves)}
                tree = Tree(files)
                bindings = ContractBindings(tree)
                self.assertEqual(bindings.current_path(OLD), OLD)
                self.assertEqual(bindings.lookup(LEAN_NEW)["status"], "current")
                self.assertFalse(bindings.matches_edition(OLD, LEAN_NEW))
                report = coverage(tree, [node], bindings)
                self.assertEqual(report["native_nodes"]["with_at_least_one_digest_and_contract_bound_source_on_each_side"], 0)
        files = {LEAN_NEW: SOURCE, LEAN_RECEIPTS: encoded({OLD: LEAN_NEW}), RUST_RECORD: encoded(envelope(OLD))}
        self.assertEqual(ContractBindings(Tree(files)).lookup(LEAN_NEW)["status"], "missing")

    def test_competing_placements_and_cycles_are_not_unique_moves(self):
        alt = "fm/lean/Archive/Probe.lean"
        tree = Tree({LEAN_NEW: SOURCE, alt: SOURCE, LEAN_CUSTODY: lean_row(), LEAN_RECORD: encoded(envelope(LEAN_OLD)),
                     LEAN_RECEIPTS: encoded({LEAN_OLD: alt, "a": "b", "b": "a"})})
        bindings = ContractBindings(tree)
        self.assertEqual(bindings.current_path(LEAN_OLD), LEAN_OLD)
        self.assertEqual(bindings.current_path("a"), "a")
        self.assertEqual(bindings.lookup(LEAN_NEW)["status"], "ambiguous")

    def test_valid_route_beside_dangling_branch_or_cycle_stays_ambiguous(self):
        alternative = "lean4/Other.lean"
        for other_moves in ({}, {alternative: LEAN_OLD}, {alternative: "missing.lean", "missing.lean": alternative}):
            with self.subTest(other_moves=other_moves):
                tree = Tree({LEAN_NEW: SOURCE, LEAN_RECORD: encoded(envelope(LEAN_OLD)), LEAN_CUSTODY: lean_row(),
                             LEAN_RECEIPTS: encoded({LEAN_OLD: alternative, **other_moves})})
                bindings = ContractBindings(tree)
                self.assertEqual(bindings.current_path(LEAN_OLD), LEAN_OLD)
                self.assertFalse(bindings.matches_edition(LEAN_OLD, LEAN_NEW))
                self.assertEqual(bindings.lookup(LEAN_NEW), {
                    "status": "ambiguous", "records": [LEAN_RECORD], "bound_path": None,
                })

    def test_every_branch_of_a_convergent_diamond_can_attest_one_source(self):
        intermediate = "lean4/Other.lean"
        tree = Tree({LEAN_NEW: SOURCE, LEAN_RECORD: encoded(envelope(LEAN_OLD)), LEAN_CUSTODY: lean_row(),
                     LEAN_RECEIPTS: encoded({LEAN_OLD: intermediate, intermediate: LEAN_NEW})})
        bindings = ContractBindings(tree)
        self.assertEqual(bindings.current_path(LEAN_OLD), LEAN_NEW)
        self.assertTrue(bindings.matches_edition(LEAN_OLD, LEAN_NEW))
        self.assertEqual(bindings.lookup(LEAN_NEW)["status"], "relocated")

    def test_ever_growing_directory_cycle_cannot_supply_an_alternative_destination(self):
        files = rust_files()
        files[RUST_DIRECTORIES] += b"code/rust/src/spine\tcode/rust/a\n"
        files[RUST_DIRECTORIES] += b"code/rust/a\tcode/rust/b/right\ncode/rust/b\tcode/rust/a/left\n"
        bindings = ContractBindings(Tree(files))
        self.assertEqual(bindings.current_path(OLD), OLD)
        self.assertEqual(bindings.lookup(NEW)["status"], "ambiguous")

    def test_multiple_old_envelopes_mapped_to_shared_home_remain_distinct(self):
        other = "lean4/Second/Probe.lean"
        second_record = "governance/lean4/Second/Probe.contract.score.yaml"
        tree = Tree({LEAN_NEW: SOURCE, LEAN_RECORD: encoded(envelope(LEAN_OLD)), second_record: encoded(envelope(other)),
                     LEAN_RECEIPTS: encoded({LEAN_OLD: LEAN_NEW, other: LEAN_NEW})})
        self.assertEqual(ContractBindings(tree).lookup(LEAN_NEW), {
            "status": "ambiguous", "records": sorted([second_record, LEAN_RECORD]), "bound_path": None,
        })

    def test_wrong_artifact_name_or_digest_in_either_active_record_is_stale(self):
        other_sha = digest(b"other")
        docs = [envelope(OLD, score_path=NEW), envelope(OLD, score_sha=other_sha), envelope(OLD, contract_sha=other_sha),
                {**envelope(OLD), "artifact": NEW}]
        for i, d in enumerate(docs):
            with self.subTest(i=i):
                bindings = ContractBindings(Tree({**rust_files(), RUST_RECORD: encoded(d)}))
                self.assertEqual(bindings.lookup(NEW), {"status": "stale", "records": [RUST_RECORD], "bound_path": None})
        changed = Tree({**rust_files(), NEW: SOURCE.replace(b"\r\n", b"\n")})
        self.assertEqual(ContractBindings(changed).lookup(NEW)["status"], "stale")

    def test_tampering_duplicate_keys_and_invalid_pointers_cannot_bind(self):
        bad_bytes = envelope(OLD)
        bad_bytes["contract_history"][0]["bytes"] += 1
        bad_record = envelope(OLD)
        bad_record["scoring_history"][0]["record"]["is_complete"] = 0
        old_pointer = envelope(OLD)
        old_pointer["current_contract"] = digest(b"outside history")
        duplicate = envelope(OLD)
        payload = duplicate["scoring_history"][0]["record"]
        raw = b'{"is_complete":true,' + encoded(payload)[1:]
        duplicate["scoring_history"] = [history(payload, raw)]
        duplicate["current_scoring"] = digest(raw)
        missing_language = envelope(OLD)
        score = missing_language["scoring_history"][0]["record"]
        del score["artifact"]["language"]
        entry = history(score)
        missing_language["scoring_history"] = [entry]
        missing_language["current_scoring"] = entry["sha256"]
        for i, raw in enumerate((encoded(bad_bytes), encoded(bad_record), encoded(old_pointer), encoded(duplicate), encoded(missing_language),
                                 b'{"schema_version": 0, "schema_version": 1}', b"not JSON")):
            with self.subTest(i=i):
                bindings = ContractBindings(Tree({OLD: SOURCE, RUST_RECORD: raw}))
                self.assertEqual(bindings.lookup(OLD), {"status": "invalid", "records": [RUST_RECORD], "bound_path": None})


if __name__ == "__main__":
    unittest.main()
