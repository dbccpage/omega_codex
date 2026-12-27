"""MUSE-IR-003 slice C acceptance. AuthorityEffect: None.

Reproduces, then pins, five index/evaluate defects:
 1. checked-edge persistence lost the proposition (two ``check0`` proofs
    of different propositions collided on theorem name);
 2. derived evidence could be inserted against stale/nonexistent decls;
 3. DAG reconstruction did not verify child references;
 4. module-build status changes were silently ignored;
 5. a partial environment fingerprint / bare toolchain match was treated
    as current evidence, and scoring was misnamed ``lean-replay``.
"""
import json, os, sqlite3, sys, tempfile, unittest
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from aleph_ir.domain.ir import DeclRecord
from aleph_ir.domain import schemas
from aleph_ir.domain.evaluate_records import Edge, Decl, evidence_status
from aleph_ir.domain.evaluate_scoring import evaluate
from aleph_ir.domain.evaluate_methods import method_lean_replay, method_recorded_evidence, METHODS
from aleph_ir.infrastructure import index_builds as _ixb
from aleph_ir.infrastructure import index_evidence as _ixe
from aleph_ir.infrastructure import index_schema as _ixs
from aleph_ir.infrastructure import index_expr as _ixx

T = ["@", ["c", [None, "f"], []], ["nat", 1]]
T2 = ["@", ["c", [None, "g"], []], ["nat", 2]]


def rec(name="A.P", module="A"):
    return DeclRecord(module=module, name=name, kind="def",
                      type_tree=T, body_tree=None)


class SliceCCase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.conn = _ixs.connect(os.path.join(self.tmp, "idx.db"))
        _ixs.init_db(self.conn)

    def tearDown(self):
        self.conn.close()

    def two_decls(self):
        _ixb.ingest_records(self.conn, [rec("A.P"), rec("B.Q", module="B")])
        return [x["id"] for x in _ixb.query_declarations(self.conn)]

    def count(self, table):
        return self.conn.execute(f"SELECT COUNT(*) FROM {table}").fetchone()[0]


class TestCheckedEdgePropositionIdentity(SliceCCase):
    def test_axiom_audits_are_retained_separately(self):
        a, b = self.two_decls()
        ids = [_ixe.add_checked_edge(self.conn, a, b, "iff", "check0", "env",
                                   axiom_audit=audit)
               for audit in ([], ["propext"], ["Classical.choice"])]
        self.assertEqual(len(set(ids)), 3)
        self.assertEqual([_ixe.get_checked_edge(self.conn, i)["axiom_audit"]
                          for i in ids], [[], ["propext"], ["Classical.choice"]])

    def test_superseded_evidence_is_historical(self):
        a, b = self.two_decls()
        old = self._check0(a, b, 0)
        new = self._check0(a, b, 1)
        ce = _ixe.add_counterexample(self.conn, a, b, {"x": 0})
        with self.conn:
            self.conn.execute("UPDATE checked_edge SET superseded_by=? WHERE id=?", (new, old))
            self.conn.execute("UPDATE counterexample SET superseded_by=1 WHERE id=?", (ce,))
        self.assertEqual([e["id"] for e in _ixe.query_checked_edges(self.conn)], [new])
        self.assertEqual(_ixe.get_checked_edge(self.conn, old)["currency"], "historical")
        with self.assertRaises(_ixs.EvidenceReferenceError):
            self._check0(a, b, 0)
        self.assertEqual(_ixe.query_counterexamples(self.conn), [])
        self.assertEqual(_ixe.query_counterexamples(self.conn, include_stale=True)[0]["currency"], "historical")
        with self.assertRaises(_ixs.EvidenceReferenceError):
            _ixe.add_counterexample(self.conn, a, b, {"x": 0})
        law = _ixe.add_law_candidate(self.conn, a, "classifier")
        with self.conn:
            self.conn.execute("UPDATE law_candidate SET superseded_by=1 WHERE id=?", (law,))
        with self.assertRaises(_ixs.EvidenceReferenceError):
            _ixe.add_law_candidate(self.conn, a, "classifier")
        with self.conn:
            self.conn.execute("UPDATE declaration SET superseded_by=? WHERE id=?", (b, a))
        self.assertEqual([d["id"] for d in _ixb.query_declarations(self.conn)], [b])

    def _check0(self, a, b, n):
        return _ixe.add_checked_edge(
            self.conn, a, b, "proved-logical-iff", theorem_name="check0",
            environment="env-digest-1", owner="aleph",
            proposition=f"P {n} ↔ Q {n}", contract="iff",
            scope="pointwise", hypotheses=[],
            substitution={"n": n},
            proof_artifact={"theorem": "check0", "text": f"proof-{n}"},
            env_manifest={"toolchain": "4.35.0", "imports": ["A", "B"]})

    def test_two_check0_propositions_both_retained_distinctly(self):
        a, b = self.two_decls()
        x = self._check0(a, b, 0)
        y = self._check0(a, b, 1)
        self.assertNotEqual(x, y)
        self.assertEqual(self.count("checked_edge"), 2)
        ex, ey = _ixe.get_checked_edge(self.conn, x), _ixe.get_checked_edge(self.conn, y)
        self.assertEqual(ex["proposition"], "P 0 ↔ Q 0")
        self.assertEqual(ey["proposition"], "P 1 ↔ Q 1")
        self.assertEqual(ex["theorem_name"], ey["theorem_name"])  # attribute only
        self.assertNotEqual(ex["evidence_key"], ey["evidence_key"])
        for e in (ex, ey):
            self.assertEqual(e["contract"], "iff")
            self.assertEqual(e["scope"], "pointwise")
            self.assertEqual(e["hypotheses"], [])
            self.assertTrue(e["evidence_complete"])
            self.assertTrue(e["promotable"])
            self.assertEqual(e["env_manifest"]["toolchain"], "4.35.0")
        self.assertEqual(ex["substitution"], {"n": 0})
        self.assertEqual(ey["proof_artifact"]["text"], "proof-1")

    def test_identical_evidence_dedups_theorem_name_is_attribute(self):
        a, b = self.two_decls()
        x = self._check0(a, b, 0)
        self.assertEqual(self._check0(a, b, 0), x)  # content-addressed dedup
        # Renaming the theorem alone is not new evidence.
        z = _ixe.add_checked_edge(
            self.conn, a, b, "proved-logical-iff", theorem_name="renamed",
            environment="env-digest-1", owner="aleph",
            proposition="P 0 ↔ Q 0", contract="iff", scope="pointwise",
            hypotheses=[], substitution={"n": 0},
            proof_artifact={"theorem": "check0", "text": "proof-0"},
            env_manifest={"imports": ["A", "B"], "toolchain": "4.35.0"})
        self.assertEqual(z, x)
        self.assertEqual(self.count("checked_edge"), 1)

    def test_identity_components_each_distinguish(self):
        a, b = self.two_decls()
        base = dict(proposition="P 0 ↔ Q 0", contract="iff", scope="s",
                    hypotheses=[], substitution={}, proof_artifact="pf",
                    env_manifest={"toolchain": "4.35.0"})
        ids = {_ixe.add_checked_edge(self.conn, a, b, "iff", "t", "env",
                                    **base)}
        variants = [dict(proposition="P 1 ↔ Q 1"), dict(contract="eq"),
                    dict(scope="other"), dict(hypotheses=["h : 0 < n"]),
                    dict(substitution={"n": 1}),
                    dict(proof_artifact="other-proof"),
                    dict(env_manifest={"toolchain": "4.35.0",
                                       "imports": ["C"]})]
        for v in variants:
            ids.add(_ixe.add_checked_edge(self.conn, a, b, "iff", "t", "env",
                                         **{**base, **v}))
        self.assertEqual(len(ids), 1 + len(variants))

    def test_absent_proposition_is_incomplete_unpromotable(self):
        a, b = self.two_decls()
        legacy = _ixe.add_checked_edge(self.conn, a, b, "equal", "pair1",
                                      "env", [], owner="aleph")
        e = _ixe.get_checked_edge(self.conn, legacy)
        self.assertFalse(e["evidence_complete"])
        self.assertFalse(e["promotable"])
        self.assertIn("proposition", e["incomplete_reasons"])
        self.assertIsNone(e["proposition"])
        # Supplying the proposition later is distinct, complete evidence;
        # the incomplete row is retained, not silently upgraded.
        full = self._check0(a, b, 0)
        self.assertNotEqual(full, legacy)
        self.assertEqual(self.count("checked_edge"), 2)
        self.assertFalse(_ixe.get_checked_edge(self.conn, legacy)
                         ["evidence_complete"])

    def test_schema_v4_and_v2_refused_not_migrated(self):
        self.assertEqual(_ixs.SCHEMA_VERSION, 4)
        self.assertEqual(
            self.conn.execute("PRAGMA user_version").fetchone()[0], 4)
        old = sqlite3.connect(os.path.join(self.tmp, "v2.db"))
        old.execute("CREATE TABLE expr_node(id INTEGER PRIMARY KEY,"
                    " node_key TEXT UNIQUE)")
        old.execute("CREATE TABLE declaration(id INTEGER PRIMARY KEY)")
        old.execute("CREATE TABLE module_build(id INTEGER PRIMARY KEY)")
        old.execute("PRAGMA user_version=2")
        old.commit()
        with self.assertRaises(RuntimeError) as cm:
            _ixs.init_db(old)
        self.assertIn("recreate", str(cm.exception))
        old.execute("PRAGMA user_version=3")
        old.commit()
        with self.assertRaises(RuntimeError):
            _ixs.init_db(old)
        old.close()


class TestDerivedEvidenceReferences(SliceCCase):
    def test_nonexistent_decl_rejected_no_row(self):
        a, b = self.two_decls()
        for add in (lambda: _ixe.add_checked_edge(self.conn, a, 9999, "iff"),
                    lambda: _ixe.add_checked_edge(self.conn, 9999, b, "iff"),
                    lambda: _ixe.add_counterexample(self.conn, a, 9999,
                                                   {"x": 1}),
                    lambda: _ixe.add_law_candidate(self.conn, 9999, "classifier")):
            with self.assertRaises(ValueError):
                add()
        self.assertEqual(self.count("checked_edge"), 0)
        self.assertEqual(self.count("counterexample"), 0)
        self.assertEqual(self.count("law_candidate"), 0)

    def test_stale_decl_rejected_no_row(self):
        a, b = self.two_decls()
        _ixb.invalidate_module(self.conn, "A")  # a stale, b active
        with self.assertRaises(ValueError):
            _ixe.add_checked_edge(self.conn, a, b, "iff", proposition="P ↔ Q")
        with self.assertRaises(ValueError):
            _ixe.add_counterexample(self.conn, b, a, {"x": 1})
        self.assertEqual(self.count("checked_edge"), 0)
        self.assertEqual(self.count("counterexample"), 0)

    def test_fk_constraints_in_schema(self):
        a, b = self.two_decls()
        with self.assertRaises(sqlite3.IntegrityError):
            with self.conn:
                self.conn.execute(
                    "INSERT INTO counterexample(src_decl,dst_decl,witness_json)"
                    " VALUES(?,?,?)", (a, 9999, "{}"))
        with self.assertRaises(sqlite3.IntegrityError):
            with self.conn:
                self.conn.execute(
                    "INSERT INTO checked_edge(src_decl,dst_decl,relation,"
                    "evidence_key) VALUES(?,?,?,?)", (9999, b, "iff", "k1"))

    def test_historical_rows_queryable_distinguished_from_current(self):
        a, b = self.two_decls()
        edge = _ixe.add_checked_edge(self.conn, a, b, "iff", "t", "env",
                                    proposition="P ↔ Q", contract="iff",
                                    proof_artifact="pf")
        cex = _ixe.add_counterexample(self.conn, a, b, {"x": 1}, "finite")
        self.assertEqual([e["id"] for e in _ixe.query_checked_edges(self.conn)],
                         [edge])
        _ixb.invalidate_module(self.conn, "A")
        self.assertEqual(_ixe.query_checked_edges(self.conn), [])
        self.assertEqual(_ixe.query_counterexamples(self.conn), [])
        hist = _ixe.query_checked_edges(self.conn, include_stale=True)
        self.assertEqual(len(hist), 1)
        self.assertEqual(hist[0]["stale"], 1)
        self.assertEqual(hist[0]["currency"], "historical")
        self.assertFalse(hist[0]["promotable"])
        hist_cex = _ixe.query_counterexamples(self.conn, include_stale=True)
        self.assertEqual([c["id"] for c in hist_cex], [cex])
        self.assertEqual(hist_cex[0]["currency"], "historical")


class TestDagReconstructionHardening(SliceCCase):
    def test_corrupt_child_reference_rejected(self):
        root = _ixx.persist_expr(self.conn, T)
        other = _ixx.persist_expr(self.conn, T2)
        self.assertEqual(_ixx.resolve_expr(self.conn, root), T)
        child_ids = json.loads(self.conn.execute(
            "SELECT child_ids_json FROM expr_node WHERE id=?",
            (root,)).fetchone()[0])
        # Point the first child at a different existing node: its content
        # key no longer equals the expected child key.
        tampered = [other] + child_ids[1:]
        with self.conn:
            self.conn.execute(
                "UPDATE expr_node SET child_ids_json=? WHERE id=?",
                (json.dumps(tampered), root))
        with self.assertRaises(_ixs.NodeKeyCollision):
            _ixx.resolve_expr(self.conn, root)

    def test_child_array_length_mismatch_rejected(self):
        root = _ixx.persist_expr(self.conn, T)
        with self.conn:
            self.conn.execute(
                "UPDATE expr_node SET child_keys_json='[]' WHERE id=?",
                (root,))
        with self.assertRaises(_ixs.NodeKeyCollision):
            _ixx.resolve_expr(self.conn, root)

    def test_child_pos_length_mismatch_rejected(self):
        root = _ixx.persist_expr(self.conn, T)
        with self.conn:
            self.conn.execute(
                "UPDATE expr_node SET child_pos_json='[1]' WHERE id=?",
                (root,))
        with self.assertRaises(_ixs.NodeKeyCollision):
            _ixx.resolve_expr(self.conn, root)

    def test_self_reference_cycle_rejected_not_hang(self):
        root = _ixx.persist_expr(self.conn, T)
        child_ids = json.loads(self.conn.execute(
            "SELECT child_ids_json FROM expr_node WHERE id=?",
            (root,)).fetchone()[0])
        with self.conn:
            self.conn.execute(
                "UPDATE expr_node SET child_ids_json=? WHERE id=?",
                (json.dumps([root] + child_ids[1:]), root))
        with self.assertRaises(_ixs.NodeKeyCollision):
            _ixx.resolve_expr(self.conn, root)

    def test_missing_child_row_rejected(self):
        root = _ixx.persist_expr(self.conn, T)
        child_ids = json.loads(self.conn.execute(
            "SELECT child_ids_json FROM expr_node WHERE id=?",
            (root,)).fetchone()[0])
        with self.conn:
            self.conn.execute(
                "UPDATE expr_node SET child_ids_json=? WHERE id=?",
                (json.dumps([9999] + child_ids[1:]), root))
        with self.assertRaises((_ixs.NodeKeyCollision, KeyError)):
            _ixx.resolve_expr(self.conn, root)


class TestModuleBuildLifecycle(SliceCCase):
    def test_status_progression_immutable_attempts(self):
        kw = dict(module="M", source_sha256="s", package="p",
                  import_closure_digest="d", checked_toolchain="4.35.0")
        b1 = _ixb.upsert_module_build(self.conn, **kw)  # not_attempted
        self.assertEqual(_ixb.get_module_build(self.conn, b1)
                         ["compile_status"], "not_attempted")
        b2 = _ixb.upsert_module_build(self.conn, compile_status="ok",
                                     extraction_status="ok", **kw)
        self.assertNotEqual(b2, b1)  # status change = new attempt row
        self.assertEqual(_ixb.get_module_build(self.conn, b2)
                         ["compile_status"], "ok")
        # The earlier attempt is immutable and still readable.
        self.assertEqual(_ixb.get_module_build(self.conn, b1)
                         ["compile_status"], "not_attempted")
        # Re-asserting the latest status dedups to the latest attempt.
        self.assertEqual(_ixb.upsert_module_build(
            self.conn, compile_status="ok", extraction_status="ok", **kw), b2)
        # Omitting status asserts nothing: latest attempt, no regression.
        self.assertEqual(_ixb.upsert_module_build(self.conn, **kw), b2)
        b3 = _ixb.upsert_module_build(self.conn, compile_status="failed", **kw)
        b4 = _ixb.upsert_module_build(self.conn, compile_status="ok",
                                     extraction_status="ok", **kw)
        self.assertEqual(len({b1, b2, b3, b4}), 4)  # ok again = new attempt
        attempts = _ixb.module_build_attempts(self.conn, b4)
        self.assertEqual([a["compile_status"] for a in attempts],
                         ["not_attempted", "ok", "failed", "ok"])
        self.assertEqual([a["id"] for a in attempts], [b1, b2, b3, b4])


FULL = "full-environment-manifest"
PARTIAL = "partial-replay-fingerprint"


def edge(**kw):
    base = dict(left="A.P", right="B.Q", evidence="IFF", toolchain="4.35.0",
                proposition="P ↔ Q", contract="iff", proof_artifact="pf",
                environment="env-A", environment_kind=FULL)
    return Edge(**{**base, **kw})


class TestEvidenceLevels(unittest.TestCase):
    def test_levels_distinguished(self):
        self.assertEqual(evidence_status(edge(toolchain="4.33.0"),
                                         "4.35.0"), "historical")
        self.assertEqual(evidence_status(edge(toolchain=None), "4.35.0"),
                         "historical")
        # Toolchain match alone: toolchain-compatible, never current.
        self.assertEqual(evidence_status(edge(), "4.35.0"),
                         "toolchain-compatible")
        self.assertEqual(evidence_status(
            edge(), "4.35.0", expected_environment="env-A",
            expected_environment_kind=FULL), "environment-compatible")
        self.assertEqual(evidence_status(
            edge(replayed=True), "4.35.0", expected_environment="env-A",
            expected_environment_kind=FULL), "current-replay")
        # Replay claim without a matched full environment is not current.
        self.assertEqual(evidence_status(edge(replayed=True), "4.35.0"),
                         "toolchain-compatible")

    def test_partial_fingerprint_never_environment_compatible(self):
        e = edge(environment_kind=PARTIAL)
        self.assertEqual(evidence_status(
            e, "4.35.0", expected_environment="env-A",
            expected_environment_kind=PARTIAL), "toolchain-compatible")
        self.assertEqual(evidence_status(
            edge(environment_kind=PARTIAL, replayed=True), "4.35.0",
            expected_environment="env-A",
            expected_environment_kind=FULL), "toolchain-compatible")
        # Unknown kind caps the same way.
        self.assertEqual(evidence_status(
            edge(environment_kind=None), "4.35.0",
            expected_environment="env-A",
            expected_environment_kind=FULL), "toolchain-compatible")

    def _decls(self):
        return [Decl("x", "A.P", "def", 0, None, None, "Aleph"),
                Decl("y", "B.Q", "def", 0, None, None, "Math")]

    def test_same_toolchain_changed_environment_no_current_promotion(self):
        decls = self._decls()
        changed = edge(environment="env-B")  # same Lean version, deps changed
        res = method_recorded_evidence(
            decls, [decls[0]], verification=[changed],
            expected_toolchain="4.35.0", expected_environment="env-A",
            expected_environment_kind=FULL)
        self.assertEqual(res.promoted, set())
        self.assertEqual(res.flags["environment_mismatch_not_promoted"], 1)
        self.assertEqual(res.evidence_levels["toolchain-compatible"], 1)
        # Matched full environment + complete evidence does promote.
        res2 = method_recorded_evidence(
            decls, [decls[0]], verification=[edge()],
            expected_toolchain="4.35.0", expected_environment="env-A",
            expected_environment_kind=FULL)
        self.assertEqual(res2.promoted, {("A.P", "B.Q")})
        self.assertEqual(res2.evidence_levels["environment-compatible"], 1)

    def test_partial_fingerprint_no_promotion_when_environment_required(self):
        decls = self._decls()
        res = method_recorded_evidence(
            decls, [decls[0]],
            verification=[edge(environment_kind=PARTIAL)],
            expected_toolchain="4.35.0", expected_environment="env-A",
            expected_environment_kind=PARTIAL)
        self.assertEqual(res.promoted, set())
        self.assertEqual(res.flags["partial_fingerprint_not_promoted"], 1)

    def test_incomplete_evidence_no_current_promotion(self):
        decls = self._decls()
        res = method_recorded_evidence(
            decls, [decls[0]], verification=[edge(proposition=None)],
            expected_toolchain="4.35.0", expected_environment="env-A",
            expected_environment_kind=FULL)
        self.assertEqual(res.promoted, set())
        self.assertEqual(res.flags["incomplete_evidence_not_promoted"], 1)

    def test_recorded_evidence_name_and_lean_replay_alias(self):
        decls = self._decls()
        self.assertIn("recorded-evidence", METHODS)
        self.assertIs(METHODS["lean-replay"], METHODS["recorded-evidence"])
        self.assertIs(method_lean_replay, method_recorded_evidence)
        res = method_lean_replay(decls, [decls[0]], verification=[edge()])
        self.assertEqual(res.method, "recorded-evidence")
        rep = evaluate(decls, [edge()], [edge()])
        self.assertEqual(rep["methods"]["recorded-evidence"]["promoted_total"], 1)
        self.assertEqual(rep["methods"]["lean-replay"],
                         rep["methods"]["recorded-evidence"])
        self.assertEqual(rep["methods"]["recorded-evidence"]
                         ["evidence_levels"], {"toolchain-compatible": 1})


class TestSchemasEvidenceV2(unittest.TestCase):
    def test_v1_row_normalizes_incomplete_partial_preserved(self):
        row = {"left": "A.P", "right": "B.Q", "class": "proved-logical-iff",
               "toolchain": "Lean (version 4.35.0, x) [toolchain-upgraded]",
               "env_digest": "partial-abc",
               "env_partial_fingerprint": "partial-abc",
               "env_fingerprint_kind": PARTIAL}
        out = schemas.normalize_evidence_row(row)
        self.assertEqual(out["schema_version"],
                         schemas.EVIDENCE_SCHEMA_VERSION)
        self.assertEqual(schemas.EVIDENCE_SCHEMA_VERSION, 2)
        self.assertIsNone(out["proposition"])
        self.assertFalse(out["evidence_complete"])
        self.assertIn("proposition", out["incomplete_reasons"])
        self.assertEqual(out["environment_kind"], PARTIAL)
        self.assertEqual(out["env_partial_fingerprint"], "partial-abc")

    def test_statement_proof_aliases_become_proposition_artifact(self):
        row = {"left": "A.P", "right": "B.Q", "evidence": "IFF",
               "toolchain": "4.35.0", "statement": "P 0 ↔ Q 0",
               "contract_shape": "iff", "hypotheses": [],
               "proof": "check0", "environment": "env-A",
               "environment_kind": FULL}
        out = schemas.normalize_evidence_row(row)
        self.assertEqual(out["proposition"], "P 0 ↔ Q 0")
        self.assertEqual(out["contract"], "iff")
        self.assertEqual(out["proof_artifact"], "check0")
        self.assertTrue(out["evidence_complete"])


if __name__ == "__main__":
    unittest.main()
