"""MUSE-IR-002 slice A acceptance: P0 DAG identity, P1 index identity."""
import os, random, sqlite3, sys, tempfile, unittest
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from aleph_ir.domain.ir import DeclRecord, Interner
from aleph_ir.infrastructure import index_builds as _ixb
from aleph_ir.infrastructure import index_evidence as _ixe
from aleph_ir.infrastructure import index_schema as _ixs
from aleph_ir.infrastructure import index_expr as _ixx

T1 = ["@", ["c", [None, "f"], []], ["nat", 1]]
T2 = ["@", ["c", [None, "g"], []], ["nat", 2]]
# Shares the f subterm with T1 and the nat-2 subterm with T2.
T3 = ["@", ["c", [None, "f"], []], ["nat", 2]]

def rec(name="A.f", module="A", ty=None):
    return DeclRecord(module=module, name=name, kind="def",
                      type_tree=ty if ty is not None else T1, body_tree=None)

class SliceACase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.db = os.path.join(self.tmp, "idx.db")
        self.conn = _ixs.connect(self.db); _ixs.init_db(self.conn)

    def tearDown(self):
        self.conn.close()

    def reopen(self):
        self.conn.close()
        self.conn = _ixs.connect(self.db); _ixs.init_db(self.conn)

class TestP0DagIdentity(SliceACase):
    def test_node_key_is_content_not_local_id(self):
        # The reported aliasing pair: same local shape, different content.
        keys = []
        for t in (T1, T2):
            i = Interner(); keys.append(i.node_key(i.intern(t)))
        self.assertNotEqual(keys[0], keys[1])
        # Same tree, interner polluted with unrelated nodes first (local
        # ids shift): content key must not move.
        i = Interner(); i.intern(["str", "junk"]); i.intern(["nat", 99])
        self.assertEqual(i.node_key(i.intern(T1)), keys[0])

    def test_two_trees_both_orders_interleaved_third_reopen(self):
        for order in ([T1, T2], [T2, T1], [T1, T3, T2], [T2, T3, T1]):
            with self.subTest(order=[t[1][1][1] + str(t[2][1]) for t in order]):
                self.tearDown(); self.setUp()
                roots = {}
                for t in order:  # each persist uses a fresh Interner
                    roots[id(t)] = _ixx.persist_expr(self.conn, t)
                self.assertEqual(len(set(roots.values())), len(order))
                self.reopen()
                for t in order:
                    self.assertEqual(_ixx.resolve_expr(self.conn, roots[id(t)]), t)

    def test_ingested_declarations_do_not_alias(self):
        _ixb.ingest_records(self.conn, [rec("A.t1", ty=T1), rec("A.t2", ty=T2),
                                       rec("A.t3", ty=T3)])
        self.reopen()
        roots = dict(self.conn.execute(
            "SELECT name, type_root FROM declaration").fetchall())
        self.assertEqual(len(set(roots.values())), 3)
        self.assertEqual(_ixx.resolve_expr(self.conn, roots["A.t1"]), T1)
        self.assertEqual(_ixx.resolve_expr(self.conn, roots["A.t2"]), T2)
        self.assertEqual(_ixx.resolve_expr(self.conn, roots["A.t3"]), T3)

    def test_persist_is_immutable(self):
        _ixx.persist_expr(self.conn, T1)
        before = self.conn.execute(
            "SELECT * FROM expr_node ORDER BY id").fetchall()
        _ixx.persist_expr(self.conn, T2); _ixx.persist_expr(self.conn, T3)
        after = self.conn.execute(
            "SELECT * FROM expr_node WHERE id<=? ORDER BY id",
            (len(before),)).fetchall()
        self.assertEqual(before, after)  # no UPDATE of existing nodes

    def test_key_collision_raises_never_overwrites(self):
        i = Interner(); key = i.node_key(i.intern(["nat", 1]))
        with self.conn:
            self.conn.execute(
                "INSERT INTO expr_node(node_key,tag,scalars_json,"
                "child_ids_json,child_keys_json,child_pos_json)"
                " VALUES(?,?,?,?,?,?)",
                (key, "nat", '["999"]', "[]", "[]", "[]"))
        with self.assertRaises(_ixs.NodeKeyCollision):
            _ixx.persist_expr(self.conn, ["nat", 1])
        row = self.conn.execute(
            "SELECT scalars_json FROM expr_node WHERE node_key=?",
            (key,)).fetchone()
        self.assertEqual(row[0], '["999"]')  # untouched
        with self.assertRaises(_ixs.NodeKeyCollision):
            _ixx.resolve_expr(self.conn, 1)

    def test_resolve_persist_invariant_generated_trees(self):
        rng = random.Random(20261213)

        def level(d=0):
            if d > 2 or rng.random() < 0.5:
                return rng.choice([["0"], ["u", rng.randrange(3)]])
            if rng.random() < 0.5:
                return ["s", level(d + 1)]
            return [rng.choice(["max", "imax"]), level(d + 1), level(d + 1)]

        def name():
            return [None, rng.choice(["f", "g", "Nat", "Eq"])] if \
                rng.random() < 0.7 else [[None, "A"], rng.choice(["f", "g"])]

        def tree(d=0):
            leaf = d > 3 or rng.random() < 0.35
            if leaf:
                return rng.choice([
                    ["v", rng.randrange(4)], ["sort", level()],
                    ["c", name(), [level() for _ in range(rng.randrange(3))]],
                    ["nat", rng.randrange(1000)],
                    ["str", rng.choice(["", "a", "λ"])],
                    ["fvar", "x"], ["mvar"], ["invalid"]])
            tag = rng.choice(["@", "lam", "pi", "let", "proj"])
            if tag == "@":
                return ["@", tree(d + 1), tree(d + 1)]
            if tag in ("lam", "pi"):
                return [tag, rng.randrange(3), tree(d + 1), tree(d + 1)]
            if tag == "let":
                return ["let", rng.randrange(2), tree(d + 1), tree(d + 1),
                        tree(d + 1)]
            return ["proj", name(), rng.randrange(3), tree(d + 1)]

        trees = [tree() for _ in range(300)]
        roots = [_ixx.persist_expr(self.conn, t) for t in trees]
        # Re-persisting (fresh interners) must hit the same roots.
        self.assertEqual([_ixx.persist_expr(self.conn, t) for t in trees], roots)
        self.reopen()
        for t, root in zip(trees, roots):
            self.assertEqual(_ixx.resolve_expr(self.conn, root), t)

class TestP1IndexIdentity(SliceACase):
    def test_schema_version_bumped_and_v1_refused(self):
        self.assertEqual(_ixs.SCHEMA_VERSION, 5)  # Audit-qualified evidence identity
        self.assertEqual(
            self.conn.execute("PRAGMA user_version").fetchone()[0], 5)
        old = sqlite3.connect(os.path.join(self.tmp, "old.db"))
        old.execute("CREATE TABLE expr_node(id INTEGER PRIMARY KEY,"
                    " node_key TEXT UNIQUE, tag TEXT, scalars_json TEXT,"
                    " child_ids_json TEXT)")
        old.commit()
        with self.assertRaises(RuntimeError):
            _ixs.init_db(old)
        old.close()

    def test_module_build_identity_closure_and_package(self):
        base = dict(module="M", source_sha256="s", checked_toolchain="tc")
        a = _ixb.upsert_module_build(self.conn, package="p1",
                                    import_closure_digest="d1", **base)
        b = _ixb.upsert_module_build(self.conn, package="p1",
                                    import_closure_digest="d2", **base)
        c = _ixb.upsert_module_build(self.conn, package="p2",
                                    import_closure_digest="d1", **base)
        self.assertEqual(len({a, b, c}), 3)  # closure and package qualify
        self.assertEqual(_ixb.upsert_module_build(
            self.conn, package="p1", import_closure_digest="d1", **base), a)
        # None normalizes to "" instead of escaping uniqueness via NULL.
        d = _ixb.upsert_module_build(self.conn, "N", package=None,
                                    import_closure_digest=None)
        self.assertEqual(_ixb.upsert_module_build(self.conn, "N"), d)

    def test_declaration_qualified_by_build(self):
        b1 = _ixb.upsert_module_build(self.conn, "A", source_sha256="s1")
        b2 = _ixb.upsert_module_build(self.conn, "A", source_sha256="s2")
        r = rec()
        s = _ixb.ingest_records(self.conn, [r], module_build_id=b1)
        self.assertEqual(s["inserted"], 1)
        s = _ixb.ingest_records(self.conn, [r], module_build_id=b2)
        self.assertEqual(s["inserted"], 1)  # same decl, other build: distinct
        s = _ixb.ingest_records(self.conn, [r], module_build_id=b1)
        self.assertEqual(s["deduped"], 1)   # same build: dedup
        s = _ixb.ingest_records(self.conn, [r])  # no build: distinct again
        self.assertEqual(s["inserted"], 1)
        s = _ixb.ingest_records(self.conn, [r])
        self.assertEqual(s["deduped"], 1)   # NULL build still dedups
        rows = _ixb.query_declarations(self.conn)
        self.assertEqual(sorted(x["module_build_id"] or 0 for x in rows),
                         sorted([0, b1, b2]))

    def _two_decls(self):
        _ixb.ingest_records(self.conn, [rec("A.f"), rec("B.g", module="B")])
        return [x["id"] for x in _ixb.query_declarations(self.conn)]

    def test_law_candidate_per_instance(self):
        a, _ = self._two_decls()
        x = _ixe.add_law_candidate(self.conn, a, "classifier",
                                  {"shape": "iff", "n": 1}, owner="aleph")
        y = _ixe.add_law_candidate(self.conn, a, "classifier",
                                  {"shape": "iff", "n": 2}, owner="aleph")
        self.assertNotEqual(x, y)  # distinct instances coexist
        # Same instance, dict key order permuted: dedups to same row.
        self.assertEqual(_ixe.add_law_candidate(
            self.conn, a, "classifier", {"n": 1, "shape": "iff"},
            owner="aleph"), x)
        self.assertEqual(self.conn.execute(
            "SELECT COUNT(*) FROM law_candidate").fetchone()[0], 2)

    def test_checked_edge_theorem_and_environment(self):
        a, b = self._two_decls()
        x = _ixe.add_checked_edge(self.conn, a, b, "equal", "thm1", "env1",
                                 [], owner="aleph")
        y = _ixe.add_checked_edge(self.conn, a, b, "equal", "thm2", "env1",
                                 [], owner="aleph")
        z = _ixe.add_checked_edge(self.conn, a, b, "equal", "thm1", "env2",
                                 [], owner="aleph")
        # IR003: theorem name is an attribute, not identity: thm1/thm2
        # with identical (absent) proposition dedup; env change distinct.
        self.assertEqual(x, y)
        self.assertEqual(len({x, y, z}), 2)
        self.assertEqual(_ixe.add_checked_edge(
            self.conn, a, b, "equal", "thm1", "env1", [], owner="aleph"), x)
        self.assertEqual(self.conn.execute(
            "SELECT COUNT(*) FROM checked_edge").fetchone()[0], 2)

    def test_counterexample_witness_and_scope(self):
        a, b = self._two_decls()
        x = _ixe.add_counterexample(self.conn, a, b, {"x": 1, "y": 2},
                                   "finite", owner="math")
        y = _ixe.add_counterexample(self.conn, a, b, {"x": 9},
                                   "finite", owner="math")
        z = _ixe.add_counterexample(self.conn, a, b, {"x": 1, "y": 2},
                                   "bounded-3", owner="math")
        self.assertEqual(len({x, y, z}), 3)
        self.assertEqual(_ixe.add_counterexample(
            self.conn, a, b, {"y": 2, "x": 1}, "finite", owner="math"), x)
        self.assertEqual(self.conn.execute(
            "SELECT COUNT(*) FROM counterexample").fetchone()[0], 3)

    def _derived(self, a, b):
        law = _ixe.add_law_candidate(self.conn, a, "classifier", {"n": 1})
        edge = _ixe.add_checked_edge(self.conn, a, b, "equal", "t", "env")
        cex = _ixe.add_counterexample(self.conn, b, a, {"x": 1}, "finite")
        return law, edge, cex

    def _stale_flags(self):
        return {t: [r[0] for r in self.conn.execute(
                    f"SELECT stale FROM {t} ORDER BY id")]
                for t in ("law_candidate", "checked_edge", "counterexample")}

    def test_invalidation_propagates_to_derived(self):
        build = _ixb.upsert_module_build(self.conn, "A", source_sha256="s")
        _ixb.ingest_records(self.conn, [rec("A.f")], module_build_id=build)
        _ixb.ingest_records(self.conn, [rec("B.g", module="B"),
                                       rec("C.h", module="C")])
        a, b, c = [x["id"] for x in _ixb.query_declarations(self.conn)]
        self._derived(a, b)          # law on A, edge A->B, cex B->A
        self._derived(c, c)          # unrelated, must stay active
        self.assertEqual(_ixb.invalidate_module(self.conn, "A"), 1)
        flags = self._stale_flags()
        for table, vals in flags.items():
            self.assertEqual(vals, [1, 0], table)

    def test_invalidate_build_propagates_to_derived(self):
        build = _ixb.upsert_module_build(self.conn, "D", source_sha256="s")
        _ixb.ingest_records(self.conn, [rec("D.f", module="D")],
                           module_build_id=build)
        _ixb.ingest_records(self.conn, [rec("E.g", module="E")])
        d, e = [x["id"] for x in _ixb.query_declarations(self.conn)]
        self._derived(d, e)
        self.assertEqual(_ixb.invalidate_build(self.conn, build), 1)
        for vals in self._stale_flags().values():
            self.assertEqual(vals, [1])
        self.assertEqual([x["name"] for x in
                          _ixb.query_declarations(self.conn)], ["E.g"])

    def test_reingest_identical_after_stale_active_replacement(self):
        build = _ixb.upsert_module_build(self.conn, "A", source_sha256="s")
        r = rec()
        _ixb.ingest_records(self.conn, [r], module_build_id=build)
        old_id = _ixb.query_declarations(self.conn)[0]["id"]
        _ixb.invalidate_module(self.conn, "A")
        self.assertEqual(_ixb.query_declarations(self.conn), [])
        # Default evidence_version (1), same build: must insert active row.
        s = _ixb.ingest_records(self.conn, [r], module_build_id=build)
        self.assertEqual((s["inserted"], s["deduped"]), (1, 0))
        active = _ixb.query_declarations(self.conn)
        self.assertEqual(len(active), 1)
        self.assertNotEqual(active[0]["id"], old_id)
        self.assertEqual(active[0]["evidence_version"], 1)
        self.assertEqual(active[0]["stale"], 0)
        all_rows = _ixb.query_declarations(self.conn, include_stale=True)
        self.assertEqual(len(all_rows), 2)  # stale evidence retained
        # And the active replacement dedups normally thereafter.
        s = _ixb.ingest_records(self.conn, [r], module_build_id=build)
        self.assertEqual(s["deduped"], 1)

if __name__ == "__main__":
    unittest.main()
