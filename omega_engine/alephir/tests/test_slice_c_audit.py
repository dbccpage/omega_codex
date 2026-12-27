"""Slice C audit regressions: inventory header grammar + evaluate witnesses.

Inventory expectations are Lean 4.35 header grammar, checked against
the toolchain and against real omega_codex headers at fa4ba63e
(``import Aleph.«0.0.0.0.2.Reports»``; ``module`` + ``public import``
in fm/lean/Math).  Syntactic extraction only: nothing here claims
elaboration or compilation.  AuthorityEffect: None.
"""
import json
import os
import sqlite3
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from aleph_ir.domain import detect_laws as _dl
from aleph_ir.domain import detect_records as _drec
from aleph_ir.domain.evaluate_records import Decl, Edge  # noqa: E402
from aleph_ir.domain.evaluate_methods import decl_role_witnesses, decl_roles, law_roles, law_witnesses, method_normalized_tree
from aleph_ir.domain.evaluate_scoring import evaluate, markdown_table
from aleph_ir.domain.evaluate_synthetic import synthetic_corpus
from aleph_ir.domain.module_identity import IMPORT_PARSER_VERSION, parse_import_facts  # noqa: E402
from aleph_ir.infrastructure.inventory_store import Inventory


class TestHeaderGrammar(unittest.TestCase):
    def facts(self, text):
        return parse_import_facts(text)

    def test_real_repo_headers(self):
        # fm/lean/Aleph/0.0.0.0.3.Obstruction.lean @ fa4ba63e
        self.assertEqual(
            self.facts("import Aleph.«0.0.0.0.2.Reports»\n\n"
                       "/-! module doc -/\nnamespace Aleph\n"),
            (["Aleph.«0.0.0.0.2.Reports»"], {}, 0))
        # fm/lean/Math/Basic.lean shape: module + public imports
        targets, mods, anomalies = self.facts(
            "module\n\npublic import Architect\n"
            "public import InfinityCosmos.ForMathlib.AlgebraicTopology."
            "SimplicialCategory.Cotensors\n\n@[expose] public section\n")
        self.assertEqual(anomalies, 0)
        self.assertEqual(len(targets), 2)
        self.assertEqual(mods[targets[0]], ["public"])

    def test_bom_anomaly_crlf_accepted(self):
        # Lean 4.35 rejects BOM and isolated CR; CRLF is accepted.
        self.assertEqual(self.facts("\ufeffimport A.One\ntheorem t:=1\n"),
                         (["A.One"], {}, 1))
        self.assertEqual(
            self.facts("import A.One\r\nimport B.Two\r\ntheorem t:=1\r\n"),
            (["A.One", "B.Two"], {}, 0))

    def test_same_line_and_multiline_imports(self):
        self.assertEqual(
            self.facts("import A.One import B.Two\ntheorem t:=1\n"),
            (["A.One", "B.Two"], {}, 0))  # no phantom "import" target
        self.assertEqual(
            self.facts("import\n  A.One\nimport B.Two\ntheorem t:=1\n"),
            (["A.One", "B.Two"], {}, 0))
        self.assertEqual(
            self.facts("prelude import A.One\ntheorem t:=1\n"),
            (["A.One"], {}, 0))
        self.assertEqual(
            self.facts("module public import A.One\ntheorem t:=1\n"),
            (["A.One"], {"A.One": ["public"]}, 0))

    def test_malformed_headers_anomaly(self):
        cases = [
            "import A.One B.Two\ntheorem t:=1\n",       # one name/import
            "import A.One\n  B.Two\ntheorem t:=1\n",    # continuation
            "module Foo\nimport A.One\n",               # junk after module
            "module\nimport all\ntheorem t:=1\n",       # all, no target
            "module\nmeta public import A.One\n",       # modifier order
            "prelude\nmodule\nimport A.One\n",          # prelude first
            "import A.One; import B.Two\n",             # semicolon
            "import Aleph.«unterminated\nimport B.Two\n",
        ]
        for text in cases:
            with self.subTest(text=text):
                self.assertGreaterEqual(self.facts(text)[2], 1)
        self.assertEqual(self.facts(cases[0])[0], ["A.One"])
        self.assertEqual(self.facts(cases[3])[0], [])

    def test_unterminated_comment_anomaly(self):
        self.assertEqual(
            self.facts("import A.One\n/- never closed\nimport B.Two\n"),
            (["A.One"], {}, 1))
        self.assertEqual(self.facts("/- never\nimport A.One\n"),
                         ([], {}, 1))

    def test_comments_quoted_and_doc_boundaries(self):
        # Nested comments and quoted-identifier markers.
        self.assertEqual(
            self.facts("/- a /- b -/ import Phantom.X -/ "
                       "import Aleph.«a--b»\n"
                       "import Aleph.«c/-d» -- trailing\ntheorem t:=1\n"),
            (["Aleph.«a--b»", "Aleph.«c/-d»"], {}, 0))
        # Plain/line comments may sit between imports; doc comments
        # are commands and end the header (Lean 4.35).
        self.assertEqual(
            self.facts("import A.One\n/- plain -/\n-- line\n"
                       "import B.Two\ntheorem t:=1\n")[0],
            ["A.One", "B.Two"])
        self.assertEqual(
            self.facts("import A.One\n/-! doc -/\nimport B.Two\n"),
            (["A.One"], {}, 0))
        self.assertEqual(
            self.facts("/-- doc -/\nimport A.One\n"), ([], {}, 0))

    def test_false_imports_in_bodies_and_strings(self):
        self.assertEqual(
            self.facts("import A.One\ndef s := \"import Phantom.X\"\n"
                       "def t := \"\"\"\nimport Phantom.Y\n\"\"\"\n"),
            (["A.One"], {}, 0))
        # Side scan: strings (with escapes) hide comment markers and
        # import-shaped text; real side imports still record.
        self.assertEqual(
            parse_import_facts(
                'x = "/-"\nimport Side.One\n'
                'y = "a \\" import Phantom.X"\nimport Side.Two\n',
                lean_header_only=False),
            (["Side.One", "Side.Two"], {}, 0))


class TestParserVersionAndAnomalyClosure(unittest.TestCase):
    def _tree(self, files):
        tmp = tempfile.mkdtemp()
        for rel, text in files.items():
            path = os.path.join(tmp, rel)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8", newline="") as fh:
                fh.write(text)
        return tmp

    def test_anomaly_makes_closure_incomplete(self):
        tmp = self._tree({
            "A.lean": "\ufeffimport B\ndef a := 1\n",
            "B.lean": "def b := 2\n",
            "C.lean": "import B\ndef c := 3\n",
        })
        inv = Inventory(os.path.join(tmp, "inv.db"))
        stats = inv.scan(tmp)
        rec = inv.get("A.lean")
        self.assertEqual(rec.import_parse_anomalies, 1)
        self.assertEqual(rec.import_parser_version, IMPORT_PARSER_VERSION)
        self.assertEqual(rec.closure_status, "incomplete")
        self.assertIn("import-parse-anomaly",
                      rec.closure_incomplete_reasons)
        self.assertEqual(rec.closure_certificate, "")
        self.assertEqual(inv.get("C.lean").closure_status, "complete")
        self.assertEqual(stats["import_parser_version"],
                         IMPORT_PARSER_VERSION)
        self.assertIn("not elaborator-verified",
                      stats["import_extraction"])
        inv.close()

    def test_parser_version_change_invalidates_resume(self):
        tmp = self._tree({"A.lean": "import B\ndef a := 1\n",
                          "B.lean": "def b := 2\n"})
        db = os.path.join(tmp, "inv.db")
        inv = Inventory(db)
        inv.scan(tmp)
        inv.mark("A.lean", compile_status="ok")
        self.assertEqual(inv.scan(tmp)["skipped"], 2)
        # Simulate a record stored under an older parser grammar.
        conn = sqlite3.connect(db)
        row = conn.execute(
            "SELECT record_json FROM inventory_state WHERE path='A.lean'"
        ).fetchone()
        data = json.loads(row[0])
        data["import_parser_version"] = "import-parser/v1"
        conn.execute(
            "UPDATE inventory_state SET record_json=? WHERE path='A.lean'",
            (json.dumps(data),))
        conn.commit()
        conn.close()
        stats = inv.scan(tmp, batch=0)
        self.assertEqual(stats["invalidated"], 1)
        rec = inv.get("A.lean")
        self.assertTrue(rec.stale)
        self.assertIn("import_parser_version", rec.stale_reason)
        self.assertEqual(rec.compile_status, "not_attempted")
        inv.close()


def _nm(dotted):
    out = None
    for part in dotted.split("."):
        out = [out, part]
    return out


def _c(dotted):
    return ["c", _nm(dotted), []]


def _app(head, *args):
    for arg in args:
        head = ["@", head, arg]
    return head


def _pi(dom, body):
    return ["pi", 0, dom, body]


def _v(i):
    return ["v", i]


_X = _c("X")


def _eq(lhs, rhs):
    return _app(_c("Eq"), _X, lhs, rhs)


SHAPES = {
    "binary_transport": _pi(_X, _pi(_X, _eq(
        _app(_c("combine"), _app(_c("norm"), _v(1)),
             _app(_c("norm"), _v(0))),
        _app(_c("norm"), _app(_c("append"), _v(1), _v(0)))))),
    "binary_transport_rev": _pi(_X, _pi(_X, _eq(
        _app(_c("norm"), _app(_c("append"), _v(1), _v(0))),
        _app(_c("combine"), _app(_c("norm"), _v(1)),
             _app(_c("norm"), _v(0)))))),
    "round_trip": _pi(_X, _eq(
        _app(_c("decode"), _app(_c("norm"), _v(0))), _v(0))),
    "readout_recovery": _pi(_X, _eq(
        _app(_c("decode"), _app(_c("norm"), _v(0))),
        _app(_c("labels"), _v(0)))),
    "idempotence": _pi(_X, _eq(
        _app(_c("norm"), _app(_c("norm"), _v(0))),
        _app(_c("norm"), _v(0)))),
    "readout_invariance": _pi(_X, _eq(
        _app(_c("labels"), _app(_c("norm"), _v(0))),
        _app(_c("labels"), _v(0)))),
    "classifier": _pi(_X, _pi(_X, _app(
        _c("Iff"),
        _eq(_app(_c("norm"), _v(1)), _app(_c("norm"), _v(0))),
        _app(_c("E"), _v(1), _v(0))))),
}


class TestEvaluateWitnesses(unittest.TestCase):
    def test_binary_transport_reachable_both_orientations(self):
        for name in ("binary_transport", "binary_transport_rev"):
            self.assertIn(("binary_transport", "norm"),
                          law_roles(SHAPES[name]))

    def test_reconstruction_identity_only(self):
        self.assertIn(("round_trip", "norm"),
                      law_roles(SHAPES["round_trip"]))
        self.assertNotIn(("round_trip", "norm"),
                         law_roles(SHAPES["readout_recovery"]))

    def test_evaluate_agrees_with_direct_detect(self):
        for name, ty in SHAPES.items():
            with self.subTest(shape=name):
                direct = _dl.detect_laws([_drec.Record(
                    "f.lean", "Thm." + name, "theorem", 2, ty,
                    group="Aleph", module="M")])
                expected = []
                for hit in direct:
                    if hit.pilot_role is None:
                        continue
                    if hit.law == "reconstruction" and \
                            hit.extra.get("recovered") != "identity":
                        continue
                    pair = (hit.pilot_role, hit.operation)
                    if pair not in expected:
                        expected.append(pair)
                self.assertEqual(
                    law_roles(ty, name="Thm." + name, file="f.lean",
                              universes=2, module="M", group="Aleph"),
                    expected)

    def test_metadata_preserved_on_witnesses(self):
        [witness] = law_witnesses(
            SHAPES["round_trip"], name="A.norm_round_trip",
            file="Aleph/A.lean", universes=3, module="Aleph.A",
            group="Aleph")
        self.assertEqual(witness["theorem"], "A.norm_round_trip")
        self.assertEqual(witness["file"], "Aleph/A.lean")
        self.assertEqual(witness["universe_count"], 3)
        self.assertEqual(witness["decoder"], "decode")
        self.assertEqual(witness["confidence"], "syntactic-lead")
        self.assertEqual(witness["module"], "Aleph.A")
        self.assertEqual(witness["group"], "Aleph")

    def test_distinct_witnesses_do_not_collapse(self):
        def decl(name, kind, ty):
            return Decl("f/" + name, name, kind, 1, ty, None, "Aleph",
                        module="M")
        decls = [
            decl("A.norm", "def", _pi(_X, _X)),
            decl("A.round1", "theorem", SHAPES["round_trip"]),
            decl("A.round2", "theorem", _pi(_X, _eq(
                _app(_c("decode2"), _app(_c("norm"), _v(0))), _v(0)))),
        ]
        witnesses = decl_role_witnesses(decls)[decls[0].identity]
        self.assertEqual(
            {(w["theorem"], w["decoder"]) for w in witnesses},
            {("A.round1", "decode"), ("A.round2", "decode2")})
        # The role projection collapses by design, and says so.
        self.assertEqual(decl_roles(decls)[decls[0].identity],
                         {"round_trip"})

    def test_role_aggregation_by_identity_not_display_name(self):
        def decl(file, name, kind, ty, module):
            return Decl(file, name, kind, 1, ty, None, "Aleph",
                        module=module)
        qualified = _pi(_X, _eq(
            _app(_c("decode"), _app(_c("A.norm"), _v(0))), _v(0)))
        a1 = decl("Aleph/A.lean", "A.norm", "def", _pi(_X, _X), "Aleph.A")
        a2 = decl("Aleph/A2.lean", "A.norm", "def", _pi(_X, _X),
                  "Aleph.A2")
        b = decl("Aleph/B.lean", "B.norm", "def", _pi(_X, _X), "Aleph.B")
        thms = [decl("Aleph/T1.lean", "A.rt", "theorem", qualified,
                     "Aleph.T1"),
                decl("Aleph/T2.lean", "A.rt", "theorem", qualified,
                     "Aleph.T2")]
        witnesses = decl_role_witnesses([a1, a2, b] + thms)
        # A.norm's theorem does not credit B.norm (last component).
        self.assertNotIn(b.identity, witnesses)
        # Same-named A.norm identities aggregate separately; the two
        # same-named theorems in different modules/files both count.
        for target in (a1, a2):
            got = witnesses[target.identity]
            self.assertEqual({(w["file"], w["module"]) for w in got},
                             {("Aleph/T1.lean", "Aleph.T1"),
                              ("Aleph/T2.lean", "Aleph.T2")})
            self.assertTrue(all(
                w["decl_identity"] == list(target.identity) for w in got))
        # Ambiguous unqualified operation credits none.
        unqualified = [a1, b, decl("Aleph/T.lean", "A.rt", "theorem",
                                   SHAPES["round_trip"], "Aleph.T")]
        self.assertEqual(decl_role_witnesses(unqualified), {})

    def test_same_name_distinct_identity_is_candidate(self):
        ty, body = _pi(_X, _X), ["lam", 0, _X, _v(0)]
        d1 = Decl("Aleph/A.lean", "X.norm", "def", 0, ty, body, "Aleph",
                  module="Aleph.A")
        d2 = Decl("Math/B.lean", "X.norm", "def", 0, ty, body, "Math",
                  module="Math.B")
        res = method_normalized_tree([d1, d2], [d1])
        self.assertEqual(res.candidates["X.norm"], ["X.norm"])
        report = evaluate([d1, d2], [Edge("X.norm", "X.norm", "RFL")])
        self.assertEqual(report["ambiguous_query_names"], ["X.norm"])

    def test_shape_is_not_verification_wording(self):
        decls, gt, verification = synthetic_corpus(0)
        report = evaluate(decls, gt, verification)
        self.assertEqual(report["shape_evidence_class"], "syntactic-lead")
        self.assertIs(report["shape_is_verification"], False)
        typed = report["methods"]["typed-law"]
        self.assertIn("not verification", typed["evidence_basis"])
        self.assertEqual(typed["ground_truth_hits_first10"],
                         typed["verified_hits_first10"])
        recorded = report["methods"]["recorded-evidence"]
        self.assertEqual(recorded["candidate_basis"], "recorded-evidence")
        self.assertEqual(recorded["promoted_current_replay"], 0)
        self.assertGreater(recorded["promoted_recorded_only"], 0)
        # Complete evidence, full-manifest env match, replayed:
        # counts as current replay, not recorded-only.
        from aleph_ir.domain.schemas import FULL_ENVIRONMENT_KIND
        edge = Edge("A.SigEq", "B.SigEq", "RFL", "4.35.0",
                    proposition="p", contract="c", proof_artifact="a",
                    environment="env1",
                    environment_kind=FULL_ENVIRONMENT_KIND,
                    replayed=True)
        recorded = evaluate(
            decls, gt, [edge], expected_environment="env1",
            expected_environment_kind=FULL_ENVIRONMENT_KIND
        )["methods"]["recorded-evidence"]
        self.assertEqual(recorded["promoted_current_replay"], 1)
        self.assertEqual(recorded["promoted_recorded_only"], 0)
        self.assertIn("1 promoted on current replay",
                      recorded["evidence_basis"])
        self.assertIn("recorded evidence only",
                      recorded["evidence_basis"])
        self.assertEqual(typed["candidate_basis"], "syntactic-lead")
        self.assertEqual(typed["promoted_current_replay"], 0)
        self.assertNotIn("verified hits", markdown_table(report))
        self.assertIn("ground truth hits", markdown_table(report))

    def test_replayed_promotion_separated_from_recorded(self):
        decls, gt, _ = synthetic_corpus(0)
        # No environment supplied: replayed flag alone is not
        # current-replay level, so nothing counts as replayed.
        ver = [Edge(e.left, e.right, e.evidence, "4.35.0",
                    replayed=True) for e in gt if e.evidence == "RFL"]
        recorded = evaluate(decls, gt, ver)["methods"]["recorded-evidence"]
        self.assertEqual(recorded["promoted_current_replay"], 0)
        self.assertGreater(recorded["promoted_recorded_only"], 0)
        # Complete evidence, full-manifest env match, replayed:
        # counts as current replay, not recorded-only.
        from aleph_ir.domain.schemas import FULL_ENVIRONMENT_KIND
        edge = Edge("A.SigEq", "B.SigEq", "RFL", "4.35.0",
                    proposition="p", contract="c", proof_artifact="a",
                    environment="env1",
                    environment_kind=FULL_ENVIRONMENT_KIND,
                    replayed=True)
        recorded = evaluate(
            decls, gt, [edge], expected_environment="env1",
            expected_environment_kind=FULL_ENVIRONMENT_KIND
        )["methods"]["recorded-evidence"]
        self.assertEqual(recorded["promoted_current_replay"], 1)
        self.assertEqual(recorded["promoted_recorded_only"], 0)
        self.assertIn("1 promoted on current replay",
                      recorded["evidence_basis"])


if __name__ == "__main__":
    unittest.main()
