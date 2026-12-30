"""Phase 10 (TARGET 010): blind replay of AlephIR records in a fresh Lean environment.

AuthorityEffect: None.

Live tests over ``Aleph.«0.0.0.0.1.Mark»``: export, held-out oracle written
from the module's own ``.olean``, then ``aleph-blind-replay replay`` with only
``Init`` imported and the target ``.olean`` unreachable.  Each adversarial case
of TARGET 010 is a test: target artifact reachable, target module imported,
missing upstream constant, missing / undeclared universe parameter, flipped
binder annotation, tampered proof, axiom smuggled into the closure, ambiguous
or disagreeing names, erased ``mdata``.  Needs ``lean`` 4.35 on PATH and
``lake build aleph-export-ir aleph-blind-replay 'Aleph.«0.0.0.0.1.Mark»'`` in
``fm/lean``.
"""
from __future__ import annotations

import copy
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
LEAN_DIR = REPO / "fm" / "lean"
LIB = LEAN_DIR / ".lake" / "build" / "lib" / "lean"
EXPORT = LEAN_DIR / ".lake" / "build" / "bin" / "aleph-export-ir"
REPLAY = LEAN_DIR / ".lake" / "build" / "bin" / "aleph-blind-replay"
MODULE = "Aleph.«0.0.0.0.1.Mark»"
OLEAN = LIB / "Aleph" / "0.0.0.0.1.Mark.olean"
TARGET = "Aleph.Mark.only_read"
READY = bool(shutil.which("lean")) and EXPORT.exists() and REPLAY.exists() and OLEAN.exists()


def _export(*flags: str) -> list[dict]:
    p = subprocess.run([str(EXPORT), "--pairs", MODULE, str(OLEAN), *flags],
                       capture_output=True, text=True, check=True)
    return [json.loads(l) for l in p.stdout.splitlines() if l.strip()]


def _write(path: Path, recs: list[dict]) -> Path:
    path.write_text("".join(json.dumps(r) + "\n" for r in recs))
    return path


@unittest.skipUnless(READY, "needs lean 4.35 on PATH and the Phase 10 Lean executables built")
class BlindReplayPhase10(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = Path(tempfile.mkdtemp(prefix="p10-"))
        cls.full = _export("--include-proofs", "--include-internal", "--structured-names")
        cls.records = _write(cls.tmp / "mark.jsonl", cls.full)
        cls.oracle = cls.tmp / "mark.oracle.json"
        p = subprocess.run([str(REPLAY), "oracle", "--module", MODULE, "--olean", str(OLEAN),
                            "--records", str(cls.records), "--out", str(cls.oracle)],
                           capture_output=True, text=True)
        cls.oracle_summary = json.loads(p.stdout)
        cls.oracle_rc = p.returncode

    @classmethod
    def tearDownClass(cls) -> None:
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def replay(self, records: Path | None = None, target: str = TARGET, proof: str = "statement",
               imports: tuple[str, ...] = ("Init",), oracle: bool = True, extra: list[str] | None = None):
        args = [str(REPLAY), "replay", "--records", str(records or self.records), "--target", target,
                "--proof", proof]
        for i in imports:
            args += ["--import", i]
        if oracle:
            args += ["--oracle", str(self.oracle)]
        args += extra or []
        p = subprocess.run(args, capture_output=True, text=True)
        return p.returncode, json.loads(p.stdout)

    def mutated(self, name: str, fn) -> Path:
        recs = copy.deepcopy(self.full)
        hit = [r for r in recs if r["name"] == name]
        self.assertEqual(len(hit), 1, name)
        fn(hit[0])
        return _write(self.tmp / f"mut-{abs(hash((name, id(fn))))}.jsonl", recs)

    # --- oracle: the decoder is exact on the whole module ---

    def test_oracle_rebuilds_every_record_exactly(self) -> None:
        s = self.oracle_summary
        self.assertEqual(self.oracle_rc, 0, s)
        self.assertEqual(s["mismatches"], [])
        self.assertEqual(s["type_exact"], s["records"])
        self.assertEqual(s["body_exact"], s["body_checked"])
        self.assertGreater(s["records"], 100)
        self.assertEqual(s["refusals"], {})

    def test_default_records_refuse_ambiguous_hygienic_binder_names(self) -> None:
        recs = _write(self.tmp / "default.jsonl", _export("--include-proofs"))
        out = self.tmp / "default.oracle.json"
        p = subprocess.run([str(REPLAY), "oracle", "--module", MODULE, "--olean", str(OLEAN),
                            "--records", str(recs), "--out", str(out)], capture_output=True, text=True)
        s = json.loads(p.stdout)
        self.assertEqual(s["mismatches"], [], "an ambiguous name must be refused, never guessed")
        self.assertGreater(s["refusals"].get("binder-name-ambiguous", 0), 0)
        rc, j = self.replay(records=recs)
        self.assertEqual((rc, j["refusal"]), (2, "binder-name-ambiguous"))

    def test_default_export_is_unchanged_by_structured_names_flag(self) -> None:
        plain = _export("--include-proofs")
        with_names = _export("--include-proofs", "--structured-names")
        self.assertEqual(len(plain), len(with_names))
        for a, b in zip(plain, with_names):
            b = dict(b)
            self.assertIn("structured_names", b)
            b.pop("structured_names")
            self.assertEqual(a, b)

    # --- the acceptance test ---

    def test_only_read_statement_blind(self) -> None:
        rc, j = self.replay()
        self.assertEqual(rc, 0, j)
        self.assertEqual(j["verdict"], "blind-statement-verified")
        self.assertEqual(j["target_proof"], "none", "statement mode checks no proof")
        self.assertFalse(j["target_olean_reachable"])
        self.assertFalse(j["target_module_loaded"])
        self.assertEqual(j["oracle"], "matched")
        self.assertEqual(j["imports"], ["Init"])
        self.assertTrue(set(j["axioms"]) <= {"propext", "Quot.sound", "Classical.choice"})

    def test_only_read_archive_proof_blind(self) -> None:
        rc, j = self.replay(proof="archive")
        self.assertEqual((rc, j["verdict"]), (0, "blind-replay-verified"), j)
        self.assertIn("Aleph.Mark.token_unique", [r["name"] for r in j["replayed"]])

    def test_only_read_replacement_proof_blind(self) -> None:
        good = self.tmp / "good.lean"
        good.write_text("fun r h X a => h _ X a id\n")
        rc, j = self.replay(proof=f"term-file:{good}")
        self.assertEqual((rc, j["verdict"]), (0, "blind-replay-verified"), j)
        # the replacement proof uses no in-module theorem
        self.assertNotIn("Aleph.Mark.token_unique", [r["name"] for r in j["replayed"]])
        bad = self.tmp / "bad.lean"
        bad.write_text("fun r h X a => rfl\n")
        rc, j = self.replay(proof=f"term-file:{bad}")
        self.assertEqual((rc, j["refusal"]), (2, "target-rejected"))
        self.assertIn("Type mismatch", j["detail"])

    def test_only_read_tactic_proof_blind(self) -> None:
        tac = self.tmp / "tac.lean"
        tac.write_text("by intro r h X a; exact h _ X a id\n")
        rc, j = self.replay(proof=f"term-file:{tac}")
        self.assertEqual((rc, j["verdict"]), (0, "blind-replay-verified"), j)
        # a failing tactic is refused by name, never carried as `sorryAx`
        bad = self.tmp / "tac_bad.lean"
        bad.write_text("by simp\n")
        rc, j = self.replay(proof=f"term-file:{bad}")
        self.assertEqual((rc, j["refusal"]), (2, "target-rejected"), j)
        self.assertIn("replacement-proof-elab-error", j["detail"])

    def test_target_named_by_its_record_string(self) -> None:
        # a macro-scoped name's string does not read back (the module
        # component `0.0.0.0.1.Mark` prints like five numeric components);
        # the exact record string picks the record and its structured name
        hyg = "Aleph.Mark.only_read._@.Aleph.0.0.0.0.1.Mark._hyg.3"

        def nm(cs):
            n = None
            for c in cs:
                n = [n, c]
            return n
        a = nm(["Aleph", "Mark", "only_read", "_@", "Aleph", "0.0.0.0.1.Mark", "_hyg", 3])
        b = nm(["Aleph", "Mark", "only_read", "_@", "Aleph", 0, 0, 0, 0, 1, "Mark", "_hyg", 3])

        def rename(r):
            r["name"] = hyg
            r["structured_names"]["name"] = a
        recs = self.mutated(TARGET, rename)
        rc, j = self.replay(records=recs, target=hyg, proof="archive", oracle=False)
        self.assertEqual((rc, j["verdict"]), (3, "blind-replay-kernel-checked-no-oracle"), j)
        # two records, two names, one string: refused, never guessed
        both = [json.loads(line) for line in recs.read_text().splitlines()]
        twin = copy.deepcopy(next(r for r in both if r["name"] == hyg))
        twin["structured_names"]["name"] = b
        dup = _write(self.tmp / "twin.jsonl", both + [twin])
        rc, j = self.replay(records=dup, target=hyg, proof="archive", oracle=False)
        self.assertEqual((rc, j["refusal"]), (2, "target-name-ambiguous"), j)

    def test_batch_receipts_equal_single_receipts(self) -> None:
        names = [r["name"] for r in self.full][:25] + [TARGET, "Aleph.Mark.no_such_constant"]
        tf = self.tmp / "targets.txt"
        tf.write_text("".join(n + "\n" for n in names))
        args = [str(REPLAY), "replay", "--records", str(self.records), "--proof", "archive",
                "--import", "Init", "--oracle", str(self.oracle)]
        p = subprocess.run(args + ["--targets-file", str(tf)], capture_output=True, text=True)
        batch = p.stdout.splitlines()
        self.assertEqual(p.returncode, 2, "the worst exit code wins")
        self.assertEqual(len(batch), len(names))
        for n, line in zip(names, batch):
            q = subprocess.run(args + ["--target", n], capture_output=True, text=True)
            self.assertEqual(line, q.stdout.strip(), n)
        self.assertEqual(json.loads(batch[-1])["refusal"], "target-not-in-records")

    def test_every_mark_declaration_replays_blind(self) -> None:
        names = [r["name"] for r in self.full]
        failures = {}
        for n in names:
            rc, j = self.replay(target=n, proof="archive")
            if rc != 0:
                failures[n] = j.get("refusal") or j.get("verdict")
        self.assertEqual(failures, {})

    # --- adversarial counterexamples of TARGET 010 ---

    def test_reachable_target_olean_is_refused(self) -> None:
        rc, j = self.replay(extra=["--search-path", str(LIB)])
        self.assertEqual((rc, j["refusal"]), (2, "target-olean-reachable"))

    def test_importing_the_target_module_is_refused(self) -> None:
        rc, j = self.replay(imports=("Init", MODULE))
        self.assertEqual((rc, j["refusal"]), (2, "target-module-imported"))

    def test_missing_upstream_constant_is_refused(self) -> None:
        recs = [r for r in self.full if r["name"] != "Aleph.PreMark.Read"]
        rc, j = self.replay(records=_write(self.tmp / "noread.jsonl", recs))
        self.assertEqual((rc, j["refusal"]), (2, "missing-upstream-constant"))
        self.assertIn("Aleph.PreMark.Read", j["detail"])

    def test_dropped_universe_parameter_is_refused(self) -> None:
        name = next(r["name"] for r in self.full
                    if r["level_params"] and r["kind"] in ("def", "theorem") and '["u", 0]' in json.dumps(r["type_tree"]))

        def drop(r):
            r["level_params"] = []
            r["structured_names"]["level_params"] = []
        rc, j = self.replay(records=self.mutated(name, drop), target=name)
        self.assertEqual((rc, j["refusal"]), (2, "universe-out-of-range"), j)

    def test_undeclared_universe_parameter_is_refused(self) -> None:
        name = next(r["name"] for r in self.full
                    if r["level_params"] and r["kind"] in ("def", "theorem") and '["u", 0]' in json.dumps(r["type_tree"]))

        def swap(r):
            r["type_tree"] = json.loads(json.dumps(r["type_tree"]).replace('["u", 0]', '["param", [null, "v"]]'))
        rc, j = self.replay(records=self.mutated(name, swap), target=name)
        self.assertEqual((rc, j["refusal"]), (2, "undeclared-universe-param"), j)

    def test_flipped_binder_annotation_needs_the_oracle(self) -> None:
        def flip(r):
            assert r["type_tree"][0] == "pi" and r["type_tree"][1] == 0
            r["type_tree"][1] = 1
        recs = self.mutated(TARGET, flip)
        rc, j = self.replay(records=recs)
        self.assertEqual((rc, j["verdict"], j["refusal"]), (2, "refused", "oracle-mismatch"), j)
        rc, j = self.replay(records=recs, oracle=False)
        # the kernel accepts an implicit binder; without an oracle nothing is verified
        self.assertEqual((rc, j["verdict"]), (3, "blind-replay-kernel-checked-no-oracle"))

    def test_tampered_proof_is_rejected_by_the_kernel(self) -> None:
        other = next(r for r in self.full if r["name"] == "Aleph.Mark.token_unique")

        def swap(r):
            r["body_tree"] = other["body_tree"]
            r["body_binders"] = other["body_binders"]
            r["structured_names"]["body_binders"] = other["structured_names"]["body_binders"]
            r["tree_stats"]["body"] = other["tree_stats"]["body"]
        rc, j = self.replay(records=self.mutated(TARGET, swap), proof="archive")
        self.assertEqual((rc, j["refusal"]), (2, "target-rejected"), j)

    def test_tampered_dependency_proof_is_rejected_by_the_kernel(self) -> None:
        # the kernel check of an in-module dependency is synchronous: a wrong
        # proof of `token_unique` stops the replay of the target that uses it
        other = next(r for r in self.full if r["kind"] == "theorem" and r["name"] != "Aleph.Mark.token_unique"
                     and r["name"] != TARGET)

        def swap(r):
            r["body_tree"] = other["body_tree"]
            r["body_binders"] = other["body_binders"]
            r["structured_names"]["body_binders"] = other["structured_names"]["body_binders"]
            r["tree_stats"]["body"] = other["tree_stats"]["body"]
        rc, j = self.replay(records=self.mutated("Aleph.Mark.token_unique", swap), proof="archive")
        self.assertEqual((rc, j["refusal"]), (2, "kernel-rejected-dependency"), j)

    def test_axiom_in_closure_is_refused(self) -> None:
        def to_axiom(r):
            r["kind"] = "axiom"
            r["body_status"] = "not-applicable"
            r["body_tree"] = None
        rc, j = self.replay(records=self.mutated("Aleph.Mark.token", to_axiom))
        self.assertEqual((rc, j["refusal"]), (2, "kind-not-replayable"))

    def test_disagreeing_structured_binder_name_is_refused(self) -> None:
        def rename(r):
            r["structured_names"]["type_binders"][0] = [None, "s"]
        rc, j = self.replay(records=self.mutated(TARGET, rename))
        self.assertEqual((rc, j["refusal"]), (2, "binder-name-disagrees"))

    def test_erased_mdata_is_refused(self) -> None:
        def mark(r):
            r["tree_stats"]["type"]["mdata_erased"] = 1
        rc, j = self.replay(records=self.mutated(TARGET, mark))
        self.assertEqual((rc, j["refusal"]), (2, "mdata-erased"))

    def test_archive_statement_correspondence(self) -> None:
        rec = next(r for r in self.full if r["name"] == TARGET)
        good = self.tmp / "stmts.jsonl"
        good.write_text(json.dumps({"name": TARGET, "level_count": 0, "type_tree": rec["type_tree"]}) + "\n")
        rc, j = self.replay(extra=["--statement-from", str(good)])
        self.assertEqual((rc, j["verdict"]), (0, "blind-statement-verified"), j)
        self.assertEqual(j["statement_source"], "archive-entry")
        self.assertEqual(j["statement_correspondence"], "modulo binder and universe names")
        # the archive statement with a proof written blind: the full M3 path
        proof = self.tmp / "m3.lean"
        proof.write_text("fun r h X a => h _ X a id\n")
        rc, j = self.replay(extra=["--statement-from", str(good)], proof=f"term-file:{proof}")
        self.assertEqual((rc, j["verdict"], j["target_proof"]), (0, "blind-replay-verified", "replacement-term"), j)
        tree = copy.deepcopy(rec["type_tree"])
        tree[1] = 1
        bad = self.tmp / "stmts_bad.jsonl"
        bad.write_text(json.dumps({"name": TARGET, "level_count": 0, "type_tree": tree}) + "\n")
        rc, j = self.replay(extra=["--statement-from", str(bad)])
        self.assertEqual((rc, j["refusal"]), (2, "oracle-mismatch"))
        # the archive statement proved by the record's proof term
        rc, j = self.replay(extra=["--statement-from", str(good)], proof="archive")
        self.assertEqual((rc, j["verdict"], j["target_proof"]), (0, "blind-replay-verified", "archive-term"), j)
        # a flipped binder annotation: the kernel ignores binder info, so the
        # same proof term still checks; only the oracle comparison refuses it
        rc, j = self.replay(extra=["--statement-from", str(bad)], proof="archive", oracle=False)
        self.assertEqual((rc, j["verdict"]), (3, "blind-replay-kernel-checked-no-oracle"), j)
        rc, j = self.replay(extra=["--statement-from", str(bad)], proof="archive")
        self.assertEqual((rc, j["refusal"]), (2, "oracle-mismatch"), j)

    def test_archive_statement_of_a_recursor_with_archive_proof(self) -> None:
        # a constant the kernel generates from its block has no proof term:
        # the archive statement is compared with the generated type
        name = "Aleph.PreMark.YonedaReaderEquivSlot.rec"
        rec = next(r for r in self.full if r["name"] == name)
        f = self.tmp / "stmts_rec.jsonl"
        f.write_text(json.dumps({"name": name, "level_count": 1, "type_tree": rec["type_tree"]}) + "\n")
        rc, j = self.replay(target=name, proof="archive", extra=["--statement-from", str(f)])
        self.assertEqual((rc, j["verdict"], j["target_proof"]),
                         (0, "blind-replay-verified", "kernel-generated-from-block"), j)


if __name__ == "__main__":
    unittest.main()
