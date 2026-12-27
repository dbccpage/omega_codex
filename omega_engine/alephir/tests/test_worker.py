import json
import os
import shutil
import subprocess
import sys
import time
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from aleph_ir.infrastructure import conditions as c
from aleph_ir.infrastructure import worker as w

NAT = ["c", [None, "Nat"], []]
BOOL = ["c", [None, "Bool"], []]
A = ["pi", 0, NAT, ["pi", 0, BOOL, c.TRUE]]
B = ["pi", 0, BOOL, ["pi", 0, c.TRUE, ["pi", 0, NAT, c.TRUE]]]


class WorkerTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)
        self.db = w.connect(self.path / "ir.db")
        self.addCleanup(self.db.close)
        self.args = type("Options", (), {"root": self.path, "scope": ""})()
        patcher = patch.object(w, "environment", return_value={"snapshot": "test"})
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_empty_and_cycle(self):
        self.assertEqual(w.scan(self.db, self.args), (0, 0))
        for a, b in [("A", "B"), ("B", "A")]:
            (self.path / (a + ".lean")).write_text("import " + b)
        w.scan(self.db, self.args)
        self.assertEqual(w.status(self.db)["counts"]["INDEX.failed"], 2)
        self.assertIsNone(w.claim(self.db, 60, 2))

    def test_atomic_claim_expiry_and_fencing(self):
        (self.path / "D.E.lean").touch()
        w.scan(self.db, self.args)
        a = w.claim(self.db, 60, 2)
        self.assertEqual(a["module"], "«D.E»")
        other = w.connect(self.path / "ir.db")
        self.addCleanup(other.close)
        self.assertIsNone(w.claim(other, 60, 2))
        with self.db:
            self.db.execute("UPDATE worker_job SET expires=0")
        b = w.claim(other, 60, 2)
        self.assertNotEqual(a["token"], b["token"])
        self.assertFalse(w.finish(self.db, a, None, "old", 2))
        self.assertTrue(w.finish(other, b, None, "broken", 2))
        self.assertIsNone(w.claim(self.db, 60, 2))

    def test_mutation_rename_and_delete(self):
        a = self.path / "A.lean"
        a.touch()
        (self.path / "B.lean").write_text("import A")
        (self.path / "C.lean").touch()
        w.scan(self.db, self.args)
        job = w.claim(self.db, 60, 2)
        a.write_text("-- changed")
        with self.assertRaises(ValueError):
            w.check_inputs(self.db, job, {"source_root": self.path})
        self.assertEqual(w.scan(self.db, self.args), (3, 2))
        self.assertFalse(w.finish(self.db, job, None, "old", 2))
        self.assertEqual(w.scan(self.db, self.args), (3, 0))
        a.rename(self.path / "X.lean")
        self.assertEqual(w.scan(self.db, self.args), (3, 3))
        (self.path / "X.lean").unlink()
        self.assertEqual(w.scan(self.db, self.args), (2, 1))

    def test_budget_and_dependency(self):
        dep = ["pi", 0, ["sort", ["0"]], ["pi", 0, ["v", 0], ["v", 1]]]
        self.assertEqual(c.canonical(dep, 0)[1], [0, 1])
        with self.assertRaises(ValueError):
            c.canonical(["pi", 0, ["v", 0], c.TRUE], 0)
        tree = c.TRUE
        for _ in range(6):
            tree = ["pi", 0, NAT, tree]
        with self.assertRaises(ValueError):
            c.canonical(tree, 0)

    def test_universes_and_instances(self):
        self.assertNotEqual(c.canonical(A, 0), c.canonical(A, 1))
        self.assertNotEqual(c.canonical(["pi", 3, c.TRUE, A], 0)[0], c.canonical(A, 0)[0])

    def test_no_false_transport(self):
        self.assertEqual(c.canonical(A, 0)[0], c.canonical(B, 0)[0])
        with patch.object(c, "_digest", return_value="collision"), self.assertRaises(ValueError):
            c.certificate(A, ["pi", 0, NAT, c.TRUE])
        with self.assertRaises(ValueError):
            c.render(["c", [None, "originalProof"], []])

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_elaborated_steps(self):
        path = self.path / "Trace.lean"
        path.write_text(
            r"""import Lean
open Lean Elab Tactic

elab "observe_step " step:tactic : tactic => do
  let before ← getGoals
  let targets ← before.mapM fun g => do pure (toString (← g.getType))
  evalTactic step
  let after ← getUnsolvedGoals
  let next ← after.mapM fun g => do pure (toString (← g.getType))
  logInfo m!"{Json.compress <| Json.mkObj [
    ("step", toJson (toString step.raw)), ("before", toJson targets), ("after", toJson next),
    ("created", toJson (after.filter fun g => !before.contains g).length),
    ("discharged", toJson (before.filter fun g => !after.contains g).length)]}"

theorem observed : ∀ p : Prop, p → p := by
  observe_step intro p h
  observe_step exact h

#print axioms observed
""",
            encoding="utf-8",
        )
        proc = subprocess.run(
            ["lean", str(path)], capture_output=True, text=True, timeout=30, check=True
        )
        steps = [json.loads(line) for line in proc.stdout.splitlines() if line.startswith("{")]
        self.assertEqual(len(steps), 2)
        self.assertEqual(steps[0]["after"], steps[1]["before"])
        self.assertEqual(steps[1]["after"], [])
        self.assertIn("does not depend on any axioms", proc.stdout)

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_isolated_certificate(self):
        path = self.path / "Certificate.lean"
        result = c.certify(A, B, shutil.which("lean"), path)
        self.assertEqual(result["status"], "CHECKED", result)
        path.write_text(result["source"].replace("h _x2 _x0", "h _x0 _x2"), encoding="utf-8")
        self.assertNotEqual(
            subprocess.run(["lean", str(path)], check=False, capture_output=True).returncode, 0
        )


@unittest.skipUnless(os.getenv("ALEPH_WORKER_TEST"), "opt in to subprocess kill/restart test")
class ContinuousTest(unittest.TestCase):
    def test_unattended(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            db = root / "ir.db"
            cmd = [
                sys.executable,
                "-m",
                "aleph_ir.infrastructure.worker",
                "run",
                "--root",
                tmp,
                "--db",
                str(db),
                "--interval",
                "2",
                "--lease",
                "4",
                "--retries",
                "2",
                "--proofs",
            ]
            env = {k: v for k, v in os.environ.items() if "API_KEY" not in k}
            env["ELAN_NO_INSTALL"] = "1"
            log = (root / "log").open("wb")
            self.addCleanup(log.close)
            conn = w.connect(db)

            def start():
                return subprocess.Popen([*cmd, "--continuous"], env=env, stdout=log, stderr=log)

            def wait(sql, expected):
                until = time.monotonic() + 120
                while time.monotonic() < until:
                    if conn.execute(sql).fetchone()[0] == expected:
                        return
                    time.sleep(0.15)
                self.fail((root / "log").read_text(errors="replace")[-3000:])

            a = root / "A.lean"
            a.write_text(
                "def point : Nat := 0\ntheorem localPoint : point = point := rfl\ntheorem one (n : Nat) : n = n := rfl\ntheorem two (h : True) (n : Nat) : n = n := rfl\n"
            )
            proc = start()
            try:
                wait("SELECT count(*) FROM current_job WHERE status='running'", 1)
                proc.kill()
                proc.wait()
                (root / "Broken.lean").write_text("import MissingFile\n")
                proc = start()
                done = "SELECT count(*) FROM current_job WHERE stage='REPLAY' AND status='done'"
                wait(done, 1)
                (root / "New.lean").write_text(
                    "import A\ntheorem newPoint : point = point := rfl\ntheorem three (x : Bool) : x = x := rfl\n"
                )
                wait(done, 2)
                wait("SELECT count(*) FROM current_job WHERE status='failed'", 1)
                before = w.status(conn)
                self.assertEqual(before["counts"]["certified_pairs"], 2)
                self.assertGreaterEqual(before["counts"]["reconstructed"], 3)
                a.write_text(a.read_text() + "-- revision\n")
                wait("SELECT count(*) FROM worker_job WHERE stage='REPLAY' AND status='done'", 4)
                wait(done, 2)
                with conn:
                    w.save(conn, "stop", True)
                self.assertEqual(proc.wait(timeout=15), 0)
                checkpoint = w.status(conn)["checkpoint"]
                restart = subprocess.run(
                    [*cmd, "--once"], env=env, stdout=log, stderr=log, check=False, timeout=30
                )
                self.assertEqual(restart.returncode, 1)  # Broken remains quarantined.
                self.assertEqual(w.status(conn)["checkpoint"], checkpoint)
                print("recovery", json.dumps(w.status(conn)))
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
                conn.close()
                log.close()


@unittest.skipUnless(
    os.getenv("ALEPH_INIT_TEST"), "requires the Lean 4.33 release with sources and Rust engine"
)
class ReleaseTest(unittest.TestCase):
    def test_exchange_transfer(self):
        from aleph_ir.infrastructure.corpus_pipeline import ingest_shard, record_build
        from aleph_ir.infrastructure.reconstruction import reconstruct_shard

        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        modules = [
            "Init.Data.Nat.Basic",
            "Init.Data.Bool",
            "Init.Core",
            "Init.Data.List.Basic",
            "Init.Prelude",
        ]
        spec = {
            "modules": modules,
            "package": "Init",
            "toolchain": "4.33.0",
            "snapshot": "4.33",
            "lean_bin": str(prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")),
            "source_root": str(prefix / "src/lean"),
            "artifact_root": str(prefix / "lib/lean"),
            "lean_path": [str(prefix / "lib/lean")],
        }
        build = record_build(spec, "official release")
        with TemporaryDirectory() as temp:
            work = Path(temp)
            db = work / "ir.db"
            receipt = ingest_shard(db, spec, build, work, include_proofs=True, max_body_nodes=10000)
            self.assertTrue(all(m["status"] == "INGESTED" for m in receipt["modules"]))
            for group in (modules[:1], modules[1:2], modules[2:]):
                report = reconstruct_shard(
                    db, dict(spec, modules=group), build, work, policy_sha256=receipt["policy_sha256"]
                )
                self.assertTrue(report["complete"])
                self.assertGreater(report["R"], 0)
                jobs = [j for j in report["receipts"] if j["statement_basis"]]
                print(
                    json.dumps(
                        {
                            "modules": group,
                            "N": report["N"],
                            "R": report["R"],
                            "outcomes": report["attempt_outcomes"],
                            "checked": [
                                [j["original"]["name"], j["verification"]["axioms"]]
                                for j in report["receipts"]
                            ],
                        }
                    )
                )
                if group == modules[1:2]:
                    self.assertEqual(
                        {j["construction"] for j in jobs}, {"exchange-left", "exchange-right"}
                    )
                    self.assertTrue(all(j["reused_construction"] for j in jobs))
                if group == modules[2:]:
                    self.assertEqual(
                        {j["statement_basis"]["law"] for j in jobs},
                        {"compose-identity", "lift-representative"},
                    )
