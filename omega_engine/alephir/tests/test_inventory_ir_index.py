import hashlib, io, json, os, sqlite3, sys, tempfile, unittest
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from aleph_ir.domain.ir import (DeclRecord, Interner, exact_key, type_key, skeleton_key,
                         read_jsonl, write_jsonl)
from aleph_ir.domain.module_identity import IMPORT_PARSER_VERSION, canon_module, git_blob_digest, module_of, parse_import_facts, parse_imports
from aleph_ir.infrastructure.inventory_store import Inventory
from aleph_ir.infrastructure import index_builds as _ixb
from aleph_ir.infrastructure import index_evidence as _ixe
from aleph_ir.infrastructure import index_schema as _ixs

def _dep_fp(source_digest, children):
    """Independent preimage of dep-fp/v1. Not the production function."""
    lines = ["dep-fp/v1", source_digest]
    for name, child in sorted(children, key=lambda item: (item[0], item[1])):
        lines.append(f"{name}\t{child}")
    return hashlib.sha256("\n".join(lines).encode("utf-8")).hexdigest()


def _unresolved_fp(name, status):
    return _dep_fp(f"unresolved:{status}:{name}", [])

def rec(name="A.f", module="A", owner_tree=None, body=None, binders=None):
    ty = owner_tree or ["pi", 0, ["c", [None, "Nat"], []],
                        ["c", [None, "Nat"], []]]
    return DeclRecord(module=module, name=name, kind="def", type_tree=ty,
                      body_tree=body or ["lam", 0, ["c", [None, "Nat"], []], ["v", 0]],
                      type_binders=binders or [["x", 0]])

class TestIR(unittest.TestCase):
    def test_interning_roundtrip_and_sharing(self):
        t = ["@", ["@", ["c", [None, "f"], []], ["nat", 1]],
             ["@", ["c", [None, "f"], []], ["nat", 1]]]
        i = Interner(); root = i.intern(t)
        self.assertEqual(i.reconstruct(root), t)
        # shared subterm interned once: nodes < tree node count (7)
        self.assertLess(len(i), 7)
        self.assertEqual(i.intern(t), root)

    def test_key_stability_under_binder_rename(self):
        a, b = rec(binders=[["x", 0]]), rec(binders=[["y", 0]])
        self.assertEqual(exact_key(a), exact_key(b))
        self.assertEqual(type_key(a), type_key(b))
        self.assertEqual(skeleton_key(a), skeleton_key(b))

    def test_skeleton_erases_literals_levels(self):
        a = rec(body=["nat", 1]); b = rec(body=["nat", 2])
        self.assertNotEqual(exact_key(a), exact_key(b))
        self.assertEqual(skeleton_key(a), skeleton_key(b))  # skeleton is type-only

    def test_jsonl_roundtrip_and_pilot_row(self):
        buf = io.StringIO(); write_jsonl([rec()], buf); buf.seek(0)
        [r] = list(read_jsonl(buf)); self.assertEqual(r.name, "A.f")
        pilot = io.StringIO(json.dumps(["f.olean", "A.g", "theorem", 2,
                                        ["sort", ["u", 0]], None]) + "\n")
        [p] = list(read_jsonl(pilot))
        self.assertEqual(p.universe_count, 2); self.assertEqual(p.schema_version, 0)

class TestInventory(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        os.makedirs(os.path.join(self.tmp, "Sub"))
        for rel, txt in [("A.lean", "import Sub.B\ndef a := 1\n"),
                         ("Sub/B.lean", "def b := 2\n"),
                         ("C.lean", "import A\ndef c := 3\n")]:
            with open(os.path.join(self.tmp, rel), "w") as fh: fh.write(txt)
        self.db = os.path.join(self.tmp, "inv.db")

    def test_git_blob_and_imports(self):
        self.assertEqual(git_blob_digest(b"hello\n"),
                         "ce013625030ba8dba906f756967f9e9ca394464a")
        self.assertEqual(parse_imports("import A.B\nimport C\n"), ["A.B", "C"])

    def test_import_all_modifiers_and_line_anomalies(self):
        self.assertEqual(
            parse_import_facts("import all Foo.Bar\n"),
            (["Foo.Bar"], {"Foo.Bar": ["all"]}, 0))
        self.assertEqual(
            parse_import_facts("public import all Foo\n"),
            (["Foo"], {"Foo": ["all", "public"]}, 0))
        self.assertEqual(
            parse_import_facts("import all Foo\nimport Foo\n"),
            (["Foo"], {"Foo": ["all"]}, 0))
        self.assertEqual(
            parse_import_facts("public import Foo\nprivate import Foo\n"),
            (["Foo"], {"Foo": ["private", "public"]}, 0))
        # Lean: one module name per import; Bar is malformed header,
        # not a second target (Slice C audit vs Lean 4.35).
        self.assertEqual(
            parse_import_facts("import Foo Bar\n"),
            (["Foo"], {}, 1))
        self.assertEqual(
            parse_import_facts("import all Aleph.«foo-bar»\n"),
            (["Aleph.«foo-bar»"], {"Aleph.«foo-bar»": ["all"]}, 0))
        self.assertEqual(parse_import_facts("import Foo, Bar\n"),
                         (["Foo"], {}, 1))
        self.assertEqual(
            parse_import_facts("import Foo -- comment\n"),
            (["Foo"], {}, 0))
        self.assertEqual(parse_import_facts("import all\n"), ([], {}, 1))
        self.assertEqual(
            parse_import_facts("import all.Foo\n"),
            (["all.Foo"], {}, 0))
        self.assertEqual(parse_imports("public import Sub.B\n"), ["Sub.B"])

    def test_resume_idempotent_and_batch(self):
        inv = Inventory(self.db)
        s1 = inv.scan(self.tmp, batch=1, pinned_toolchain="4.35.0",
                      checked_toolchain="4.35.0")
        self.assertEqual(s1["processed"], 1)
        s2 = inv.scan(self.tmp, pinned_toolchain="4.35.0", checked_toolchain="4.35.0")
        self.assertEqual(s2["processed"], 2); self.assertEqual(s2["skipped"], 1)
        s3 = inv.scan(self.tmp, pinned_toolchain="4.35.0", checked_toolchain="4.35.0")
        self.assertEqual((s3["processed"], s3["skipped"]), (0, 3))  # idempotent
        inv.close()

    def test_invalidation_on_change(self):
        inv = Inventory(self.db)
        inv.scan(self.tmp, pinned_toolchain="4.35.0", checked_toolchain="4.35.0")
        inv.mark("A.lean", compile_status="ok")
        with open(os.path.join(self.tmp, "A.lean"), "a") as fh: fh.write("-- change\n")
        s = inv.scan(self.tmp, pinned_toolchain="4.35.0", checked_toolchain="4.35.0")
        # A changed; C imports A, so C's closure digest changed too and C is
        # invalidated as well (contract change, MUSE-IR-002 slice C).
        self.assertEqual(s["invalidated"], 2)
        self.assertEqual(inv.get("A.lean").compile_status, "not_attempted")
        inv.close()

    def test_missing_and_unsupported(self):
        inv = Inventory(self.db)
        s = inv.scan(self.tmp, pinned_toolchain="4.33.0", checked_toolchain="4.35.0",
                     expected=["Nope.lean"])
        self.assertEqual(s["missing"], 1)
        self.assertEqual(inv.counts().get("unsupported"), 3)  # toolchain mismatch
        self.assertEqual(inv.get("Nope.lean").classification, "missing")
        r = inv.get("A.lean")
        self.assertEqual((r.pinned_toolchain, r.checked_toolchain), ("4.33.0", "4.35.0"))
        self.assertTrue(r.import_closure_digest)
        inv.close()

class TestInventoryResumeKey(unittest.TestCase):
    """MUSE-IR-002 slice C acceptance: resume key = source digest +
    revision + package + pinned/checked toolchain + closure digest;
    two-pass discovery/resolution; quoted-identifier imports."""
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        os.makedirs(os.path.join(self.tmp, "Sub"))
        for rel, txt in [("A.lean", "import Sub.B\ndef a := 1\n"),
                         ("Sub/B.lean", "def b := 2\n"),
                         ("C.lean", "import A\ndef c := 3\n")]:
            with open(os.path.join(self.tmp, rel), "w", newline="\n") as fh:
                fh.write(txt)
        self.db = os.path.join(self.tmp, "inv.db")
        self.kw = dict(repo_revision="r1", package="aleph",
                       pinned_toolchain="4.35.0", checked_toolchain="4.35.0")

    def test_toolchain_change_invalidates_ok(self):
        inv = Inventory(self.db)
        inv.scan(self.tmp, **self.kw)
        inv.mark("A.lean", compile_status="ok")
        s = inv.scan(self.tmp, **self.kw)
        self.assertEqual((s["processed"], s["skipped"]), (0, 3))  # unchanged skips
        # pinned/checked mismatch: previously ok must be recomputed
        s = inv.scan(self.tmp, **{**self.kw, "pinned_toolchain": "4.33.0"})
        self.assertEqual((s["processed"], s["skipped"]), (3, 0))
        self.assertEqual(inv.get("A.lean").classification, "unsupported")
        self.assertEqual(inv.get("A.lean").compile_status, "not_attempted")
        # toolchain upgrade (still matching) also invalidates
        s = inv.scan(self.tmp, **{**self.kw, "pinned_toolchain": "4.36.0",
                                  "checked_toolchain": "4.36.0"})
        self.assertEqual((s["processed"], s["skipped"]), (3, 0))
        self.assertEqual(inv.get("A.lean").classification, "ok")
        # revision and package are part of the resume key too
        s = inv.scan(self.tmp, **{**self.kw, "pinned_toolchain": "4.36.0",
                                  "checked_toolchain": "4.36.0",
                                  "repo_revision": "r2"})
        self.assertEqual(s["processed"], 3)
        s = inv.scan(self.tmp, **{**self.kw, "pinned_toolchain": "4.36.0",
                                  "checked_toolchain": "4.36.0",
                                  "repo_revision": "r2", "package": "other"})
        self.assertEqual(s["processed"], 3)
        inv.close()

    def test_dependency_change_invalidates_importers(self):
        inv = Inventory(self.db)
        inv.scan(self.tmp, **self.kw)
        inv.mark("A.lean", compile_status="ok")
        before = {p: inv.get(p).import_closure_digest
                  for p in ("A.lean", "C.lean")}
        with open(os.path.join(self.tmp, "Sub/B.lean"), "a") as fh:
            fh.write("-- change\n")
        s = inv.scan(self.tmp, **self.kw)
        # B changed; A and C (transitive importers) invalidated via closure
        self.assertEqual((s["processed"], s["skipped"], s["invalidated"]), (3, 0, 3))
        for p in ("A.lean", "C.lean"):
            self.assertNotEqual(inv.get(p).import_closure_digest, before[p])
        self.assertEqual(inv.get("A.lean").compile_status, "not_attempted")
        inv.close()

    def test_closure_complete_and_order_independent(self):
        # A.lean (importer of Sub.B) is walked/classified before its
        # dependency. Its closure must still be complete: exactly the
        # hand-computed digest over Sub.B's source digest, not 'Sub.B=?'.
        dep_sha = hashlib.sha256(b"def b := 2\n").hexdigest()
        src_sha = hashlib.sha256(b"import Sub.B\ndef a := 1\n").hexdigest()
        expected = _dep_fp(src_sha, [("Sub.B", _dep_fp(dep_sha, []))])
        # full scan (DBs kept outside the scanned tree)
        inv = Inventory(os.path.join(tempfile.mkdtemp(), "inv.db"))
        inv.scan(self.tmp, **self.kw)
        self.assertEqual(inv.get("A.lean").import_closure_digest, expected)
        self.assertEqual(inv.get("A.lean").closure_certificate, expected)
        self.assertEqual(inv.get("A.lean").closure_status, "complete")
        self.assertEqual(inv.get("A.lean").closure_digest_version, "dep-fp/v1")
        inv.close()
        # interrupted/batched scan: batch=1 classifies A first, before
        # Sub/B is classified; digest identical, and resume completes
        inv = Inventory(os.path.join(tempfile.mkdtemp(), "inv.db"))
        s = inv.scan(self.tmp, batch=1, **self.kw)
        self.assertEqual(s["processed"], 1)
        self.assertEqual(inv.get("A.lean").import_closure_digest, expected)
        s = inv.scan(self.tmp, batch=1, **self.kw)
        self.assertEqual((s["processed"], s["skipped"]), (1, 1))
        s = inv.scan(self.tmp, **self.kw)
        self.assertEqual((s["processed"], s["skipped"]), (1, 2))
        self.assertEqual(inv.get("A.lean").import_closure_digest, expected)
        inv.close()

    def test_quoted_identifier_imports(self):
        self.assertEqual(
            parse_imports("import Aleph.«foo-bar»\nimport «my-mod».Foo\n"
                          "import Aleph.«a.b».C\nimport Plain.Mod\n"),
            ["Aleph.«a.b».C", "Aleph.«foo-bar»", "Plain.Mod", "«my-mod».Foo"])
        # quoted import resolves to the discovered file for closure purposes
        root = tempfile.mkdtemp()
        os.makedirs(os.path.join(root, "Aleph"))
        with open(os.path.join(root, "Aleph/foo-bar.lean"), "w") as fh:
            fh.write("def x := 1\n")
        with open(os.path.join(root, "Main.lean"), "w") as fh:
            fh.write("import Aleph.«foo-bar»\ndef m := 2\n")
        inv = Inventory(os.path.join(root, "inv.db"))
        inv.scan(root, **self.kw)
        self.assertEqual(inv.get("Main.lean").imports, ["Aleph.«foo-bar»"])
        before = inv.get("Main.lean").import_closure_digest
        with open(os.path.join(root, "Aleph/foo-bar.lean"), "a") as fh:
            fh.write("-- change\n")
        s = inv.scan(root, **self.kw)
        self.assertEqual(s["invalidated"], 2)  # dep + its quoted importer
        self.assertNotEqual(inv.get("Main.lean").import_closure_digest, before)
        inv.close()

    def test_import_all_resolves_the_module_and_public_is_not_in_the_digest(self):
        root = tempfile.mkdtemp()
        foo = "def foo := 1\n"
        use = "public import all Foo\nimport Foo\n"
        with open(os.path.join(root, "Foo.lean"), "w", newline="\n") as fh:
            fh.write(foo)
        with open(os.path.join(root, "Use.lean"), "w", newline="\n") as fh:
            fh.write(use)
        inv = Inventory(os.path.join(tempfile.mkdtemp(), "inv.db"))
        inv.scan(root)
        rec = inv.get("Use.lean")
        foo_sha = hashlib.sha256(foo.encode()).hexdigest()
        use_sha = hashlib.sha256(use.encode()).hexdigest()
        self.assertEqual(rec.imports, ["Foo"])
        self.assertEqual(rec.import_modifiers, {"Foo": ["all", "public"]})
        self.assertEqual(rec.non_lean_imports, [])
        self.assertEqual(rec.import_parse_anomalies, 0)
        self.assertEqual(
            rec.import_closure_digest,
            _dep_fp(use_sha, [("Foo", _dep_fp(foo_sha, []))]))
        self.assertEqual(rec.closure_status, "complete")
        self.assertEqual(rec.closure_certificate, rec.import_closure_digest)
        again = inv.scan(root)
        self.assertEqual((again["processed"], again["skipped"]), (0, 2))
        row = inv.conn.execute(
            "SELECT record_json FROM inventory_state WHERE path=?",
            ("Use.lean",)).fetchone()
        data = json.loads(row[0])
        del data["import_modifiers"]
        inv.conn.execute(
            "UPDATE inventory_state SET record_json=? WHERE path=?",
            (json.dumps(data), "Use.lean"))
        inv.conn.commit()
        repaired = inv.scan(root)
        self.assertEqual((repaired["processed"], repaired["skipped"]), (1, 1))
        self.assertEqual(
            inv.get("Use.lean").import_modifiers, {"Foo": ["all", "public"]})
        self.assertEqual(
            inv.get("Use.lean").import_closure_digest, rec.import_closure_digest)
        inv.close()

class TestModuleIdentity(unittest.TestCase):
    """Scan root and Lean module root are different. A quoted component
    that contains a dot is one component, not a nested module."""

    def test_structured_components_stay_distinct(self):
        self.assertEqual(canon_module("A.«B.C»"), "A.«B.C»")
        self.assertEqual(canon_module("A.B.C"), "A.B.C")
        self.assertNotEqual(canon_module("A.«B.C»"), canon_module("A.B.C"))
        self.assertEqual(canon_module("A.«B»"), "A.B")
        self.assertEqual(canon_module("Aleph.«foo-bar»"), "Aleph.«foo-bar»")
        self.assertEqual(
            module_of(os.path.join("A", "B.C.lean")), "A.«B.C»")
        self.assertEqual(
            module_of(os.path.join("A", "B", "C.lean")), "A.B.C")
        self.assertEqual(
            module_of("0.8.1.0.0.FiniteReportIR.lean"),
            "«0.8.1.0.0.FiniteReportIR»")

    def test_quoted_dot_resolves_to_the_file_not_the_nested_path(self):
        import hashlib
        root = tempfile.mkdtemp()
        os.makedirs(os.path.join(root, "A", "B"))
        nested = "def nested := 1\n"
        quoted = "def quoted := 1\n"
        nested_rel = os.path.join("A", "B", "C.lean")
        quoted_rel = os.path.join("A", "B.C.lean")
        with open(os.path.join(root, nested_rel), "w", newline="\n") as fh:
            fh.write(nested)
        with open(os.path.join(root, quoted_rel), "w", newline="\n") as fh:
            fh.write(quoted)
        with open(os.path.join(root, "UseNest.lean"), "w", newline="\n") as fh:
            fh.write("import A.B.C\n")
        with open(os.path.join(root, "UseQuoted.lean"), "w", newline="\n") as fh:
            fh.write("import A.«B.C»\n")
        inv = Inventory(os.path.join(tempfile.mkdtemp(), "inv.db"))
        inv.scan(root)
        self.assertEqual(inv.get(nested_rel).module, "A.B.C")
        self.assertEqual(inv.get(quoted_rel).module, "A.«B.C»")
        nest_sha = hashlib.sha256(nested.encode()).hexdigest()
        quoted_sha = hashlib.sha256(quoted.encode()).hexdigest()
        nest_src = hashlib.sha256(b"import A.B.C\n").hexdigest()
        quoted_src = hashlib.sha256("import A.«B.C»\n".encode()).hexdigest()
        self.assertEqual(
            inv.get("UseNest.lean").import_closure_digest,
            _dep_fp(nest_src, [("A.B.C", _dep_fp(nest_sha, []))]))
        self.assertEqual(
            inv.get("UseQuoted.lean").import_closure_digest,
            _dep_fp(quoted_src, [("A.«B.C»", _dep_fp(quoted_sha, []))]))
        counts = inv.resolution_counts()
        self.assertEqual(counts["resolved_import_edges"], 2)
        self.assertEqual(counts["unresolved_import_edges"], 0)
        self.assertEqual(counts["duplicate_module_identities"], 0)
        inv.close()

    def test_nonlean_files_do_not_resolve_and_are_not_certified(self):
        import hashlib
        from pathlib import Path
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "src"
            root.mkdir()
            (root / "Main.lean").write_text(
                "import «Guide.md»\n", encoding="utf-8", newline="\n")
            (root / "Guide.md").write_text(
                "import Main\n", encoding="utf-8", newline="\n")
            inv = Inventory(os.path.join(tmp, "inv.db"))
            inv.scan(str(root))
            guide = inv.get("Guide.md")
            main = inv.get("Main.lean")
            before = main.import_closure_digest
            self.assertEqual(guide.classification, "unsupported")
            self.assertEqual(guide.imports, [])
            self.assertEqual(guide.non_lean_imports, ["Main"])
            self.assertEqual(guide.import_modifiers, {})
            self.assertEqual(guide.closure_status, "incomplete")
            self.assertEqual(guide.closure_certificate, "")
            self.assertEqual(main.closure_status, "incomplete")
            self.assertEqual(main.closure_certificate, "")
            main_sha = hashlib.sha256("import «Guide.md»\n".encode("utf-8")).hexdigest()
            self.assertEqual(before, _dep_fp(
                main_sha, [("«Guide.md»", _unresolved_fp("«Guide.md»", "unsupported"))]))
            self.assertEqual(inv.resolution_counts(), {
                "resolved_import_edges": 0,
                "ambiguous_import_edges": 0,
                "external_import_edges": 0,
                "missing_import_edges": 0,
                "unsupported_import_edges": 1,
                "non_lean_import_edges": 1,
                "unresolved_import_edges": 1,
                "unresolved_module_names": 1,
                "duplicate_module_identities": 0,
                "complete_closure_certificates": 0,
            })
            (root / "Guide.md.lean").write_text(
                "def guide := 1\n", encoding="utf-8", newline="\n")
            inv.scan(str(root))
            counts = inv.resolution_counts()
            self.assertEqual(counts["resolved_import_edges"], 0)
            self.assertEqual(counts["ambiguous_import_edges"], 1)
            self.assertEqual(counts["unsupported_import_edges"], 0)
            self.assertEqual(counts["non_lean_import_edges"], 1)
            self.assertEqual(counts["duplicate_module_identities"], 1)
            self.assertEqual(counts["complete_closure_certificates"], 1)
            self.assertEqual(inv.get("Guide.md").imports, [])
            self.assertEqual(inv.get("Guide.md").non_lean_imports, ["Main"])
            lean = inv.get("Guide.md.lean")
            self.assertEqual(lean.closure_status, "complete")
            self.assertEqual(lean.closure_certificate, lean.import_closure_digest)
            self.assertEqual(inv.get("Guide.md").closure_certificate, "")
            self.assertEqual(inv.get("Main.lean").closure_certificate, "")
            self.assertNotEqual(inv.get("Main.lean").import_closure_digest, before)
            (root / "Guide.md").write_text(
                "public import all Main\n", encoding="utf-8", newline="\n")
            inv.scan(str(root))
            replaced = inv.get("Guide.md")
            self.assertEqual(replaced.imports, [])
            self.assertEqual(replaced.non_lean_imports, ["Main"])
            self.assertEqual(replaced.import_modifiers, {"Main": ["all", "public"]})
            self.assertEqual(inv.resolution_counts()["non_lean_import_edges"], 1)
            inv.close()

    def test_module_root_supplies_the_prefix_package_does_not(self):
        import hashlib
        base = tempfile.mkdtemp()
        scan = os.path.join(base, "Aleph")
        os.makedirs(scan)
        stem = "0.8.1.0.0.FiniteReportIR"
        body = "def x := 1\n"
        dep = stem + ".lean"
        with open(os.path.join(scan, dep), "w", newline="\n") as fh:
            fh.write(body)
        with open(os.path.join(scan, "Main.lean"), "w", newline="\n") as fh:
            fh.write(f"import Aleph.«{stem}»\ndef m := 2\n")
        dep_sha = hashlib.sha256(body.encode()).hexdigest()
        key = f"Aleph.«{stem}»"
        main_text = f"import Aleph.«{stem}»\ndef m := 2\n"
        main_sha = hashlib.sha256(main_text.encode()).hexdigest()
        resolved = _dep_fp(main_sha, [(key, _dep_fp(dep_sha, []))])
        unresolved = _dep_fp(
            main_sha, [(key, _unresolved_fp(key, "external"))])

        bare = Inventory(os.path.join(tempfile.mkdtemp(), "bare.db"))
        bare.scan(scan, package="Aleph")
        self.assertEqual(bare.get(dep).module, f"«{stem}»")
        self.assertEqual(bare.get("Main.lean").import_closure_digest, unresolved)
        self.assertEqual(bare.get("Main.lean").closure_status, "incomplete")
        self.assertEqual(bare.get("Main.lean").closure_certificate, "")
        self.assertEqual(bare.resolution_counts()["resolved_import_edges"], 0)
        self.assertEqual(bare.resolution_counts()["external_import_edges"], 1)
        self.assertEqual(bare.resolution_counts()["unresolved_import_edges"], 1)
        bare.close()

        rooted = Inventory(os.path.join(tempfile.mkdtemp(), "rooted.db"))
        rooted.scan(scan, package="not-a-prefix", module_root=base)
        self.assertEqual(rooted.get(dep).module, key)
        self.assertEqual(rooted.get("Main.lean").module, "Aleph.Main")
        self.assertEqual(
            rooted.get("Main.lean").import_closure_digest, resolved)
        self.assertEqual(rooted.get("Main.lean").closure_status, "complete")
        self.assertEqual(rooted.get("Main.lean").closure_certificate, resolved)
        self.assertEqual(
            rooted.resolution_counts()["resolved_import_edges"], 1)
        self.assertEqual(
            rooted.resolution_counts()["unresolved_import_edges"], 0)
        rooted.close()

        with Inventory(os.path.join(tempfile.mkdtemp(), "bad.db")) as bad, \
                self.assertRaises(ValueError):
            bad.scan(scan, module_root=os.path.join(base, "Other"))

    def test_suffix_ambiguity_and_missing_are_not_certificates(self):
        root = tempfile.mkdtemp()
        os.makedirs(os.path.join(root, "Aleph"))
        os.makedirs(os.path.join(root, "Decoy"))
        with open(os.path.join(root, "Decoy", "Core.lean"), "w", newline="\n") as fh:
            fh.write("def decoy := 1\n")
        with open(os.path.join(root, "Twin.lean"), "w", newline="\n") as fh:
            fh.write("def twin_lean := 1\n")
        with open(os.path.join(root, "Twin"), "w", newline="\n") as fh:
            fh.write("def twin_bare := 1\n")
        with open(os.path.join(root, "BareTarget"), "w", newline="\n") as fh:
            fh.write("not lean\n")
        with open(os.path.join(root, "Aleph", "Has.lean"), "w", newline="\n") as fh:
            fh.write(
                "import Core\nimport Twin\nimport Aleph.Missing\n"
                "import BareTarget\n")
        inv = Inventory(os.path.join(tempfile.mkdtemp(), "inv.db"))
        inv.scan(root)
        rel = os.path.join("Aleph", "Has.lean")
        rec = inv.get(rel)
        self.assertEqual(rec.closure_status, "incomplete")
        self.assertEqual(rec.closure_certificate, "")
        counts = inv.resolution_counts()
        self.assertEqual(counts["resolved_import_edges"], 0)
        self.assertEqual(counts["ambiguous_import_edges"], 1)
        self.assertEqual(counts["external_import_edges"], 1)
        self.assertEqual(counts["missing_import_edges"], 1)
        self.assertEqual(counts["unsupported_import_edges"], 1)
        self.assertEqual(counts["duplicate_module_identities"], 1)
        self.assertEqual(counts["complete_closure_certificates"], 2)
        self.assertEqual(inv.get("Twin").closure_certificate, "")
        self.assertEqual(inv.get("BareTarget").closure_certificate, "")
        self.assertEqual(inv.get(os.path.join("Decoy", "Core.lean")).closure_status,
                         "complete")
        self.assertEqual(inv.get(os.path.join("Decoy", "Core.lean")).closure_certificate,
                         inv.get(os.path.join("Decoy", "Core.lean")).import_closure_digest)
        inv.close()

class TestIndex(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.conn = _ixs.connect(os.path.join(self.tmp, "idx.db")); _ixs.init_db(self.conn)

    def tearDown(self): self.conn.close()

    def test_ingest_dedup_multi_owner(self):
        r = rec()
        s = _ixb.ingest_records(self.conn, [r, r], owner="aleph")
        self.assertEqual((s["inserted"], s["deduped"]), (1, 1))
        _ixb.ingest_records(self.conn, [r], owner="math")  # same class, 2nd owner kept
        rows = _ixb.query_declarations(self.conn, type_key_=type_key(r))
        self.assertEqual(sorted(x["owner"] for x in rows), ["aleph", "math"])

    def test_bounded_keyset_pagination(self):
        _ixb.ingest_records(self.conn, [rec(name=f"A.f{i}") for i in range(10)])
        page1 = _ixb.query_declarations(self.conn, limit=4)
        page2 = _ixb.query_declarations(self.conn, limit=4, after_id=page1[-1]["id"])
        self.assertEqual(len(page1), 4); self.assertEqual(len(page2), 4)
        self.assertTrue(all(x["id"] > page1[-1]["id"] for x in page2))
        with self.assertRaises(ValueError):
            _ixb.query_declarations(self.conn, limit=0)

    def test_invalidation_keeps_evidence(self):
        _ixb.ingest_records(self.conn, [rec()])
        self.assertEqual(_ixb.invalidate_module(self.conn, "A"), 1)
        self.assertEqual(_ixb.query_declarations(self.conn), [])
        self.assertEqual(len(_ixb.query_declarations(self.conn, include_stale=True)), 1)

    def test_crash_safety_rollback(self):
        _ixb.ingest_records(self.conn, [rec(name="A.ok")])
        # Simulate kill mid-transaction: begin, insert, rollback.
        self.conn.execute("BEGIN")
        self.conn.execute("INSERT INTO declaration(module,name,owner) VALUES('A','A.partial','')")
        self.conn.rollback()
        names = [x["name"] for x in _ixb.query_declarations(self.conn)]
        self.assertEqual(names, ["A.ok"])
        mode = self.conn.execute("PRAGMA journal_mode").fetchone()[0]
        self.assertEqual(mode.lower(), "wal")

    def test_edges_laws_counterexamples(self):
        _ixb.ingest_records(self.conn, [rec(name="A.f"), rec(name="B.g", module="B")])
        a, b = [x["id"] for x in _ixb.query_declarations(self.conn)]
        _ixe.add_law_candidate(self.conn, a, "classifier", {"shape": "iff"}, owner="aleph")
        _ixe.add_checked_edge(self.conn, a, b, "equal", "pair1", "env", [], owner="aleph")
        _ixe.add_counterexample(self.conn, a, b, {"x": "empty"}, "finite", owner="math")
        for t in ("law_candidate", "checked_edge", "counterexample", "expr_node"):
            self.assertGreaterEqual(
                self.conn.execute(f"SELECT COUNT(*) FROM {t}").fetchone()[0], 1)

if __name__ == "__main__":
    unittest.main()


class TestHeaderGrammarAgainstLean435(unittest.TestCase):
    """PR1500 slice C: header facts checked against Lean 4.35.0 and
    5,414 real .lean files under ~/workspace (58 anomalous before,
    5 after -- all 5 genuinely garbage-prefixed downloads)."""

    def test_crlf_accepted_isolated_cr_and_bom_anomalous(self):
        # Lean 4.35 accepts CRLF; it rejects isolated CR and BOM.
        self.assertEqual(
            parse_import_facts("import A.One\r\nimport B.Two\r\n"
                               "theorem t := 1\r\n"),
            (["A.One", "B.Two"], {}, 0))
        self.assertEqual(
            parse_import_facts("import A.One\rtheorem t := 1\n"),
            (["A.One"], {}, 1))
        self.assertEqual(
            parse_import_facts("\ufeffimport A.One\ntheorem t := 1\n"),
            (["A.One"], {}, 1))

    def test_body_command_starters_are_not_anomalies(self):
        for body in ("noncomputable section", "noncomputable def x := 1",
                     "lemma t : True := trivial",
                     "protected theorem t : True := trivial",
                     "private noncomputable def x := 1",
                     "unsafe def x := 1", "macro_rules | `(t) => `(True)",
                     "local notation \"x\" => 1"):
            with self.subTest(body=body):
                self.assertEqual(
                    parse_import_facts(f"import A.One\n{body}\n"
                                       "import Phantom.Body\n"),
                    (["A.One"], {}, 0))

    def test_component_grammar_digit_apostrophe_suffix(self):
        # Digit/apostrophe-led components are Lean parse errors.
        self.assertEqual(parse_import_facts("import 123\n"), ([], {}, 1))
        self.assertGreaterEqual(
            parse_import_facts("import Foo.123\n")[2], 1)
        self.assertGreaterEqual(
            parse_import_facts("import Foo.'Bar\n")[2], 1)
        # ?/! are identifier suffixes and part of the module name.
        self.assertEqual(
            parse_import_facts("import Foo?\nimport Foo.Bar!\n"
                               "theorem t := 1\n"),
            (["Foo.Bar!", "Foo?"], {}, 0))

    def test_nested_comment_quoted_and_unterminated(self):
        self.assertEqual(
            parse_import_facts(
                "/- a /- b -/ import Phantom.X -/\n"
                "import Aleph.«foo-bar»\nimport Aleph.«a--b»\n"
                "theorem t := 1\n"),
            (["Aleph.«a--b»", "Aleph.«foo-bar»"], {}, 0))
        self.assertEqual(
            parse_import_facts("import A.One\n/- never closed\n"
                               "import B.Two\n"),
            (["A.One"], {}, 1))

    def test_multiline_raw_and_escaped_strings_hide_imports(self):
        side = lambda text: parse_import_facts(  # noqa: E731
            text, lean_header_only=False)
        self.assertEqual(
            side('s = "a\nimport Phantom.X\nb"\nimport Side.One\n'),
            (["Side.One"], {}, 0))  # Lean strings span lines
        self.assertEqual(
            side('s = r#"a " import Phantom.X " b"#\n'
                 'import Side.One\n'),
            (["Side.One"], {}, 0))  # raw string, no escapes
        self.assertEqual(
            side('s = "a \\" import Phantom.X \\" b"\n'
                 'import Side.One\n'),
            (["Side.One"], {}, 0))

    def test_parser_version_change_invalidates_cached_record(self):
        tmp = tempfile.mkdtemp()
        for rel, text in (("A.lean", "import B\r\ndef a := 1\r\n"),
                          ("B.lean", "def b := 2\n")):
            with open(os.path.join(tmp, rel), "w", newline="") as fh:
                fh.write(text)
        db = os.path.join(tmp, "inv.db")
        inv = Inventory(db)
        inv.scan(tmp)
        rec = inv.get("A.lean")  # CRLF file: complete closure, no anomaly
        self.assertEqual((rec.import_parse_anomalies, rec.closure_status,
                          rec.import_parser_version),
                         (0, "complete", IMPORT_PARSER_VERSION))
        self.assertEqual(inv.scan(tmp)["skipped"], 2)
        # A record stored under the previous grammar must reprocess.
        conn = sqlite3.connect(db)
        row = conn.execute("SELECT record_json FROM inventory_state "
                           "WHERE path='A.lean'").fetchone()
        data = json.loads(row[0])
        data["import_parser_version"] = "import-parser/v2"
        conn.execute("UPDATE inventory_state SET record_json=? "
                     "WHERE path='A.lean'", (json.dumps(data),))
        conn.commit(); conn.close()
        stats = inv.scan(tmp, batch=0)
        self.assertEqual(stats["invalidated"], 1)
        self.assertIn("import_parser_version", inv.get("A.lean").stale_reason)
        inv.close()
