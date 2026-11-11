"""Reviewed inventory checks and real Lean mutations, isolated from the checkout."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("lean_checker", ROOT / "scripts/check_primitive_difference.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        self.receipt = json.loads((ROOT / checker.RECEIPTS["ZeroEquivalence"]).read_text(encoding="utf-8"))

    def test_platform_text_and_dependency_order_do_not_change_contract(self):
        linux = copy.deepcopy(self.receipt)
        linux["lean_version"] = "Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit same, Release)"
        for axioms in linux["dependencies"].values():
            axioms.reverse()
        checker.verify_receipt(linux, self.receipt, "ZeroEquivalence")

    def test_all_registered_receipts_match_source_hashes_and_schema(self):
        import hashlib
        self.assertEqual(set(checker.MODULES.keys()), set(checker.RECEIPTS.keys()))
        for module in checker.MODULES:
            with self.subTest(module=module):
                rel_source = f"lean4/{module.replace('.', '/')}.lean"
                receipt_path = ROOT / checker.RECEIPTS[module]
                self.assertTrue(receipt_path.exists(), f"Missing receipt for {module}")
                receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
                self.assertEqual(receipt["source"], rel_source)
                self.assertEqual(
                    receipt["source_sha256"],
                    hashlib.sha256((ROOT / rel_source).read_bytes()).hexdigest(),
                )
                self.assertEqual(receipt["theorems_checked"], len(receipt["dependencies"]))
                checker.verify_receipt(copy.deepcopy(receipt), receipt, module)

    def test_contract_changes_fail_closed(self):
        mutations = {
            "source": lambda r: r.update(source="lean4/PrimitiveDifference.lean"),
            "hash": lambda r: r.update(source_sha256="0" * 64),
            "import": lambda r: r["direct_imports"].update({"lean4/PrimitiveDifference.lean": "0" * 64}),
            "closure": lambda r: r["import_closure"].update({"lean4/PrimitiveDifference.lean": "0" * 64}),
            "closure dropped": lambda r: r.pop("import_closure"),
            "toolchain": lambda r: r.update(toolchain="leanprover/lean4:v4.34.0"),
            "version": lambda r: r.update(lean_version="Lean (version 4.34.0, Linux)"),
            "count": lambda r: r.update(theorems_checked=61),
            "name": lambda r: r["dependencies"].update({"extra_theorem": []}),
            "dependencies": lambda r: r["dependencies"].update(zeroRel_equivalence=["propext"]),
            "axiom policy": lambda r: r.update(allowed_axioms=["propext", "Quot.sound", "Classical.choice"]),
            "duplicate dependencies": lambda r: r["dependencies"].update(zeroRel_equivalence=["propext", "propext"]),
        }
        for name, mutate in mutations.items():
            with self.subTest(name=name):
                changed = copy.deepcopy(self.receipt)
                mutate(changed)
                with self.assertRaises(RuntimeError):
                    checker.verify_receipt(changed, self.receipt, "ZeroEquivalence")


class ImportClosureTests(unittest.TestCase):
    """A change two imports down must invalidate the receipt, even when the direct import is unchanged."""

    def test_closure_contains_transitive_sources(self):
        closure = checker.import_closure("Computation.BinaryCoding")
        self.assertIn("lean4/ProfilePreorderAndGenerator.lean", closure)
        self.assertIn("lean4/TorsorAndOperations.lean", closure)
        self.assertIn("lean4/ZeroEquivalence.lean", closure)
        self.assertNotIn("lean4/Computation/BinaryCoding.lean", closure)

    def test_every_receipt_records_its_current_closure(self):
        for module, rel in checker.RECEIPTS.items():
            with self.subTest(module=module):
                receipt = json.loads((ROOT / rel).read_text(encoding="utf-8"))
                self.assertEqual(receipt["import_closure"], checker.import_closure(module))
                self.assertTrue(set(receipt.get("direct_imports", {})) <= set(receipt["import_closure"]))

    def test_transitive_change_fails_receipt_and_dag_validation(self):
        import importlib.util as iu
        vspec = iu.spec_from_file_location("dag_validator", ROOT / "scripts/validate_derivation_dag.py")
        validator = iu.module_from_spec(vspec)
        vspec.loader.exec_module(validator)
        module = "Computation.BinaryCoding"
        expected = json.loads((ROOT / checker.RECEIPTS[module]).read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(ROOT / "lean4", root / "lean4")
            shutil.copytree(ROOT / "docs", root / "docs")
            shutil.copytree(ROOT / "dag", root / "dag")
            shutil.copytree(ROOT / "scripts", root / "scripts")
            shutil.copytree(ROOT / "research", root / "research")
            # TorsorAndOperations is imported by ProfilePreorderAndGenerator, not by BinaryCoding.
            target = root / "lean4/TorsorAndOperations.lean"
            target.write_bytes(target.read_bytes() + b"\n-- transitive edit that still compiles\n")
            with patch.object(checker, "ROOT", root):
                actual = copy.deepcopy(expected)
                actual["import_closure"] = checker.import_closure(module)
            self.assertEqual(actual["direct_imports"], expected["direct_imports"])
            with self.assertRaisesRegex(RuntimeError, "import_closure"):
                checker.verify_receipt(actual, expected, module)
            data = json.loads((root / "dag/derivation_dag.json").read_text(encoding="utf-8"))
            # Only this module's receipt in the inventory: its direct imports are unchanged, so only
            # the closure can catch the edit (the inventory is checked before the nodes).
            data["lean_inventory"] = [e for e in data["lean_inventory"] if e["module"] == module]
            with self.assertRaisesRegex(ValueError, "computation_binary_coding_verification.json import_closure "
                                                    "SHA-256 mismatch for lean4/TorsorAndOperations.lean"):
                validator.validate_dag_data(data, root=root)


def _load_validator():
    import importlib.util as iu
    vspec = iu.spec_from_file_location("dag_validator", ROOT / "scripts/validate_derivation_dag.py")
    validator = iu.module_from_spec(vspec)
    vspec.loader.exec_module(validator)
    return validator


class ImportClosureCompletenessTests(unittest.TestCase):
    """Regressions from the PR #46 review: the closure must be complete, both in the receipt and in the parser."""

    def _validate_with_receipt(self, module, mutate):
        validator = _load_validator()
        receipt_path = ROOT / checker.RECEIPTS[module]
        tampered = json.loads(receipt_path.read_text(encoding="utf-8"))
        mutate(tampered)
        dag = json.loads((ROOT / "dag/derivation_dag.json").read_text(encoding="utf-8"))
        original_read_text = Path.read_text

        def read_text(path, *args, **kwargs):
            if path.resolve() == receipt_path.resolve():
                return json.dumps(tampered)
            return original_read_text(path, *args, **kwargs)

        with patch.object(Path, "read_text", read_text):
            validator.validate_dag_data(dag, root=ROOT)

    def test_dag_validator_rejects_omission_of_transitive_import(self):
        module, removed = "Computation.BinaryCoding", "lean4/TorsorAndOperations.lean"
        receipt = json.loads((ROOT / checker.RECEIPTS[module]).read_text(encoding="utf-8"))
        self.assertIn(removed, receipt["import_closure"])
        self.assertNotIn(removed, receipt.get("direct_imports", {}))
        with self.assertRaisesRegex(ValueError, "import_closure omits transitive import lean4/TorsorAndOperations.lean"):
            self._validate_with_receipt(module, lambda r: r["import_closure"].pop(removed))

    def test_dag_validator_rejects_a_source_outside_the_closure(self):
        module, extra = "Computation.BinaryCoding", "lean4/Computation/Rewriting.lean"
        self.assertNotIn(extra, checker.import_closure(module))
        with self.assertRaisesRegex(ValueError, "import_closure lists lean4/Computation/Rewriting.lean"):
            self._validate_with_receipt(module, lambda r: r["import_closure"].update(
                {extra: checker.hashlib.sha256((ROOT / extra).read_bytes()).hexdigest()}))

    def test_closure_parser_follows_every_import_form(self):
        forms = ["import {m}", "public import {m}", "meta import {m}", "public meta import {m}",
                 "import all {m}", "  import {m} -- trailing comment"]
        validator = _load_validator()
        for form in forms:
            with self.subTest(form=form), tempfile.TemporaryDirectory() as td:
                root = Path(td)
                (root / "lean4").mkdir()
                (root / "lean4/ScratchRoot.lean").write_text("module\n\nimport ScratchMiddle\n", encoding="utf-8")
                (root / "lean4/ScratchMiddle.lean").write_text(form.format(m="ScratchLeaf") + "\n", encoding="utf-8")
                (root / "lean4/ScratchLeaf.lean").write_text("def witness := 1\n", encoding="utf-8")
                with patch.object(checker, "ROOT", root):
                    closure = checker.import_closure("ScratchRoot")
                self.assertEqual(sorted(closure), ["lean4/ScratchLeaf.lean", "lean4/ScratchMiddle.lean"])
                self.assertEqual(validator.lean_import_closure_files(root, "ScratchRoot"), sorted(closure))

    def test_checker_and_validator_read_the_same_closure(self):
        validator = _load_validator()
        for module in checker.MODULES:
            with self.subTest(module=module):
                self.assertEqual(sorted(checker.import_closure(module)),
                                 validator.lean_import_closure_files(ROOT, module))


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "Real Lean mutation tests run in the Lean CI job")
class CompilableMutationTests(unittest.TestCase):
    def test_crlf_source_census_preserves_theorem_dependencies(self):
        import hashlib

        source = (ROOT / "lean4/ZeroEquivalence.lean").read_text(encoding="utf-8")
        expected = json.loads((ROOT / checker.RECEIPTS["ZeroEquivalence"]).read_text(encoding="utf-8"))
        tmp_ctx, root = self._make_temp_workspace()
        with tmp_ctx, patch.object(checker, "ROOT", root):
            raw = source.replace("\n", "\r\n").encode("utf-8")
            (root / "lean4/ZeroEquivalence.lean").write_bytes(raw)
            actual = checker.check("ZeroEquivalence")
            self.assertEqual(actual["source_sha256"], hashlib.sha256(raw).hexdigest())
            self.assertEqual(actual["theorems_checked"], expected["theorems_checked"])
            self.assertEqual(checker._dependency_sets(actual), checker._dependency_sets(expected))

    @staticmethod
    def _make_temp_workspace():
        base = ROOT / ".lake" / "mutation-tests"
        base.mkdir(parents=True, exist_ok=True)
        tmp = tempfile.TemporaryDirectory(prefix="omega-mutation-", dir=base)
        root = Path(tmp.name)
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            shutil.copyfile(ROOT / name, root / name)
        shutil.copytree(ROOT / "lean4", root / "lean4")
        return tmp, root

    def test_unused_theorem_removal_and_weakening_are_rejected(self):
        expected = json.loads((ROOT / checker.RECEIPTS["ZeroEquivalence"]).read_text(encoding="utf-8"))
        original = (ROOT / "lean4/ZeroEquivalence.lean").read_text(encoding="utf-8")
        prefix = original.split("theorem static_kernel_does_not_determine_terminal", 1)[0]
        end = "end OmegaCodex.ZeroEquivalence\n"
        variants = {
            "remove": prefix + end,
            "weaken": prefix + "theorem static_kernel_does_not_determine_terminal "
                "(K : Kernel α β) (q : ResidualQuotient K) : True := True.intro\n\n" + end,
        }
        tmp_ctx, root = self._make_temp_workspace()
        with tmp_ctx:
            for label, source in variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/ZeroEquivalence.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("ZeroEquivalence")  # The altered source really compiles.
                    self.assertEqual(actual["theorems_checked"], 61 if label == "remove" else 62)
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected, "ZeroEquivalence")
                    # Deliberate regeneration can accept drift, but needs mathematical review.
                    checker.verify_receipt(actual, copy.deepcopy(actual), "ZeroEquivalence")

    def test_profile_preorder_der25_theorem_removal_and_weakening_are_rejected(self):
        expected = json.loads(
            (ROOT / checker.RECEIPTS["ProfilePreorderAndGenerator"]).read_text(encoding="utf-8")
        )
        original = (ROOT / "lean4/ProfilePreorderAndGenerator.lean").read_text(encoding="utf-8")
        target_decl_der25 = (
            "/-- At `n = 3`, 1-stick configurations simultaneously witness mirror collapse\n"
            "    (`hamming3 stick3Left stick3Right = 2`, `reflResidual3 stick3Left stick3Right = 0`)\n"
            "    and positive non-mirror reflection residual\n"
            "    (`hamming3 stick3Left stick3Mid = 2`, `reflResidual3 stick3Left stick3Mid = 2`),\n"
            "    establishing `n = 3` as the minimal 1-stick carrier threshold (`N19`). -/\n"
            "theorem n3_minimal_single_stick_reflection_witness :\n"
            "    hamming3 stick3Left stick3Right = 2 ∧\n"
            "    reflResidual3 stick3Left stick3Right = 0 ∧\n"
            "    hamming3 stick3Left stick3Mid = 2 ∧\n"
            "    reflResidual3 stick3Left stick3Mid = 2 := by\n"
            "  decide\n"
        )
        target_decl_der26 = (
            "/-- Any memory carrier with `mCard < 2 ^ k` states fails to injectively separate\n"
            "    all `2 ^ k` binary histories of length `k`. -/\n"
            "theorem multi_round_memory_collision_of_lt_pow2 (k mCard : Nat) (encode : Nat → Nat)\n"
            "    (hbound : ∀ h < 2 ^ k, encode h < mCard)\n"
            "    (hlt : mCard < 2 ^ k) :\n"
            "    ¬ (∀ h1 < 2 ^ k, ∀ h2 < 2 ^ k, encode h1 = encode h2 → h1 = h2) := by\n"
            "  intro hinj\n"
            "  have hle := multi_round_memory_capacity_lower_bound k mCard encode hbound hinj\n"
            "  omega\n"
        )
        self.assertIn(target_decl_der25, original)
        self.assertIn(target_decl_der26, original)
        variants = {
            "remove_der25": original.replace(target_decl_der25, "", 1),
            "weaken_der25_with_omega": original.replace(
                target_decl_der25,
                "theorem n3_minimal_single_stick_reflection_witness : (0 : Nat) < 1 := by omega\n",
                1,
            ),
            "remove_der26": original.replace(target_decl_der26, "", 1),
            "weaken_der26_to_true": original.replace(
                target_decl_der26,
                "theorem multi_round_memory_collision_of_lt_pow2 : True := True.intro\n",
                1,
            ),
        }
        tmp_ctx, root = self._make_temp_workspace()
        with tmp_ctx:
            for label, source in variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/ProfilePreorderAndGenerator.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("ProfilePreorderAndGenerator")
                    self.assertEqual(
                        actual["theorems_checked"],
                        83 if label.startswith("remove") else 84,
                    )
                    if label == "weaken_der26_to_true":
                        self.assertEqual(
                            actual["dependencies"]["multi_round_memory_collision_of_lt_pow2"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected, "ProfilePreorderAndGenerator")

    def test_local_global_der27_theorem_removal_and_weakening_are_rejected(self):
        expected = json.loads(
            (ROOT / checker.RECEIPTS["LocalGlobalObstruction"]).read_text(encoding="utf-8")
        )
        original = (ROOT / "lean4/LocalGlobalObstruction.lean").read_text(encoding="utf-8")
        target_decl = (
            "/-- General transitive uniformity theorem: if `σ` acts transitively on `{0, ..., n - 1}`\n"
            "    from `0` and leaves `weightedL1Gen w` invariant on unit cochains, then all `n` edge\n"
            "    weights equal `w 0` and `weightedL1Gen w v n = w 0 * unweightedL1Gen v n` for every cochain `v`. -/\n"
            "theorem transitive_action_forces_uniform_weights_general (w : Nat → Nat) (σ : Nat → Nat) (n : Nat)\n"
            "    (hpos : 1 ≤ n)\n"
            "    (hclosed : ∀ e < n, σ e < n)\n"
            "    (hinv : ∀ e < n, weightedL1Gen w (unitCochain (σ e)) n = weightedL1Gen w (unitCochain e) n)\n"
            "    (htrans : ∀ e < n, ∃ k : Nat, iterEdge σ k 0 = e) :\n"
            "    (∀ e < n, w e = w 0) ∧\n"
            "    (∀ v : Nat → Int, weightedL1Gen w v n = w 0 * unweightedL1Gen v n) := by\n"
            "  have horb := symmetry_forces_orbit_equal_weights_general w σ n hclosed hinv\n"
            "  have hunif : ∀ e < n, w e = w 0 := by\n"
            "    intro e he\n"
            "    rcases htrans e he with ⟨k, hk⟩\n"
            "    have hk0 := (horb k 0 hpos).2\n"
            "    rw [← hk]\n"
            "    exact hk0\n"
            "  exact ⟨hunif, fun v => uniform_weights_factor_l1_general w v n (w 0) hunif⟩\n"
        )
        target_der30 = (
            "/-- Exactness of the unsigned `𝔽₂` triangle cochain complex (`ker d₁ = im d₀` on `Δ²`),\n"
            "    with canonical basepoint-0 primitive `primTriangleF2`. -/\n"
            "theorem triangle_f2_exact_iff (h : Cochain1F2) :\n"
            "    (d1UnsignedF2 h = false ↔ d0UnsignedF2 (primTriangleF2 h) = h) ∧\n"
            "    (d1UnsignedF2 h = false ↔ ∃ c : Cochain0F2, d0UnsignedF2 c = h) := by\n"
            "  have h1 : d1UnsignedF2 h = false ↔ d0UnsignedF2 (primTriangleF2 h) = h := by\n"
            "    cases h with\n"
            "    | mk e01 rest =>\n"
            "      cases rest with\n"
            "      | mk e12 e02 =>\n"
            "        cases e01 <;> cases e12 <;> cases e02 <;> decide\n"
            "  refine ⟨h1, ?_⟩\n"
            "  constructor\n"
            "  · intro hd1\n"
            "    exact ⟨primTriangleF2 h, h1.mp hd1⟩\n"
            "  · rintro ⟨c, rfl⟩\n"
            "    exact oq02_unsigned_f2_complex_holds c\n"
        )
        self.assertIn(target_decl, original)
        self.assertIn(target_der30, original)
        variants = {
            "remove": original.replace(target_decl, "", 1),
            "weaken": original.replace(
                target_decl,
                "theorem transitive_action_forces_uniform_weights_general : (0 : Nat) < 1 := by omega\n",
                1,
            ),
            "remove_der30": original.replace(target_der30, "", 1),
            "weaken_der30": original.replace(
                target_der30,
                "theorem triangle_f2_exact_iff : (0 : Nat) < 1 := by omega\n",
                1,
            ),
        }
        tmp_ctx, root = self._make_temp_workspace()
        with tmp_ctx:
            for label, source in variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/LocalGlobalObstruction.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("LocalGlobalObstruction")
                    self.assertEqual(
                        actual["theorems_checked"],
                        35 if label.startswith("remove") else 36,
                    )
                    if label == "weaken":
                        self.assertEqual(
                            expected["dependencies"]["transitive_action_forces_uniform_weights_general"],
                            [],
                        )
                        self.assertEqual(
                            set(actual["dependencies"]["transitive_action_forces_uniform_weights_general"]),
                            {"propext", "Quot.sound"},
                        )
                    if label == "weaken_der30":
                        self.assertEqual(
                            expected["dependencies"]["triangle_f2_exact_iff"],
                            [],
                        )
                        self.assertEqual(
                            set(actual["dependencies"]["triangle_f2_exact_iff"]),
                            {"propext", "Quot.sound"},
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected, "LocalGlobalObstruction")

    def test_torsor_der29_and_internal_metatheory_der28_mutations_are_rejected(self):
        expected_torsor = json.loads(
            (ROOT / checker.RECEIPTS["TorsorAndOperations"]).read_text(encoding="utf-8")
        )
        orig_torsor = (ROOT / "lean4/TorsorAndOperations.lean").read_text(encoding="utf-8")
        target_der29 = (
            "/-- `pairToFin3` intertwines both `diagSwap` and `transposePair` on `Bool × Bool` with\n"
            "    the canonical `Fin 3` symmetry `swap3`, and pulls back the 2-element invariant offer\n"
            "    `offer12` to the primitive difference classifier `difference p.1 p.2`. -/\n"
            "theorem pairToFin3_intertwines_swap3_and_offer12 (p : Bool × Bool) :\n"
            "    pairToFin3 (diagSwap p) = swap3 (pairToFin3 p) ∧\n"
            "    pairToFin3 (transposePair p) = swap3 (pairToFin3 p) ∧\n"
            "    offer12 (pairToFin3 p) = difference p.1 p.2 := by\n"
            "  cases p with\n"
            "  | mk x y =>\n"
            "      cases x <;> cases y <;> exact ⟨rfl, rfl, rfl⟩\n"
        )
        self.assertIn(target_der29, orig_torsor)
        torsor_variants = {
            "remove_der29": orig_torsor.replace(target_der29, "", 1),
            "weaken_der29": orig_torsor.replace(
                target_der29,
                "theorem pairToFin3_intertwines_swap3_and_offer12 : (false = false ↔ true = true) := by simp\n",
                1,
            ),
        }

        expected_im = json.loads(
            (ROOT / checker.RECEIPTS["InternalMetatheory"]).read_text(encoding="utf-8")
        )
        orig_im = (ROOT / "lean4/InternalMetatheory.lean").read_text(encoding="utf-8")
        target_der28 = (
            "/-- For a singleton view `[v]`, the list-all carrier bound reduces to `decide (v < n)`. -/\n"
            "theorem singleton_view_bounded_eq (n v : Nat) :\n"
            "    ([v] : View).all (fun p => decide (p < n)) = decide (v < n) := by\n"
            "  exact Bool.and_true (decide (v < n))\n"
        )
        self.assertIn(target_der28, orig_im)
        im_variants = {
            "weaken_der28": orig_im.replace(
                target_der28,
                "theorem singleton_view_bounded_eq (n v : Nat) :\n"
                "    ([v] : View).all (fun p => decide (p < n)) = decide (v < n) := by\n"
                "  simp\n",
                1,
            ),
        }

        tmp_ctx, root = self._make_temp_workspace()
        with tmp_ctx:
            for label, source in torsor_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/TorsorAndOperations.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("TorsorAndOperations")
                    self.assertEqual(
                        actual["theorems_checked"],
                        41 if label == "remove_der29" else 42,
                    )
                    if label == "weaken_der29":
                        self.assertEqual(
                            expected_torsor["dependencies"]["pairToFin3_intertwines_swap3_and_offer12"],
                            [],
                        )
                        self.assertEqual(
                            actual["dependencies"]["pairToFin3_intertwines_swap3_and_offer12"],
                            ["propext"],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_torsor, "TorsorAndOperations")
            (root / "lean4/TorsorAndOperations.lean").write_bytes(orig_torsor.encode("utf-8"))

            for label, source in im_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/InternalMetatheory.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("InternalMetatheory")
                    self.assertEqual(actual["theorems_checked"], 35)
                    self.assertEqual(
                        expected_im["dependencies"]["singleton_view_bounded_eq"],
                        [],
                    )
                    self.assertIn(
                        "propext",
                        actual["dependencies"]["singleton_view_bounded_eq"],
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_im, "InternalMetatheory")

    def test_wdp_slice_der34_to_der37_theorem_removal_and_weakening_are_rejected(self):
        expected_fd = json.loads(
            (ROOT / checker.RECEIPTS["WitnessedDifference.FiniteDistinction"]).read_text(encoding="utf-8")
        )
        orig_fd = (ROOT / "lean4/WitnessedDifference/FiniteDistinction.lean").read_text(encoding="utf-8")
        target_fd = (
            "/-- Theorem WD2-T5 (unfactored report counterexample, §7): On `S = {0, 1}` with constant\n"
            "observation `p = 0` and identity update `u_a(s) = s`, states `0` and `1` are related at every\n"
            "horizon `n`, yet the unfactored report `r(s, a) = s` separates them on a one-letter word. -/\n"
            "theorem unfactored_report_splits_r0 :\n"
            "    let observe : Nat → Nat := fun _ => 0\n"
            "    let update : Nat → Nat → Nat := fun s _ => s\n"
            "    let alphabet : List Nat := [0]\n"
            "    let unfactoredReport : Nat → Nat → Nat := fun s _ => s\n"
            "    (∀ n : Nat, related observe update alphabet n 0 1 = true) ∧\n"
            "      reportTrace update unfactoredReport 0 [0] ≠ reportTrace update unfactoredReport 1 [0] := by\n"
            "  intro observe update alphabet unfactoredReport\n"
            "  refine ⟨?_, by decide⟩\n"
            "  intro n\n"
            "  induction n with\n"
            "  | zero => rfl\n"
            "  | succ n ih =>\n"
            "      change (true && (related observe update alphabet n 0 1 && true)) = true\n"
            "      rw [Bool.true_and, Bool.and_true]\n"
            "      exact ih\n"
        )
        self.assertIn(target_fd, orig_fd)
        fd_variants = {
            "remove_fd": orig_fd.replace(target_fd, "", 1),
            "weaken_fd": orig_fd.replace(
                target_fd,
                "theorem unfactored_report_splits_r0 : (0 : Nat) < 1 := by omega\n",
                1,
            ),
        }

        expected_s25 = json.loads(
            (ROOT / checker.RECEIPTS["WitnessedDifference.Source25PairTransport"]).read_text(encoding="utf-8")
        )
        orig_s25 = (ROOT / "lean4/WitnessedDifference/Source25PairTransport.lean").read_text(encoding="utf-8")
        target_s25 = (
            "theorem every_partial_run_and_paid_trace_preserved (initial : State) (events : List Change) :\n"
            "    execute nativeFormulaStep initial events = execute sourceStep initial events := by\n"
            "  rw [all_declared_steps_preserved_and_reflected]\n"
        )
        self.assertIn(target_s25, orig_s25)
        s25_variants = {
            "weaken_s25_to_true": orig_s25.replace(
                target_s25,
                "theorem every_partial_run_and_paid_trace_preserved : True := True.intro\n",
                1,
            ),
        }

        tmp_ctx, root = self._make_temp_workspace()
        with tmp_ctx:
            for label, source in fd_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/FiniteDistinction.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.FiniteDistinction")
                    self.assertEqual(
                        actual["theorems_checked"],
                        33 if label == "remove_fd" else 34,
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_fd, "WitnessedDifference.FiniteDistinction")
            (root / "lean4/WitnessedDifference/FiniteDistinction.lean").write_bytes(orig_fd.encode("utf-8"))

            for label, source in s25_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/Source25PairTransport.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.Source25PairTransport")
                    self.assertEqual(actual["theorems_checked"], 10)
                    self.assertEqual(
                        actual["dependencies"]["every_partial_run_and_paid_trace_preserved"],
                        [],
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_s25, "WitnessedDifference.Source25PairTransport")
            (root / "lean4/WitnessedDifference/Source25PairTransport.lean").write_bytes(orig_s25.encode("utf-8"))

            expected_obs = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.Obstruction"]).read_text(encoding="utf-8")
            )
            orig_obs = (ROOT / "lean4/WitnessedDifference/Obstruction.lean").read_text(encoding="utf-8")
            target_obs = (
                "theorem observer_exact_class_stays_exact {Q R : Type}\n"
                "    (O : Q → R) (Φ : Q → Int) (ΦO : R → Int)\n"
                "    (lower : ∀ y r, O r = y → ΦO y ≤ Φ r)\n"
                "    (glb : ∀ y b, (∀ r, O r = y → b ≤ Φ r) → b ≤ ΦO y)\n"
                "    (Φ_nonneg : ∀ r, 0 ≤ Φ r) (q : Q) (hexact : Φ q = 0) :\n"
                "    ΦO (O q) = 0 := by\n"
                "  have hupper := lower (O q) q rfl\n"
                "  have hlower : 0 ≤ ΦO (O q) := glb (O q) 0 (fun r _ => Φ_nonneg r)\n"
                "  omega\n"
            )
            self.assertIn(target_obs, orig_obs)
            obs_variants = {
                "remove_obs": orig_obs.replace(target_obs, "", 1),
                "weaken_obs": orig_obs.replace(
                    target_obs,
                    "theorem observer_exact_class_stays_exact : True := True.intro\n",
                    1,
                ),
            }
            for label, source in obs_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/Obstruction.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.Obstruction")
                    self.assertEqual(
                        actual["theorems_checked"],
                        30 if label == "remove_obs" else 31,
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_obs, "WitnessedDifference.Obstruction")
            (root / "lean4/WitnessedDifference/Obstruction.lean").write_bytes(orig_obs.encode("utf-8"))

            expected_bor = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.BridgeObligationReductions"]).read_text(encoding="utf-8")
            )
            orig_bor = (ROOT / "lean4/WitnessedDifference/BridgeObligationReductions.lean").read_text(encoding="utf-8")
            target_bor = (
                "/-- Adding a direct shortcut/witness edge between the two endpoints reduces their\n"
                "combinatorial graph distance to `1`, which satisfies `1 ≤ 2 * d + 2` for every\n"
                "fixed radius `d ≥ 0`. -/\n"
                "theorem shortcut_edge_repair_restores_radius_one_visibility (d : Nat) :\n"
                "    let shortcutDist := 1\n"
                "    shortcutDist ≤ 2 * d + 2 := by\n"
                "  omega\n"
            )
            self.assertIn(target_bor, orig_bor)
            bor_variants = {
                "remove_bor": orig_bor.replace(target_bor, "", 1),
                "weaken_bor": orig_bor.replace(
                    target_bor,
                    "theorem shortcut_edge_repair_restores_radius_one_visibility : True := True.intro\n",
                    1,
                ),
            }
            for label, source in bor_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/BridgeObligationReductions.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.BridgeObligationReductions")
                    self.assertEqual(
                        actual["theorems_checked"],
                        expected_bor["theorems_checked"] - 1
                        if label == "remove_bor"
                        else expected_bor["theorems_checked"],
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_bor, "WitnessedDifference.BridgeObligationReductions")
            (root / "lean4/WitnessedDifference/BridgeObligationReductions.lean").write_bytes(orig_bor.encode("utf-8"))

            expected_giq = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.GaussianIntQuantumReadout"]).read_text(encoding="utf-8")
            )
            orig_giq = (ROOT / "lean4/WitnessedDifference/GaussianIntQuantumReadout.lean").read_text(encoding="utf-8")
            target_giq = (
                "/-- Discrete Noether charge conservation on a 2-vertex interval: if local continuity holds at both\n"
                "sites (`(q0' - q0) + j01 = 0` and `(q1' - q1) - j01 = 0`), then total charge `q0' + q1' = q0 + q1`. -/\n"
                "theorem discrete_noether_charge_conserved (q0 q1 q0' q1' j01 : Int)\n"
                "    (h0 : (q0' - q0) + j01 = 0) (h1 : (q1' - q1) - j01 = 0) :\n"
                "    q0' + q1' = q0 + q1 := by\n"
                "  omega\n"
            )
            self.assertIn(target_giq, orig_giq)
            giq_variants = {
                "remove_giq": orig_giq.replace(target_giq, "", 1),
                "weaken_giq": orig_giq.replace(
                    target_giq,
                    "theorem discrete_noether_charge_conserved : True := True.intro\n",
                    1,
                ),
            }
            for label, source in giq_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/GaussianIntQuantumReadout.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.GaussianIntQuantumReadout")
                    self.assertEqual(
                        actual["theorems_checked"],
                        23 if label == "remove_giq" else 24,
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_giq, "WitnessedDifference.GaussianIntQuantumReadout")

    def test_layer6_scheduling_and_algebraic_ast_mutations_are_rejected(self):
        tmp_ctx, root = self._make_temp_workspace()
        with tmp_ctx:
            # 1. WitnessedDifference.GuardedScheduleTopology (DER-57, 29 theorems)
            expected_gst = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.GuardedScheduleTopology"]).read_text(encoding="utf-8")
            )
            orig_gst = (ROOT / "lean4/WitnessedDifference/GuardedScheduleTopology.lean").read_text(encoding="utf-8")
            target_gst = (
                "/-- With `active` tasks already open, a block is legal in every refinement\n"
                "exactly when `active + starts ≤ capacity`. The premise prevents truncated\n"
                "subtraction from misrepresenting an already over-capacity source. -/\n"
                "theorem block_capacity_iff (capacity active : Nat) (block : List Bool)\n"
                "    (admitted : active ≤ capacity) :\n"
                "    (∀ order, order.Perm block →\n"
                "      ∃ result, run countStep (capacity - active) order = some result) ↔\n"
                "        active + starts block ≤ capacity := by\n"
                "  constructor\n"
                "  · intro all\n"
                "    have bound := (all_refinements_replay_iff (capacity - active) block).mp all\n"
                "    clear all\n"
                "    omega\n"
                "  · intro bound\n"
                "    apply (all_refinements_replay_iff (capacity - active) block).mpr\n"
                "    omega\n"
            )
            self.assertIn(target_gst, orig_gst)
            gst_variants = {
                "remove_gst": orig_gst.replace(target_gst, "", 1),
                "weaken_gst_to_true": orig_gst.replace(
                    target_gst,
                    "theorem block_capacity_iff : True := True.intro\n",
                    1,
                ),
            }
            for label, source in gst_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/GuardedScheduleTopology.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.GuardedScheduleTopology")
                    self.assertEqual(
                        actual["theorems_checked"],
                        28 if label == "remove_gst" else 29,
                    )
                    if label == "weaken_gst_to_true":
                        self.assertEqual(
                            actual["dependencies"]["block_capacity_iff"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_gst, "WitnessedDifference.GuardedScheduleTopology")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "WitnessedDifference.GuardedScheduleTopology")
            (root / "lean4/WitnessedDifference/GuardedScheduleTopology.lean").write_bytes(orig_gst.encode("utf-8"))

            # 2. WitnessedDifference.AdditiveTensorCompletion (DER-60, 54 theorems)
            expected_atc = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.AdditiveTensorCompletion"]).read_text(encoding="utf-8")
            )
            orig_atc = (ROOT / "lean4/WitnessedDifference/AdditiveTensorCompletion.lean").read_text(encoding="utf-8")
            target_atc = (
                "/-- Every biadditive map factors through the tensor carrier. -/\n"
                "theorem tensorFactor_factors {X Y : Type u} {G : AbelianGroup.{u}}\n"
                "    (B : BiadditiveMap X Y G) (a : Signed X) (b : Signed Y) :\n"
                "    (tensorFactor B).toFun (tensor a b) = B.toFun a b := by\n"
                "  let h : GroupHom (signedGroup X) G := {\n"
                "    toFun := fun a => (tensorFactor B).toFun (tensor a b)\n"
                "    map_zero := by rw [tensor_zero_left, (tensorFactor B).map_zero]\n"
                "    map_add := by\n"
                "      intro a a'\n"
                "      rw [tensor_add_left, (tensorFactor B).map_add]\n"
                "    map_neg := by\n"
                "      intro a\n"
                "      rw [tensor_neg_left, (tensorFactor B).map_neg]\n"
                "  }\n"
                "  have hh := signedHom_eq_lift G h\n"
                "  have hk := signedHom_eq_lift G (B.leftHom b)\n"
                "  have generators : ∀ x,\n"
                "      h.toFun (signedUnit x) = (B.leftHom b).toFun (signedUnit x) := by\n"
                "    intro x\n"
                "    exact tensorFactor_right_generator B x b\n"
                "  have equal : h = B.leftHom b := by\n"
                "    calc\n"
                "      h = signedLiftHom G (fun x => h.toFun (signedUnit x)) := hh\n"
                "      _ = signedLiftHom G (fun x => (B.leftHom b).toFun (signedUnit x)) := by\n"
                "        apply GroupHom.ext\n"
                "        intro s\n"
                "        apply congrArg (fun g => signedLift G g s)\n"
                "        funext x\n"
                "        exact generators x\n"
                "      _ = B.leftHom b := hk.symm\n"
                "  exact congrArg (fun k => k.toFun a) equal\n"
            )
            self.assertIn(target_atc, orig_atc)
            atc_variants = {
                "remove_atc": orig_atc.replace(target_atc, "", 1),
                "weaken_atc_to_true": orig_atc.replace(
                    target_atc,
                    "theorem tensorFactor_factors : True := True.intro\n",
                    1,
                ),
            }
            for label, source in atc_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/AdditiveTensorCompletion.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.AdditiveTensorCompletion")
                    self.assertEqual(
                        actual["theorems_checked"],
                        53 if label == "remove_atc" else 54,
                    )
                    if label == "weaken_atc_to_true":
                        self.assertEqual(
                            actual["dependencies"]["tensorFactor_factors"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_atc, "WitnessedDifference.AdditiveTensorCompletion")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "WitnessedDifference.AdditiveTensorCompletion")
            (root / "lean4/WitnessedDifference/AdditiveTensorCompletion.lean").write_bytes(orig_atc.encode("utf-8"))

            # 3. WitnessedDifference.DaggerObserverPairing (DER-61, 16 theorems)
            expected_dop = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.DaggerObserverPairing"]).read_text(encoding="utf-8")
            )
            orig_dop = (ROOT / "lean4/WitnessedDifference/DaggerObserverPairing.lean").read_text(encoding="utf-8")
            target_dop = (
                "/-- The additive extension is itself involutive. -/\n"
                "theorem signedDagger_involutive {X : Type u} (I : GeneratorDagger X)\n"
                "    (a : Signed X) : signedDagger I (signedDagger I a) = a := by\n"
                "  let twice := composeHom (signedDaggerHom I) (signedDaggerHom I)\n"
                "  have h : twice = identityHom (signedGroup X) := by\n"
                "    apply signedHom_ext_units\n"
                "    intro x\n"
                "    change signedDagger I (signedDagger I (signedUnit x)) = signedUnit x\n"
                "    rw [signedDagger_unit, signedDagger_unit, I.involutive]\n"
                "  exact congrArg (fun k => k.toFun a) h\n"
            )
            self.assertIn(target_dop, orig_dop)
            dop_variants = {
                "remove_dop": orig_dop.replace(target_dop, "", 1),
                "weaken_dop_to_true": orig_dop.replace(
                    target_dop,
                    "theorem signedDagger_involutive : True := True.intro\n",
                    1,
                ),
            }
            for label, source in dop_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/DaggerObserverPairing.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.DaggerObserverPairing")
                    self.assertEqual(
                        actual["theorems_checked"],
                        15 if label == "remove_dop" else 16,
                    )
                    if label == "weaken_dop_to_true":
                        self.assertEqual(
                            actual["dependencies"]["signedDagger_involutive"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_dop, "WitnessedDifference.DaggerObserverPairing")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "WitnessedDifference.DaggerObserverPairing")
            (root / "lean4/WitnessedDifference/DaggerObserverPairing.lean").write_bytes(orig_dop.encode("utf-8"))

    def test_layer6_foundations_transport_and_batches_ast_mutations_are_rejected(self):
        tmp_ctx, root = self._make_temp_workspace()
        with tmp_ctx:
            # 1. WitnessedDifference.FoundationalBridges (DER-58, 18 theorems)
            expected_fb = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.FoundationalBridges"]).read_text(encoding="utf-8")
            )
            orig_fb = (ROOT / "lean4/WitnessedDifference/FoundationalBridges.lean").read_text(encoding="utf-8")
            target_fb = (
                "theorem binary_triangle_coboundary_zero {V : Type} (f : V -> Bool) (a b c : V) :\n"
                "    bool_d1 (bool_d0 f) a b c = false := by\n"
                "  simp only [bool_d1, bool_d0, bool_xor]\n"
                "  cases f a <;> cases f b <;> cases f c <;> rfl\n"
            )
            self.assertIn(target_fb, orig_fb)
            fb_variants = {
                "remove_fb": orig_fb.replace(target_fb, "", 1),
                "weaken_fb_to_true": orig_fb.replace(
                    target_fb,
                    "theorem binary_triangle_coboundary_zero : True := True.intro\n",
                    1,
                ),
            }
            for label, source in fb_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/FoundationalBridges.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.FoundationalBridges")
                    self.assertEqual(
                        actual["theorems_checked"],
                        17 if label == "remove_fb" else 18,
                    )
                    if label == "weaken_fb_to_true":
                        self.assertEqual(
                            actual["dependencies"]["binary_triangle_coboundary_zero"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_fb, "WitnessedDifference.FoundationalBridges")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "WitnessedDifference.FoundationalBridges")
            (root / "lean4/WitnessedDifference/FoundationalBridges.lean").write_bytes(orig_fb.encode("utf-8"))

            # 2. WitnessedDifference.RootGaugeNormalization (DER-38, 13 theorems)
            expected_rgn = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.RootGaugeNormalization"]).read_text(encoding="utf-8")
            )
            orig_rgn = (ROOT / "lean4/WitnessedDifference/RootGaugeNormalization.lean").read_text(encoding="utf-8")
            target_rgn = (
                "theorem normal_is_idempotent (root : V) (e : Table V) :\n"
                "    normal root (normal root e) = normal root e := by\n"
                "  have hp : ∀ x, potential root (normal root e) x = 0 := by\n"
                "    intro x\n"
                "    by_cases h : x=root\n"
                "    · subst x; exact potential_at_root root _\n"
                "    · simp only [potential,if_neg h]\n"
                "      exact normal_column_at_nonroot root e x h\n"
                "  funext x y\n"
                "  simp only [normal,hp]\n"
                "  omega\n"
            )
            self.assertIn(target_rgn, orig_rgn)
            rgn_variants = {
                "remove_rgn": orig_rgn.replace(target_rgn, "", 1),
                "weaken_rgn_to_true": orig_rgn.replace(
                    target_rgn,
                    "theorem normal_is_idempotent : True := True.intro\n",
                    1,
                ),
            }
            for label, source in rgn_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/RootGaugeNormalization.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.RootGaugeNormalization")
                    self.assertEqual(
                        actual["theorems_checked"],
                        15 if label == "remove_rgn" else 16,
                    )
                    if label == "weaken_rgn_to_true":
                        self.assertEqual(
                            actual["dependencies"]["normal_is_idempotent"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_rgn, "WitnessedDifference.RootGaugeNormalization")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "WitnessedDifference.RootGaugeNormalization")
            (root / "lean4/WitnessedDifference/RootGaugeNormalization.lean").write_bytes(orig_rgn.encode("utf-8"))

            # 3. WitnessedDifference.SparseChainTransportBounds (DER-40, 27 theorems)
            expected_sctb = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.SparseChainTransportBounds"]).read_text(encoding="utf-8")
            )
            orig_sctb = (ROOT / "lean4/WitnessedDifference/SparseChainTransportBounds.lean").read_text(encoding="utf-8")
            target_sctb = (
                "theorem geometricSum_eq_powerSum (D r : Nat) : geometricSum D r = powerSum D r := by\n"
                "  induction r with\n"
                "  | zero => rfl\n"
                "  | succ r ih =>\n"
                "    change 1 + D * geometricSum D r = powerSum D r + D ^ r\n"
                "    rw [← ih, Nat.add_comm 1]\n"
                "    exact geometricSum_balance D r\n"
            )
            self.assertIn(target_sctb, orig_sctb)
            sctb_variants = {
                "remove_sctb": orig_sctb.replace(target_sctb, "", 1),
                "weaken_sctb_omega": orig_sctb.replace(
                    target_sctb,
                    "theorem geometricSum_eq_powerSum : (0 : Nat) < 1 := by omega\n",
                    1,
                ),
            }
            for label, source in sctb_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/SparseChainTransportBounds.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.SparseChainTransportBounds")
                    self.assertEqual(
                        actual["theorems_checked"],
                        44 if label == "remove_sctb" else 45,
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_sctb, "WitnessedDifference.SparseChainTransportBounds")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "WitnessedDifference.SparseChainTransportBounds")
            (root / "lean4/WitnessedDifference/SparseChainTransportBounds.lean").write_bytes(orig_sctb.encode("utf-8"))

            # 4. WitnessedDifference.BalancePreservingEdits (DER-71, 10 theorems)
            expected_bpe = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.BalancePreservingEdits"]).read_text(encoding="utf-8")
            )
            orig_bpe = (ROOT / "lean4/WitnessedDifference/BalancePreservingEdits.lean").read_text(encoding="utf-8")
            target_bpe = (
                "theorem three_faces_do_not_force_fourth :\n"
                "    cycle threeFaceCounter (0,1,3)=0 ∧ cycle threeFaceCounter (0,2,3)=0 ∧\n"
                "    cycle threeFaceCounter (1,2,3)=0 ∧ cycle threeFaceCounter (0,1,2)=1 := by\n"
                "  decide\n"
            )
            self.assertIn(target_bpe, orig_bpe)
            bpe_variants = {
                "remove_bpe": orig_bpe.replace(target_bpe, "", 1),
                "weaken_bpe_omega": orig_bpe.replace(
                    target_bpe,
                    "theorem three_faces_do_not_force_fourth : (0 : Nat) < 1 := by omega\n",
                    1,
                ),
            }
            for label, source in bpe_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/BalancePreservingEdits.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.BalancePreservingEdits")
                    self.assertEqual(
                        actual["theorems_checked"],
                        9 if label == "remove_bpe" else 10,
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_bpe, "WitnessedDifference.BalancePreservingEdits")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "WitnessedDifference.BalancePreservingEdits")
            (root / "lean4/WitnessedDifference/BalancePreservingEdits.lean").write_bytes(orig_bpe.encode("utf-8"))

            # 5. WitnessedDifference.WdpBatch13 (DER-75, 13 theorems)
            expected_wb13 = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.WdpBatch13"]).read_text(encoding="utf-8")
            )
            orig_wb13 = (ROOT / "lean4/WitnessedDifference/WdpBatch13.lean").read_text(encoding="utf-8")
            target_wb13 = (
                "/-- Triangle inequality for `Int.natAbs`: `(x + y).natAbs ≤ x.natAbs + y.natAbs`. -/\n"
                "theorem int_natAbs_add_le (x y : Int) : (x + y).natAbs ≤ x.natAbs + y.natAbs :=\n"
                "  Int.natAbs_add_le x y\n"
            )
            self.assertIn(target_wb13, orig_wb13)
            wb13_variants = {
                "remove_wb13": orig_wb13.replace(target_wb13, "", 1),
                "weaken_wb13_to_true": orig_wb13.replace(
                    target_wb13,
                    "theorem int_natAbs_add_le : True := True.intro\n",
                    1,
                ),
            }
            for label, source in wb13_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/WdpBatch13.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.WdpBatch13")
                    self.assertEqual(
                        actual["theorems_checked"],
                        12 if label == "remove_wb13" else 13,
                    )
                    if label == "weaken_wb13_to_true":
                        self.assertEqual(
                            actual["dependencies"]["int_natAbs_add_le"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_wb13, "WitnessedDifference.WdpBatch13")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "WitnessedDifference.WdpBatch13")
            (root / "lean4/WitnessedDifference/WdpBatch13.lean").write_bytes(orig_wb13.encode("utf-8"))

    def test_wave2_and_projection_obstruction_ast_mutations_are_rejected(self):
        tmp_ctx, root = self._make_temp_workspace()
        with tmp_ctx:
            # 1. WitnessedDifference.PointedRelation (TFQ-169, 7 theorems)
            expected_pr = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.PointedRelation"]).read_text(encoding="utf-8")
            )
            orig_pr = (ROOT / "lean4/WitnessedDifference/PointedRelation.lean").read_text(encoding="utf-8")
            target_pr = (
                "/-- Row WDP-CH01-P02 on finite carriers: a related pair on a one-point carrier\n"
                "that is not distinct, a distinct pair on a two-point carrier that is not\n"
                "related, and apartness from relatedness under irreflexivity. -/\n"
                "theorem pointed_relation_independence_fin :\n"
                "    (∃ (R : Fin 1 → Fin 1 → Prop) (a b : Fin 1), R a b ∧ a = b) ∧\n"
                "    (∃ (R : Fin 2 → Fin 2 → Prop) (a b : Fin 2), a ≠ b ∧ ¬ R a b) ∧\n"
                "    (∀ {X : Type} (R : X → X → Prop), (∀ x, ¬ R x x) → ∀ a b : X, R a b → a ≠ b) := by\n"
                "  refine ⟨⟨fun _ _ => True, 0, 0, trivial, rfl⟩, ⟨fun _ _ => False, 0, 1, by decide, id⟩, ?_⟩\n"
                "  intro X R hirrefl a b hrel heq\n"
                "  subst heq\n"
                "  exact hirrefl a hrel\n"
            )
            self.assertIn(target_pr, orig_pr)
            pr_variants = {
                "remove_pr": orig_pr.replace(target_pr, "", 1),
                "weaken_pr_omega": orig_pr.replace(
                    target_pr,
                    "theorem pointed_relation_independence_fin : (0 : Nat) < 1 := by omega\n",
                    1,
                ),
            }
            for label, source in pr_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/PointedRelation.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.PointedRelation")
                    self.assertEqual(
                        actual["theorems_checked"],
                        6 if label == "remove_pr" else 7,
                    )
                    if label == "weaken_pr_omega":
                        self.assertEqual(
                            actual["dependencies"]["pointed_relation_independence_fin"],
                            ["propext", "Quot.sound"],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_pr, "WitnessedDifference.PointedRelation")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "WitnessedDifference.PointedRelation")
            (root / "lean4/WitnessedDifference/PointedRelation.lean").write_bytes(orig_pr.encode("utf-8"))

            # 2. WitnessedDifference.TwoMoves (DER-85 / OWE-16, 9 theorems)
            expected_tm = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.TwoMoves"]).read_text(encoding="utf-8")
            )
            orig_tm = (ROOT / "lean4/WitnessedDifference/TwoMoves.lean").read_text(encoding="utf-8")
            prefix_tm = orig_tm.split("/-- Under the two moves, the polarised pairing", 1)[0]
            end_tm = "end WitnessedDifference.TwoMoves\n"
            tm_variants = {
                "remove_tm": prefix_tm + end_tm,
                "weaken_tm_to_true": prefix_tm + "theorem polar_is_the_readout : True := True.intro\n\n" + end_tm,
            }
            for label, source in tm_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/WitnessedDifference/TwoMoves.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.TwoMoves")
                    self.assertEqual(
                        actual["theorems_checked"],
                        8 if label == "remove_tm" else 9,
                    )
                    if label == "weaken_tm_to_true":
                        self.assertEqual(
                            actual["dependencies"]["polar_is_the_readout"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_tm, "WitnessedDifference.TwoMoves")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "WitnessedDifference.TwoMoves")
            (root / "lean4/WitnessedDifference/TwoMoves.lean").write_bytes(orig_tm.encode("utf-8"))

            # 3. ProjectionObstruction.DualWitness.ZeroGap (TFQ-202, 5 theorems)
            expected_zg = json.loads(
                (ROOT / checker.RECEIPTS["ProjectionObstruction.DualWitness.ZeroGap"]).read_text(encoding="utf-8")
            )
            orig_zg = (ROOT / "lean4/ProjectionObstruction/DualWitness/ZeroGap.lean").read_text(encoding="utf-8")
            target_zg = (
                "/-- Recurrence theorem: Applying `certificate_optimality` to `triangleCertificate` certifies that\n"
                "    no vertex gauge `gamma : Fin 3 -> Int` can reduce the triangle L1 holonomy defect below `1`. -/\n"
                "theorem triangle_certificate_optimal (gamma : Fin 3 -> Int) :\n"
                "    triangleSystem.primalObjective triangleCertificate.gammaStar <=\n"
                "      triangleSystem.primalObjective gamma :=\n"
                "  certificate_optimality triangleCertificate gamma\n"
            )
            self.assertIn(target_zg, orig_zg)
            zg_variants = {
                "remove_zg": orig_zg.replace(target_zg, "", 1),
                "weaken_zg_to_true": orig_zg.replace(
                    target_zg,
                    "theorem triangle_certificate_optimal : True := True.intro\n",
                    1,
                ),
            }
            for label, source in zg_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean4/ProjectionObstruction/DualWitness/ZeroGap.lean").write_bytes(
                        source.encode("utf-8")
                    )
                    actual = checker.check("ProjectionObstruction.DualWitness.ZeroGap")
                    self.assertEqual(
                        actual["theorems_checked"],
                        4 if label == "remove_zg" else 5,
                    )
                    if label == "weaken_zg_to_true":
                        self.assertEqual(
                            actual["dependencies"]["triangle_certificate_optimal"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(
                            actual, expected_zg, "ProjectionObstruction.DualWitness.ZeroGap"
                        )
                    checker.verify_receipt(
                        actual, copy.deepcopy(actual), "ProjectionObstruction.DualWitness.ZeroGap"
                    )
            (root / "lean4/ProjectionObstruction/DualWitness/ZeroGap.lean").write_bytes(
                orig_zg.encode("utf-8")
            )

            # 4. ProjectionObstruction.Factorization.AuthorizationBoundary (TFQ-196, 7 theorems)
            expected_ab = json.loads(
                (
                    ROOT / checker.RECEIPTS["ProjectionObstruction.Factorization.AuthorizationBoundary"]
                ).read_text(encoding="utf-8")
            )
            orig_ab = (
                ROOT / "lean4/ProjectionObstruction/Factorization/AuthorizationBoundary.lean"
            ).read_text(encoding="utf-8")
            target_ab = (
                "/-- Extra input that retains the erased distinction recovers validity. -/\n"
                "theorem extra_recovers_negative :\n"
                "    ∀ x, withExtra pNeg id (fun _ e => e) x = validNeg x := by\n"
                "  intro\n"
                "  rfl\n"
            )
            self.assertIn(target_ab, orig_ab)
            ab_variants = {
                "remove_ab": orig_ab.replace(target_ab, "", 1),
                "weaken_ab_omega": orig_ab.replace(
                    target_ab,
                    "theorem extra_recovers_negative : (0 : Nat) < 1 := by omega\n",
                    1,
                ),
            }
            for label, source in ab_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (
                        root / "lean4/ProjectionObstruction/Factorization/AuthorizationBoundary.lean"
                    ).write_bytes(source.encode("utf-8"))
                    actual = checker.check("ProjectionObstruction.Factorization.AuthorizationBoundary")
                    self.assertEqual(
                        actual["theorems_checked"],
                        6 if label == "remove_ab" else 7,
                    )
                    if label == "weaken_ab_omega":
                        self.assertEqual(
                            actual["dependencies"]["extra_recovers_negative"],
                            ["propext", "Quot.sound"],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(
                            actual,
                            expected_ab,
                            "ProjectionObstruction.Factorization.AuthorizationBoundary",
                        )
                    checker.verify_receipt(
                        actual,
                        copy.deepcopy(actual),
                        "ProjectionObstruction.Factorization.AuthorizationBoundary",
                    )
            (
                root / "lean4/ProjectionObstruction/Factorization/AuthorizationBoundary.lean"
            ).write_bytes(orig_ab.encode("utf-8"))

            # 5. ProjectionObstruction.HigherCell.Theorem41_Idempotence (TFQ-204, 6 theorems)
            expected_t41 = json.loads(
                (
                    ROOT / checker.RECEIPTS["ProjectionObstruction.HigherCell.Theorem41_Idempotence"]
                ).read_text(encoding="utf-8")
            )
            orig_t41 = (
                ROOT / "lean4/ProjectionObstruction/HigherCell/Theorem41_Idempotence.lean"
            ).read_text(encoding="utf-8")
            target_t41 = (
                "/-- Theorem 4.1 Part 3 (Tangent Annihilation):\n"
                "    The complementary normal projector Q_sigma annihilates the tangent space:\n"
                "    Q_sigma(P_sigma(Z)) = 0. -/\n"
                "theorem theorem41_normal_annihilates_tangent (Z : V.E) :\n"
                "    V.Q_sigma (V.P_sigma Z) = V.zero := by\n"
                "  dsimp [Q_sigma]\n"
                "  rw [theorem41_idempotence]\n"
                "  exact V.sub_self (V.P_sigma Z)\n"
            )
            self.assertIn(target_t41, orig_t41)
            t41_variants = {
                "remove_t41": orig_t41.replace(target_t41, "", 1),
                "weaken_t41_to_true": orig_t41.replace(
                    target_t41,
                    "theorem theorem41_normal_annihilates_tangent : True := True.intro\n",
                    1,
                ),
            }
            for label, source in t41_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (
                        root / "lean4/ProjectionObstruction/HigherCell/Theorem41_Idempotence.lean"
                    ).write_bytes(source.encode("utf-8"))
                    actual = checker.check("ProjectionObstruction.HigherCell.Theorem41_Idempotence")
                    self.assertEqual(
                        actual["theorems_checked"],
                        5 if label == "remove_t41" else 6,
                    )
                    if label == "weaken_t41_to_true":
                        self.assertEqual(
                            actual["dependencies"]["theorem41_normal_annihilates_tangent"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(
                            actual,
                            expected_t41,
                            "ProjectionObstruction.HigherCell.Theorem41_Idempotence",
                        )
                    checker.verify_receipt(
                        actual,
                        copy.deepcopy(actual),
                        "ProjectionObstruction.HigherCell.Theorem41_Idempotence",
                    )
            (
                root / "lean4/ProjectionObstruction/HigherCell/Theorem41_Idempotence.lean"
            ).write_bytes(orig_t41.encode("utf-8"))

            # 6. ProjectionObstruction.Presheaf.SheafContextuality (TFQ-211, 5 theorems)
            expected_sc = json.loads(
                (
                    ROOT / checker.RECEIPTS["ProjectionObstruction.Presheaf.SheafContextuality"]
                ).read_text(encoding="utf-8")
            )
            orig_sc = (
                ROOT / "lean4/ProjectionObstruction/Presheaf/SheafContextuality.lean"
            ).read_text(encoding="utf-8")
            target_sc = (
                "/-- Fine's Theorem Obstruction Soundness:\n"
                "    If a model achieves S = 4, it cannot have a deterministic local hidden variable factorization. -/\n"
                "theorem pr_box_non_lhv\n"
                "    (a1 a2 b1 b2 : Int)\n"
                "    (ha1 : a1 = 1 \\/ a1 = -1)\n"
                "    (ha2 : a2 = 1 \\/ a2 = -1)\n"
                "    (hb1 : b1 = 1 \\/ b1 = -1)\n"
                "    (hb2 : b2 = 1 \\/ b2 = -1) :\n"
                "    bellCHSH a1 a2 b1 b2 ≠ 4 := by\n"
                "  have h_bound := bell_chsh_deterministic_bound a1 a2 b1 b2 ha1 ha2 hb1 hb2\n"
                "  omega\n"
            )
            self.assertIn(target_sc, orig_sc)
            sc_variants = {
                "remove_sc": orig_sc.replace(target_sc, "", 1),
                "weaken_sc_to_true": orig_sc.replace(
                    target_sc,
                    "theorem pr_box_non_lhv : True := True.intro\n",
                    1,
                ),
            }
            for label, source in sc_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (
                        root / "lean4/ProjectionObstruction/Presheaf/SheafContextuality.lean"
                    ).write_bytes(source.encode("utf-8"))
                    actual = checker.check("ProjectionObstruction.Presheaf.SheafContextuality")
                    self.assertEqual(
                        actual["theorems_checked"],
                        4 if label == "remove_sc" else 5,
                    )
                    if label == "weaken_sc_to_true":
                        self.assertEqual(
                            actual["dependencies"]["pr_box_non_lhv"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(
                            actual,
                            expected_sc,
                            "ProjectionObstruction.Presheaf.SheafContextuality",
                        )
                    checker.verify_receipt(
                        actual,
                        copy.deepcopy(actual),
                        "ProjectionObstruction.Presheaf.SheafContextuality",
                    )
            (
                root / "lean4/ProjectionObstruction/Presheaf/SheafContextuality.lean"
            ).write_bytes(orig_sc.encode("utf-8"))

            # 7. ProjectionObstruction.Factorization.ShortTimeJets (TFQ-0609, 81 theorems)
            expected_stj = json.loads(
                (
                    ROOT / checker.RECEIPTS["ProjectionObstruction.Factorization.ShortTimeJets"]
                ).read_text(encoding="utf-8")
            )
            orig_stj = (
                ROOT / "lean4/ProjectionObstruction/Factorization/ShortTimeJets.lean"
            ).read_text(encoding="utf-8")
            target_stj = (
                "/-- Recurrence theorem: The concrete `4x4` two-qubit Kronecker Hamiltonian model certifies\n"
                "    the discharged lower bound `D_e(1) = 28 >= 52 * 1 - 24 * 1^2 * 1^2 = 28` and strict\n"
                "    positivity `0 < D_e(1)` on `mat4x4Space`. -/\n"
                "theorem concrete_4x4_hamiltonian_defect_certified :\n"
                "    traceDefect mat4x4Space concrete4x4HamiltonianModel 1 ≥\n"
                "      initialDefectRate mat4x4Space concrete4x4HamiltonianModel * 1 - 24 * 1 ^ 2 * 1 ^ 2 ∧\n"
                "    0 < traceDefect mat4x4Space concrete4x4HamiltonianModel 1 ∧\n"
                "    traceDefect mat4x4Space concrete4x4HamiltonianModel 1 = 28 := by\n"
                "  refine ⟨hamiltonian_trace_defect_lower_bound mat4x4Space concrete4x4HamiltonianModel 1, ?_, by decide⟩\n"
                "  exact hamiltonian_trace_defect_positive_window mat4x4Space concrete4x4HamiltonianModel 1 (by decide)\n"
            )
            self.assertIn(target_stj, orig_stj)
            stj_variants = {
                "remove_stj": orig_stj.replace(target_stj, "", 1),
                "weaken_stj_to_true": orig_stj.replace(
                    target_stj,
                    "theorem concrete_4x4_hamiltonian_defect_certified : True := True.intro\n",
                    1,
                ),
            }
            for label, source in stj_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (
                        root / "lean4/ProjectionObstruction/Factorization/ShortTimeJets.lean"
                    ).write_bytes(source.encode("utf-8"))
                    actual = checker.check("ProjectionObstruction.Factorization.ShortTimeJets")
                    self.assertEqual(
                        actual["theorems_checked"],
                        80 if label == "remove_stj" else 81,
                    )
                    if label == "weaken_stj_to_true":
                        self.assertEqual(
                            actual["dependencies"]["concrete_4x4_hamiltonian_defect_certified"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(
                            actual,
                            expected_stj,
                            "ProjectionObstruction.Factorization.ShortTimeJets",
                        )
                    checker.verify_receipt(
                        actual,
                        copy.deepcopy(actual),
                        "ProjectionObstruction.Factorization.ShortTimeJets",
                    )
            (
                root / "lean4/ProjectionObstruction/Factorization/ShortTimeJets.lean"
            ).write_bytes(orig_stj.encode("utf-8"))


if __name__ == "__main__":
    unittest.main()
