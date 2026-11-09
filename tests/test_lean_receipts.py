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
                rel_source = f"lean/{module.replace('.', '/')}.lean"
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
            "source": lambda r: r.update(source="lean/PrimitiveDifference.lean"),
            "hash": lambda r: r.update(source_sha256="0" * 64),
            "import": lambda r: r["direct_imports"].update({"lean/PrimitiveDifference.lean": "0" * 64}),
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


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "Real Lean mutation tests run in the Lean CI job")
class CompilableMutationTests(unittest.TestCase):
    @staticmethod
    def _make_temp_workspace():
        base = ROOT / ".lake" / "mutation-tests"
        base.mkdir(parents=True, exist_ok=True)
        tmp = tempfile.TemporaryDirectory(prefix="omega-mutation-", dir=base)
        root = Path(tmp.name)
        (root / "lean" / "WitnessedDifference").mkdir(parents=True)
        (root / "lean" / "OmegaCodex").mkdir(parents=True)
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            shutil.copyfile(ROOT / name, root / name)
        for source in (ROOT / "lean").glob("*.lean"):
            shutil.copyfile(source, root / "lean" / source.name)
        for source in (ROOT / "lean" / "WitnessedDifference").glob("*.lean"):
            shutil.copyfile(source, root / "lean" / "WitnessedDifference" / source.name)
        for source in (ROOT / "lean" / "OmegaCodex").glob("*.lean"):
            shutil.copyfile(source, root / "lean" / "OmegaCodex" / source.name)
        return tmp, root

    def test_unused_theorem_removal_and_weakening_are_rejected(self):
        expected = json.loads((ROOT / checker.RECEIPTS["ZeroEquivalence"]).read_text(encoding="utf-8"))
        original = (ROOT / "lean/ZeroEquivalence.lean").read_text(encoding="utf-8")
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
                    (root / "lean/ZeroEquivalence.lean").write_bytes(source.encode("utf-8"))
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
        original = (ROOT / "lean/ProfilePreorderAndGenerator.lean").read_text(encoding="utf-8")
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
                    (root / "lean/ProfilePreorderAndGenerator.lean").write_bytes(source.encode("utf-8"))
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
        original = (ROOT / "lean/LocalGlobalObstruction.lean").read_text(encoding="utf-8")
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
                    (root / "lean/LocalGlobalObstruction.lean").write_bytes(source.encode("utf-8"))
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
        orig_torsor = (ROOT / "lean/TorsorAndOperations.lean").read_text(encoding="utf-8")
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
        orig_im = (ROOT / "lean/InternalMetatheory.lean").read_text(encoding="utf-8")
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
                    (root / "lean/TorsorAndOperations.lean").write_bytes(source.encode("utf-8"))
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
            (root / "lean/TorsorAndOperations.lean").write_bytes(orig_torsor.encode("utf-8"))

            for label, source in im_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean/InternalMetatheory.lean").write_bytes(source.encode("utf-8"))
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
        orig_fd = (ROOT / "lean/WitnessedDifference/FiniteDistinction.lean").read_text(encoding="utf-8")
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
        orig_s25 = (ROOT / "lean/WitnessedDifference/Source25PairTransport.lean").read_text(encoding="utf-8")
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
                    (root / "lean/WitnessedDifference/FiniteDistinction.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.FiniteDistinction")
                    self.assertEqual(
                        actual["theorems_checked"],
                        33 if label == "remove_fd" else 34,
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_fd, "WitnessedDifference.FiniteDistinction")
            (root / "lean/WitnessedDifference/FiniteDistinction.lean").write_bytes(orig_fd.encode("utf-8"))

            for label, source in s25_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean/WitnessedDifference/Source25PairTransport.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.Source25PairTransport")
                    self.assertEqual(actual["theorems_checked"], 10)
                    self.assertEqual(
                        actual["dependencies"]["every_partial_run_and_paid_trace_preserved"],
                        [],
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_s25, "WitnessedDifference.Source25PairTransport")
            (root / "lean/WitnessedDifference/Source25PairTransport.lean").write_bytes(orig_s25.encode("utf-8"))

            expected_obs = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.Obstruction"]).read_text(encoding="utf-8")
            )
            orig_obs = (ROOT / "lean/WitnessedDifference/Obstruction.lean").read_text(encoding="utf-8")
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
                    (root / "lean/WitnessedDifference/Obstruction.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.Obstruction")
                    self.assertEqual(
                        actual["theorems_checked"],
                        30 if label == "remove_obs" else 31,
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_obs, "WitnessedDifference.Obstruction")
            (root / "lean/WitnessedDifference/Obstruction.lean").write_bytes(orig_obs.encode("utf-8"))

            expected_bor = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.BridgeObligationReductions"]).read_text(encoding="utf-8")
            )
            orig_bor = (ROOT / "lean/WitnessedDifference/BridgeObligationReductions.lean").read_text(encoding="utf-8")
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
                    (root / "lean/WitnessedDifference/BridgeObligationReductions.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.BridgeObligationReductions")
                    self.assertEqual(
                        actual["theorems_checked"],
                        expected_bor["theorems_checked"] - 1
                        if label == "remove_bor"
                        else expected_bor["theorems_checked"],
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_bor, "WitnessedDifference.BridgeObligationReductions")
            (root / "lean/WitnessedDifference/BridgeObligationReductions.lean").write_bytes(orig_bor.encode("utf-8"))

            expected_giq = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.GaussianIntQuantumReadout"]).read_text(encoding="utf-8")
            )
            orig_giq = (ROOT / "lean/WitnessedDifference/GaussianIntQuantumReadout.lean").read_text(encoding="utf-8")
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
                    (root / "lean/WitnessedDifference/GaussianIntQuantumReadout.lean").write_bytes(source.encode("utf-8"))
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
            orig_gst = (ROOT / "lean/WitnessedDifference/GuardedScheduleTopology.lean").read_text(encoding="utf-8")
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
                    (root / "lean/WitnessedDifference/GuardedScheduleTopology.lean").write_bytes(source.encode("utf-8"))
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
            (root / "lean/WitnessedDifference/GuardedScheduleTopology.lean").write_bytes(orig_gst.encode("utf-8"))

            # 2. WitnessedDifference.AdditiveTensorCompletion (DER-60, 54 theorems)
            expected_atc = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.AdditiveTensorCompletion"]).read_text(encoding="utf-8")
            )
            orig_atc = (ROOT / "lean/WitnessedDifference/AdditiveTensorCompletion.lean").read_text(encoding="utf-8")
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
                    (root / "lean/WitnessedDifference/AdditiveTensorCompletion.lean").write_bytes(source.encode("utf-8"))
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
            (root / "lean/WitnessedDifference/AdditiveTensorCompletion.lean").write_bytes(orig_atc.encode("utf-8"))

            # 3. WitnessedDifference.DaggerObserverPairing (DER-61, 16 theorems)
            expected_dop = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.DaggerObserverPairing"]).read_text(encoding="utf-8")
            )
            orig_dop = (ROOT / "lean/WitnessedDifference/DaggerObserverPairing.lean").read_text(encoding="utf-8")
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
                    (root / "lean/WitnessedDifference/DaggerObserverPairing.lean").write_bytes(source.encode("utf-8"))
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
            (root / "lean/WitnessedDifference/DaggerObserverPairing.lean").write_bytes(orig_dop.encode("utf-8"))

    def test_layer6_foundations_transport_and_batches_ast_mutations_are_rejected(self):
        tmp_ctx, root = self._make_temp_workspace()
        with tmp_ctx:
            # 1. WitnessedDifference.FoundationalBridges (DER-58, 18 theorems)
            expected_fb = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.FoundationalBridges"]).read_text(encoding="utf-8")
            )
            orig_fb = (ROOT / "lean/WitnessedDifference/FoundationalBridges.lean").read_text(encoding="utf-8")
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
                    (root / "lean/WitnessedDifference/FoundationalBridges.lean").write_bytes(source.encode("utf-8"))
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
            (root / "lean/WitnessedDifference/FoundationalBridges.lean").write_bytes(orig_fb.encode("utf-8"))

            # 2. WitnessedDifference.RootGaugeNormalization (DER-38, 13 theorems)
            expected_rgn = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.RootGaugeNormalization"]).read_text(encoding="utf-8")
            )
            orig_rgn = (ROOT / "lean/WitnessedDifference/RootGaugeNormalization.lean").read_text(encoding="utf-8")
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
                    (root / "lean/WitnessedDifference/RootGaugeNormalization.lean").write_bytes(source.encode("utf-8"))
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
            (root / "lean/WitnessedDifference/RootGaugeNormalization.lean").write_bytes(orig_rgn.encode("utf-8"))

            # 3. WitnessedDifference.SparseChainTransportBounds (DER-40, 27 theorems)
            expected_sctb = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.SparseChainTransportBounds"]).read_text(encoding="utf-8")
            )
            orig_sctb = (ROOT / "lean/WitnessedDifference/SparseChainTransportBounds.lean").read_text(encoding="utf-8")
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
                    (root / "lean/WitnessedDifference/SparseChainTransportBounds.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.SparseChainTransportBounds")
                    self.assertEqual(
                        actual["theorems_checked"],
                        44 if label == "remove_sctb" else 45,
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_sctb, "WitnessedDifference.SparseChainTransportBounds")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "WitnessedDifference.SparseChainTransportBounds")
            (root / "lean/WitnessedDifference/SparseChainTransportBounds.lean").write_bytes(orig_sctb.encode("utf-8"))

            # 4. WitnessedDifference.BalancePreservingEdits (DER-71, 10 theorems)
            expected_bpe = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.BalancePreservingEdits"]).read_text(encoding="utf-8")
            )
            orig_bpe = (ROOT / "lean/WitnessedDifference/BalancePreservingEdits.lean").read_text(encoding="utf-8")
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
                    (root / "lean/WitnessedDifference/BalancePreservingEdits.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("WitnessedDifference.BalancePreservingEdits")
                    self.assertEqual(
                        actual["theorems_checked"],
                        9 if label == "remove_bpe" else 10,
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_bpe, "WitnessedDifference.BalancePreservingEdits")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "WitnessedDifference.BalancePreservingEdits")
            (root / "lean/WitnessedDifference/BalancePreservingEdits.lean").write_bytes(orig_bpe.encode("utf-8"))

            # 5. WitnessedDifference.WdpBatch13 (DER-75, 13 theorems)
            expected_wb13 = json.loads(
                (ROOT / checker.RECEIPTS["WitnessedDifference.WdpBatch13"]).read_text(encoding="utf-8")
            )
            orig_wb13 = (ROOT / "lean/WitnessedDifference/WdpBatch13.lean").read_text(encoding="utf-8")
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
                    (root / "lean/WitnessedDifference/WdpBatch13.lean").write_bytes(source.encode("utf-8"))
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
            (root / "lean/WitnessedDifference/WdpBatch13.lean").write_bytes(orig_wb13.encode("utf-8"))

    def test_omega_codex_seam_der76_to_der78_mutations_are_rejected(self):
        tmp_ctx, root = self._make_temp_workspace()
        with tmp_ctx:
            # 1. OmegaCodex.Core (DER-76, 62 theorems)
            expected_core = json.loads(
                (ROOT / checker.RECEIPTS["OmegaCodex.Core"]).read_text(encoding="utf-8")
            )
            orig_core = (ROOT / "lean/OmegaCodex/Core.lean").read_text(encoding="utf-8")
            target_core = (
                "theorem iabs_third_order_sum_zero (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :\n"
                "    iabs (x + y + z) - iabs (x + y) - iabs (x + z) - iabs (y + z) +\n"
                "      iabs x + iabs y + iabs z = 0 := by\n"
                "  rw [iabs_of_nonneg (show 0 ≤ x + y + z by omega), iabs_of_nonneg (show 0 ≤ x + y by omega),\n"
                "    iabs_of_nonneg (show 0 ≤ x + z by omega), iabs_of_nonneg (show 0 ≤ y + z by omega),\n"
                "    iabs_of_nonneg hx, iabs_of_nonneg hy, iabs_of_nonneg hz]\n"
                "  omega\n"
            )
            self.assertIn(target_core, orig_core)
            core_variants = {
                "remove_core": orig_core.replace(target_core, "", 1),
                "weaken_core_to_true": orig_core.replace(
                    target_core,
                    "theorem iabs_third_order_sum_zero : True := True.intro\n",
                    1,
                ),
            }
            for label, source in core_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean/OmegaCodex/Core.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("OmegaCodex.Core")
                    self.assertEqual(
                        actual["theorems_checked"],
                        61 if label == "remove_core" else 62,
                    )
                    if label == "weaken_core_to_true":
                        self.assertEqual(
                            actual["dependencies"]["iabs_third_order_sum_zero"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_core, "OmegaCodex.Core")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "OmegaCodex.Core")
            (root / "lean/OmegaCodex/Core.lean").write_bytes(orig_core.encode("utf-8"))

            # 2. OmegaCodex.Recovery (DER-77, 31 theorems)
            expected_rec = json.loads(
                (ROOT / checker.RECEIPTS["OmegaCodex.Recovery"]).read_text(encoding="utf-8")
            )
            orig_rec = (ROOT / "lean/OmegaCodex/Recovery.lean").read_text(encoding="utf-8")
            target_rec = (
                "/-- S7. The law implies `S² ≤ 8` for additive probes bounded by the capacity. -/\n"
                "theorem chsh_sq_le_eight_of_law {S : Type} {cap : Staging S → Int}\n"
                "    (hL : CapacityConservation cap) (f g : Staging S → Int)\n"
                "    (hf : ∀ u v, f (vadd u v) = f u + f v) (hg : ∀ u v, g (vsub u v) = g u - g v)\n"
                "    (hfb : ∀ w, f w * f w ≤ cap w) (hgb : ∀ w, g w * g w ≤ cap w)\n"
                "    (u v : Staging S) (hu : cap u ≤ 1) (hv : cap v ≤ 1) :\n"
                "    (f u + g u + f v - g v) * (f u + g u + f v - g v) ≤ 8 :=\n"
                "  chsh_sq_le_eight_of_bitClause (f u) (g u) (f v) (g v)\n"
                "    (bit_clause_of_law hL f g hf hg hfb hgb u v hu hv)\n"
            )
            self.assertIn(target_rec, orig_rec)
            rec_variants = {
                "remove_rec": orig_rec.replace(target_rec, "", 1),
                "weaken_rec_omega": orig_rec.replace(
                    target_rec,
                    "theorem chsh_sq_le_eight_of_law : (0 : Nat) < 1 := by omega\n",
                    1,
                ),
            }
            for label, source in rec_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean/OmegaCodex/Recovery.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("OmegaCodex.Recovery")
                    self.assertEqual(
                        actual["theorems_checked"],
                        30 if label == "remove_rec" else 31,
                    )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_rec, "OmegaCodex.Recovery")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "OmegaCodex.Recovery")
            (root / "lean/OmegaCodex/Recovery.lean").write_bytes(orig_rec.encode("utf-8"))

            # 3. OmegaCodex.Bridge (DER-78, 29 theorems)
            expected_br = json.loads(
                (ROOT / checker.RECEIPTS["OmegaCodex.Bridge"]).read_text(encoding="utf-8")
            )
            orig_br = (ROOT / "lean/OmegaCodex/Bridge.lean").read_text(encoding="utf-8")
            target_br = (
                "/-- B3. No cost-preserving symmetry of the counting account sends `e1` to `(1, 1)`. -/\n"
                "theorem no_counting_symmetry_mixes_sectors :\n"
                "    ¬ ∃ T : Staging Bool → Staging Bool,\n"
                "      (∀ u v, T (vadd u v) = vadd (T u) (T v)) ∧ (∀ u, T (vneg u) = vneg (T u)) ∧\n"
                "      (∀ u, countCost (T u) = countCost u) ∧ T e1 = fplus := by\n"
                "  rintro ⟨T, _, _, hc, hT⟩\n"
                "  have h := hc e1\n"
                "  rw [hT] at h\n"
                "  exact absurd h (by decide)\n"
            )
            self.assertIn(target_br, orig_br)
            br_variants = {
                "remove_br": orig_br.replace(target_br, "", 1),
                "weaken_br_to_true": orig_br.replace(
                    target_br,
                    "theorem no_counting_symmetry_mixes_sectors : True := True.intro\n",
                    1,
                ),
            }
            for label, source in br_variants.items():
                with self.subTest(label=label), patch.object(checker, "ROOT", root):
                    (root / "lean/OmegaCodex/Bridge.lean").write_bytes(source.encode("utf-8"))
                    actual = checker.check("OmegaCodex.Bridge")
                    self.assertEqual(
                        actual["theorems_checked"],
                        28 if label == "remove_br" else 29,
                    )
                    if label == "weaken_br_to_true":
                        self.assertEqual(
                            actual["dependencies"]["no_counting_symmetry_mixes_sectors"],
                            [],
                        )
                    with self.assertRaises(RuntimeError):
                        checker.verify_receipt(actual, expected_br, "OmegaCodex.Bridge")
                    checker.verify_receipt(actual, copy.deepcopy(actual), "OmegaCodex.Bridge")
            (root / "lean/OmegaCodex/Bridge.lean").write_bytes(orig_br.encode("utf-8"))


if __name__ == "__main__":
    unittest.main()
