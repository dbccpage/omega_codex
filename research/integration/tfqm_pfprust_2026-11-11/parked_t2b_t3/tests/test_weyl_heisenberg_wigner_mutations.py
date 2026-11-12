"""Statement mutations of WeylHeisenbergWigner that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports RelativePhaseWitness, FiniteCommutatorTrace and PauliStrings; each copy
is compiled with `lake env lean`, so the module itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample from a fixture; all refutations are appended to the unmutated
  module and must compile with no `sorry`. This shows the mutated statement is false,
  independently of why the mutated proof script stops.

To keep the run short, each mutant copy drops the decided leaf fixtures in LEAF_DECIDES
other than the mutated declaration; no other declaration refers to them.
"""
from concurrent.futures import ThreadPoolExecutor
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/WeylHeisenbergWigner.lean"
END = "end WitnessedDifference.WeylHeisenbergWigner"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_product_phase_sign_lost": (
        "escale (wpow (2 * ((b.val * c.val + 2 * a.val * e.val) % 3))) (disp (a + c) (b + e)) i j := by",
        "escale (wpow (2 * ((b.val * c.val + a.val * e.val) % 3))) (disp (a + c) (b + e)) i j := by",
        "disp_product", "decide"),
    "M2_trace_orthogonality_norm_one": (
        "etr (emul (dagger (disp a b)) (disp c e)) = (if a = c ∧ b = e then (3, 0) else (0, 0)) := by",
        "etr (emul (dagger (disp a b)) (disp c e)) = (if a = c ∧ b = e then (1, 0) else (0, 0)) := by",
        "disp_trace_orthogonality", "decide"),
    "M3_half_phase_tau_is_omega": (
        "disp a b i j = escale (wpow (2 * a.val * b.val)) (emul (mpow shift a.val) (mpow clock b.val)) i j := by",
        "disp a b i j = escale (wpow (a.val * b.val)) (emul (mpow shift a.val) (mpow clock b.val)) i j := by",
        "disp_factor", "decide"),
    "M4_dagger_without_negation": (
        "theorem disp_dagger : ∀ a b : Fin 3, ∀ i j, dagger (disp a b) i j = disp (fneg a) (fneg b) i j := by",
        "theorem disp_dagger : ∀ a b : Fin 3, ∀ i j, dagger (disp a b) i j = disp a (fneg b) i j := by",
        "disp_dagger", "decide"),
    "M5_weyl_phase_omega_squared": (
        "(∀ i j, emul clock shift i j = escale (wpow 1) (emul shift clock) i j) ∧",
        "(∀ i j, emul clock shift i j = escale (wpow 2) (emul shift clock) i j) ∧",
        "weyl_relation", "decide"),
    "M6_ppo_orthogonality_nine": (
        "etr (emul (ppo q p) (ppo q' p')) = (if q = q' ∧ p = p' then (3, 0) else (0, 0)) := by",
        "etr (emul (ppo q p) (ppo q' p')) = (if q = q' ∧ p = p' then (9, 0) else (0, 0)) := by",
        "ppo_orthogonality", "decide"),
    "M7_magic_origin_positive": (
        "    wnum magic 0 0 = (-1, 0) ∧ wnum magic 0 1 = (2, 0) ∧ wnum magic 0 2 = (2, 0) ∧",
        "    wnum magic 0 0 = (1, 0) ∧ wnum magic 0 1 = (2, 0) ∧ wnum magic 0 2 = (2, 0) ∧",
        "magic_wigner", "decide"),
    "M8_stabilizer_wigner_flat": (
        "    (∀ q p, wnum (stab k) q p = (0, 0) ∨ wnum (stab k) q p = vnorm (stab k)) ∧",
        "    (∀ q p, wnum (stab k) q p = vnorm (stab k)) ∧",
        "stabilizer_wigner", "decide"),
    "M9_minus_value_wrong": (
        "vnorm minusVec = (2, 0) ∧ wnum minusVec 2 0 = (-2, 0) ∧",
        "vnorm minusVec = (2, 0) ∧ wnum minusVec 2 0 = (-1, 0) ∧",
        "minus_wigner", "decide"),
    "M10_eis_commutant_drops_clock": (
        "theorem weyl_commutant_scalar (A : EMat)\n    (hZ : ∀ i j, emul clock A i j = emul A clock i j)\n",
        "theorem weyl_commutant_scalar (A : EMat)\n",
        "weyl_commutant_scalar", "refute"),
    "M11_int_commutant_drops_distinct": (
        "    (distinct : ∀ i j, lam i = lam j → i = j)\n    (hclock : ∀ i j, mul (diagM lam) A i j",
        "    (hclock : ∀ i j, mul (diagM lam) A i j",
        "clock_shift_commutant_scalar", "refute"),
    "M12_int_commutant_drops_shift": (
        "    (hshift : ∀ i j, mul (cyc (n + 1)) A i j = mul A (cyc (n + 1)) i j) :\n"
        "    ∀ i j, A i j = scalarId (n + 1) (A 0 0) i j := by",
        "    :\n    ∀ i j, A i j = scalarId (n + 1) (A 0 0) i j := by",
        "clock_shift_commutant_scalar", "refute"),
    "M13_int_commutant_drops_clock": (
        "    (hclock : ∀ i j, mul (diagM lam) A i j = mul A (diagM lam) i j)\n    (hshift",
        "    (hshift",
        "clock_shift_commutant_scalar", "refute"),
    "M14_charp_integer_identity_exact": (
        "      scalarId p 1 r c - (if r = c ∧ r.val + 1 = p then (p : Int) else 0) := by",
        "      scalarId p 1 r c := by",
        "charp_commutator", "refute"),
    "M15_sharpness_drops_dimension": (
        "theorem charp_sharpness (p : Nat) (hp : 0 < p) :",
        "theorem charp_sharpness (p : Nat) :",
        "charp_sharpness", "refute"),
    "M16_shift_entry_two": (
        "def multF (n : Nat) : FMat (n + 1) := fun r c => if r.val = c.val + 1 then mkF n 1 else mkF n 0",
        "def multF (n : Nat) : FMat (n + 1) := fun r c => if r.val = c.val + 1 then mkF n 2 else mkF n 0",
        "ccr_mod_instances", "decide"),
    "M17_exploration_drops_unit": (
        "    (hone : one ∈ S) (step : ∀ x ∈ S, ∀ a ∈ gens, op x a ∈ S)\n",
        "    (step : ∀ x ∈ S, ∀ a ∈ gens, op x a ∈ S)\n",
        "closed_exploration_exact", "refute"),
    "M18_exploration_drops_soundness": (
        "    (sound : ∀ x ∈ S, Reachable op one gens x) :\n    ∀ x, x ∈ S ↔ Reachable op one gens x := by",
        "    :\n    ∀ x, x ∈ S ↔ Reachable op one gens x := by",
        "closed_exploration_exact", "refute"),
    "M19_defect_bound_strict": (
        "    (n : Int) * (lam.natAbs : Int) ≤ fsum n (fun i => ((residual lam Q P i i).natAbs : Int)) := by",
        "    (n : Int) * (lam.natAbs : Int) < fsum n (fun i => ((residual lam Q P i i).natAbs : Int)) := by",
        "ccr_residual_diag_l1", "refute"),
    "M20_sp2_from_hadamard_only": (
        "theorem sp2_generated : ∀ M : B2, Reachable bmul bone [hGen, sGen] M ↔",
        "theorem sp2_generated : ∀ M : B2, Reachable bmul bone [hGen] M ↔",
        "sp2_generated", "refute"),
    "M21_single_sum_drops_support": (
        "    (∀ k, k ≠ a → f k = 0) → fsum n f = f a",
        "    fsum n f = f a",
        "fsum_single", "refute"),
    "M22_mub_overlap_uncleared": (
        "      eMul (3, 0) (eMul (eConj (eip (stab k) (stab l))) (eip (stab k) (stab l))) =",
        "      eMul (1, 0) (eMul (eConj (eip (stab k) (stab l))) (eip (stab k) (stab l))) =",
        "stabilizer_mubs", "decide"),
    "M23_reachable_mul_drops_right_unit": (
        "    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (unit_right : ∀ a, op a one = a)\n",
        "    (assoc : ∀ a b c, op (op a b) c = op a (op b c))\n",
        "reachable_mul", "refute"),
    "M24_sp2_census_eight": (
        "(allB2.filter (fun M => decide (Preserves M))).length = 6 := by",
        "(allB2.filter (fun M => decide (Preserves M))).length = 8 := by",
        "sp2_census", "decide"),
    "M25_exploration_drops_step": (
        "    (hone : one ∈ S) (step : ∀ x ∈ S, ∀ a ∈ gens, op x a ∈ S)\n",
        "    (hone : one ∈ S)\n",
        "closed_exploration_exact", "refute"),
    "M26_reachable_mul_drops_assoc": (
        "    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (unit_right : ∀ a, op a one = a)\n",
        "    (unit_right : ∀ a, op a one = a)\n",
        "reachable_mul", "refute"),
    "M27_eis_commutant_drops_shift": (
        "    (hX : ∀ i j, emul shift A i j = emul A shift i j) :\n"
        "    ∀ i j, A i j = if i = j then A 0 0 else (0, 0) := by",
        "    :\n    ∀ i j, A i j = if i = j then A 0 0 else (0, 0) := by",
        "weyl_commutant_scalar", "refute"),
    "M28_ccr_residual_trace_sign": (
        "    trace (residual lam Q P) = -((n : Int) * lam) := by",
        "    trace (residual lam Q P) = (n : Int) * lam := by",
        "ccr_residual_trace", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M10_eis_commutant_drops_clock": """
example (H : ∀ A : EMat, (∀ i j, emul shift A i j = emul A shift i j) →
    ∀ i j, A i j = if i = j then A 0 0 else (0, 0)) : False :=
  weyl_commutant_needs_clock H
""",
    "M11_int_commutant_drops_distinct": """
example (H : ∀ {n : Nat} (A : Mat (n + 1)) (lam : Fin (n + 1) → Int),
    (∀ i j, mul (diagM lam) A i j = mul A (diagM lam) i j) →
    (∀ i j, mul (cyc (n + 1)) A i j = mul A (cyc (n + 1)) i j) →
    ∀ i j, A i j = scalarId (n + 1) (A 0 0) i j) : False :=
  commutant_needs_distinct (fun A lam h1 h2 => H (n := 1) A lam h1 h2)
""",
    "M12_int_commutant_drops_shift": """
example (H : ∀ {n : Nat} (A : Mat (n + 1)) (lam : Fin (n + 1) → Int),
    (∀ i j, lam i = lam j → i = j) →
    (∀ i j, mul (diagM lam) A i j = mul A (diagM lam) i j) →
    ∀ i j, A i j = scalarId (n + 1) (A 0 0) i j) : False :=
  commutant_needs_shift (fun A lam h1 h2 => H (n := 1) A lam h1 h2)
""",
    "M13_int_commutant_drops_clock": """
example (H : ∀ {n : Nat} (A : Mat (n + 1)) (lam : Fin (n + 1) → Int),
    (∀ i j, lam i = lam j → i = j) →
    (∀ i j, mul (cyc (n + 1)) A i j = mul A (cyc (n + 1)) i j) →
    ∀ i j, A i j = scalarId (n + 1) (A 0 0) i j) : False := by
  have := H (n := 1) (cyc 2) (fun i => (i.val : Int)) (fun i j e => Fin.ext (by omega))
    (fun _ _ => rfl) 1 0
  exact absurd this (by decide)
""",
    "M14_charp_integer_identity_exact": """
example (H : ∀ (p : Nat) (r c : Fin p), comm (derivM p) (multM p) r c = scalarId p 1 r c) :
    False :=
  absurd (H 2 1 1) (by decide)
""",
    "M15_sharpness_drops_dimension": """
example (H : ∀ p : Nat, (∀ Q P : Mat p, ¬ IsCCR 1 Q P) ∧
    (∀ r c, (comm (derivM p) (multM p) r c - scalarId p 1 r c) % (p : Int) = 0)) : False :=
  (H 0).1 (fun i => i.elim0) (fun i => i.elim0) (ccr_dim_zero _ _)
""",
    "M17_exploration_drops_unit": """
example (H : ∀ {α : Type} (op : α → α → α) (one : α) (gens S : List α),
    (∀ x ∈ S, ∀ a ∈ gens, op x a ∈ S) → (∀ x ∈ S, Reachable op one gens x) →
    ∀ x, x ∈ S ↔ Reachable op one gens x) : False := by
  have := (H (fun a (_ : Bool) => a) true [] [] (fun x hx => nomatch hx)
    (fun x hx => nomatch hx) true).2 ⟨[], ⟨by simp, rfl⟩⟩
  exact nomatch this
""",
    "M18_exploration_drops_soundness": """
example (H : ∀ {α : Type} (op : α → α → α) (one : α) (gens S : List α),
    one ∈ S → (∀ x ∈ S, ∀ a ∈ gens, op x a ∈ S) →
    ∀ x, x ∈ S ↔ Reachable op one gens x) : False := by
  have key : ∀ (w : List Bool) (x : Bool), run (fun a (_ : Bool) => a) x w = x := by
    intro w
    induction w with
    | nil => intro x; rfl
    | cons b w ih => intro x; exact ih x
  obtain ⟨w, _, hw⟩ := (H (fun a (_ : Bool) => a) true [] [true, false] (by decide)
    (fun x _ a ha => nomatch ha) false).1 (by decide)
  rw [key] at hw
  exact absurd hw (by decide)
""",
    "M19_defect_bound_strict": """
example (H : ∀ {n : Nat} (lam : Int) (Q P : Mat n),
    (n : Int) * (lam.natAbs : Int) < fsum n (fun i => ((residual lam Q P i i).natAbs : Int))) :
    False :=
  absurd (H (n := 1) 1 (fun _ _ => 0) (fun _ _ => 0)) (by decide)
""",
    "M20_sp2_from_hadamard_only": """
example (H : ∀ M : B2, Reachable bmul bone [hGen] M ↔ (M ∈ allB2 ∧ Preserves M)) : False := by
  have hs : Reachable bmul bone [hGen] sGen := (H sGen).2 ⟨by decide, by decide⟩
  have sound : ∀ x ∈ [bone, hGen], Reachable bmul bone [hGen] x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨[], by decide, rfl⟩
    · exact ⟨[hGen], by decide, by decide⟩
  have := (closed_exploration_exact bmul bone [hGen] [bone, hGen] (by decide) (by decide)
    sound sGen).2 hs
  exact absurd this (by decide)
""",
    "M21_single_sum_drops_support": """
example (H : ∀ (n : Nat) (f : Fin n → Int) (a : Fin n), fsum n f = f a) : False :=
  absurd (H 2 (fun _ => 1) 0) (by decide)
""",
    "M23_reachable_mul_drops_right_unit": """
example (H : ∀ {α : Type} (op : α → α → α) (one : α) (gens : List α),
    (∀ a b c, op (op a b) c = op a (op b c)) →
    ∀ {x y : α}, Reachable op one gens x → Reachable op one gens y →
    Reachable op one gens (op x y)) : False := by
  have r0 : Reachable (fun a b : Nat => a + b + 1) 0 [] 0 := ⟨[], ⟨by simp, rfl⟩⟩
  obtain ⟨w, hw, h⟩ := H (fun a b : Nat => a + b + 1) 0 [] (fun a b c => by omega) r0 r0
  cases w with
  | nil => exact absurd h (by decide)
  | cons a w => exact nomatch hw a (List.mem_cons_self ..)
""",
    "M25_exploration_drops_step": """
example (H : ∀ {α : Type} (op : α → α → α) (one : α) (gens S : List α),
    one ∈ S → (∀ x ∈ S, Reachable op one gens x) →
    ∀ x, x ∈ S ↔ Reachable op one gens x) : False := by
  have h := (H (fun a (_ : Bool) => !a) true [true] [true] (by decide)
    (fun x hx => by simp at hx; subst hx; exact ⟨[], by simp, rfl⟩) false).2
    ⟨[true], by simp, rfl⟩
  exact absurd h (by decide)
""",
    "M26_reachable_mul_drops_assoc": """
example (H : ∀ {α : Type} (op : α → α → α) (one : α) (gens : List α),
    (∀ a, op a one = a) →
    ∀ {x y : α}, Reachable op one gens x → Reachable op one gens y →
    Reachable op one gens (op x y)) : False := by
  have key : ∀ (w : List Int) (x : Int), (∀ a ∈ w, a ∈ [(1 : Int)]) →
      run (fun a b : Int => a - b) x w ≤ x := by
    intro w
    induction w with
    | nil => intro x _; exact Int.le_refl _
    | cons b w ih =>
      intro x hw
      have hb : b = 1 := by simpa using hw b (List.mem_cons_self ..)
      have := ih (x - b) (fun a ha => hw a (List.mem_cons_of_mem _ ha))
      simp only [run]; omega
  have r0 : Reachable (fun a b : Int => a - b) 0 [1] 0 := ⟨[], by simp, rfl⟩
  have r1 : Reachable (fun a b : Int => a - b) 0 [1] (-1) := ⟨[1], by simp, rfl⟩
  obtain ⟨w, hw, h⟩ := H (fun a b : Int => a - b) 0 [1] (fun a => by omega) r0 r1
  have := key w 0 hw
  rw [h] at this
  omega
""",
    "M27_eis_commutant_drops_shift": """
example (H : ∀ A : EMat, (∀ i j, emul clock A i j = emul A clock i j) →
    ∀ i j, A i j = if i = j then A 0 0 else (0, 0)) : False :=
  weyl_commutant_needs_shift H
""",
    "M28_ccr_residual_trace_sign": """
example (H : ∀ {n : Nat} (lam : Int) (Q P : Mat n),
    trace (residual lam Q P) = (n : Int) * lam) : False :=
  absurd (H (n := 1) 1 (fun _ _ => 0) (fun _ _ => 0)) (by decide)
""",
}

# Decided leaf fixtures: no other declaration refers to them, so a mutant copy may drop
# them unless the mutation lands in one of them.
LEAF_DECIDES = [
    "weyl_relation", "disp_factor", "disp_dagger", "disp_product", "disp_trace_orthogonality",
    "disp_span_units", "ppo_displaced_parity", "ppo_laws", "ppo_orthogonality",
    "ppo_resolution", "ppo_marginals", "stabilizer_wigner", "stabilizer_mubs", "magic_wigner",
    "minus_wigner", "ccr_mod_instances", "sp2_inverses", "sp2_preserves_symp",
]

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|@\[reducible\] def)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")


def declaration_at(text, line_no):
    """Name of the declaration that contains 1-based line `line_no`."""
    lines = text.splitlines()
    for i in range(min(line_no, len(lines)) - 1, -1, -1):
        m = DECL_START.match(lines[i])
        if m:
            return m.group(1)
    return None


def first_error(output):
    for line in output.splitlines():
        m = ERROR_LINE.search(line)
        if m:
            return int(m.group(1)), line
    return None, None


def error_message(output, line):
    """The message that starts at `line`, up to the next located message."""
    rest = output.splitlines()
    start = rest.index(line)
    block = [line]
    for nxt in rest[start + 1:]:
        if ERROR_LINE.search(nxt) or re.search(r":\d+:\d+: (?:warning|info)", nxt):
            break
        block.append(nxt)
    return "\n".join(block)


def leaf_block(name):
    """A docstring plus a theorem block, up to the next blank line."""
    return re.compile(r"/--(?:(?!-/).)*-/\ntheorem " + re.escape(name) + r"\b.*?\n\n", re.S)


def drop_leaves(text, keep):
    for name in LEAF_DECIDES:
        if name != keep:
            text, count = leaf_block(name).subn("", text, count=1)
            if count != 1:
                raise AssertionError("leaf fixture not found: " + name)
    return text


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class WeylHeisenbergWignerMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_every_refute_mutation_has_a_refutation(self):
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_leaf_fixtures_are_unreferenced(self):
        for name in LEAF_DECIDES:
            rest = leaf_block(name).sub("", self.original, count=1)
            code = re.sub(r"/-(?:(?!-/).)*-/", "", rest, flags=re.S)
            self.assertIsNone(re.search(r"\b" + re.escape(name) + r"\b", code), name)

    def test_original_and_refutations_compile(self):
        self.assertEqual(self.original.count(END), 1)
        block = "\n".join(REFUTATIONS.values())
        result = self._compile(self.original.replace(END, block + "\n" + END, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {label: drop_leaves(self.original.replace(old, new, 1), decl)
                 for label, (old, new, decl, _kind) in MUTATIONS.items()}
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = dict(zip(texts, pool.map(self._compile, texts.values())))
        for label, result in results.items():
            _old, _new, decl, kind = MUTATIONS[label]
            with self.subTest(label=label):
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                line_no, line = first_error(result.stdout + result.stderr)
                self.assertIsNotNone(line_no, label)
                self.assertEqual(declaration_at(texts[label], line_no), decl, line)
                if kind == "decide":
                    message = error_message(result.stdout + result.stderr, line)
                    self.assertIn("`decide`", line, label)
                    self.assertIn("\nis false", message, label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "WeylHeisenbergWignerMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
