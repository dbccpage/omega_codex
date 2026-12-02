import Computation.Rewriting

/-!
# Polynomial budgets, P and NP over a declared cost model, and rewriting certificates

Sources (read only):
* atlas `atlas/090_computation_complexity_pvnp/from_first_mark_to_quantum_computing.md` sections 2-4
  and `atlas/090_computation_complexity_pvnp/p_vs_np_and_eth_from_genesis.md` Proposition 2.1 and
  Proposition 6.1 (omega_codex working tree);
* 19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b
  `research/natural_sections/lean/NaturalSections/Budgets.lean` (budget closure, the doubling
  escape, the domination repair and the parity countermodel), restated core-only;
* the shared base `Computation.Rewriting` (TFQM@fdf9bbd6 `Step`, `Reach`, `inRules`).

Layers, kept apart:
* Part 1 (budgets) and Parts 3-4 (choice replay for an abstract step system, rewriting
  certificates) are a formal
  distinction and an operational specification: concrete definitions with unconditional theorems.
* Part 2 (P and NP) is an operational specification RELATIVE TO A DECLARED COST MODEL. The
  structure `CostModel` declares programs, a run returning an output word and a step count on
  inputs `List Bool`, and the laws `comp_out`, `comp_cost`, `size_law`; the pairing laws are split
  so that each theorem takes only what it uses: `PairLen` (`pair_len`, for `verifier_poly_in_x`),
  `Projection` (`proj_out`, `proj_poly`, for `p_sub_np`) and `PairTransport` (`pmap_out`,
  `pmap_poly`, `guard_out`, `guard_poly`, for `np_preimage`, `np_transport`). Every statement about
  `InP` and `NP` holds for every model satisfying the laws it takes.
  Repository status note (`OWE-54`, `OWE-62`, `OWE-51`): an instance of these laws for a concrete
  Turing machine model with its step count and polynomial overhead is not defined inside this file,
  so `InP` and `NP` in this module alone are relative to a declared `CostModel` (`CostModel.run` is
  total, so a machine instance takes clocked or halting programs). Downstream on `main`, both
  `OWE-54` (`tm_cost_model_laws`: concrete binary tape machine `CostModel`, `PairLen`,
  `Projection`, and `PairTransport` across `DER-16212`, `DER-16223`, `DER-16229`..`DER-16239`) and
  `OWE-62` (`standard_complexity_class_equivalence`: two-way equivalences `p_iff` and `np_iff`
  between `InP model` / `NP model tpair` and state-accepting binary Turing machine classes
  `StandardP` / `StandardNP` in `lean4/Computation/StandardTapeClasses.lean`, `DER-16233`) are
  discharged (`DISCHARGED_PROOF_OBLIGATION`), while `OWE-51` (`p_versus_np_open_question`) remains
  open (`OPEN_PROOF_OBLIGATION`).
  Within this file, three non-machine instances are given: `fnModel` (programs are all functions,
  cost = output length; it shows the laws are jointly satisfiable, in it every host-decidable
  language is in P and `PEqualsNP` holds), `minModel` (identity, constants and composition;
  countermodels for P) and `synModel` (finite program terms with an injective code; a diagonal
  language outside NP, countermodel for NP transport). In `minModel` and `synModel` every program
  is polynomial, and in `fnModel` every decidable language is in P, so none of them hosts a
  countermodel for the polynomiality hypotheses `hf`, `hg` of `p_transport` / `np_transport`; those
  are not shown to be needed here.
* No performed witnessing.

Named terms: `tm_cost_model_laws` (`OWE-54`, discharged downstream as noted above). The laws of
`CostModel`, `PairLen`, `Projection` and `PairTransport` are declarations of the model, not derived
facts.

P versus NP: `PEqualsNP M pair` (NP ⊆ P within the declared model) is MODEL-RELATIVE. It holds in
the degenerate `fnModel` (`fnModel_PEqualsNP`) and fails in the bounded-query diagonal oracle model
of `Computation.CostModelIndependence` (`diag_not_PEqualsNP`), so `PEqualsNP M pair` on arbitrary
`CostModel` instances is not the Clay question. It coincides with the deterministic binary
Turing-machine question via the discharged `OWE-54` tape model and `OWE-62` equivalences (`p_iff`,
`np_iff` in `Computation.StandardTapeClasses`); that Turing-machine question (`OWE-51`) remains
open (Clay problem) and no theorem here settles it. Cook-Levin and NP-completeness of step-bounded
rewriting (atlas Proposition 2.2) are not carried (imported results, not stated).

Bounds and their task / comparison class / cost measure:
* `two_pow_not_polyBounded`: growth comparison of the function `2^n` against the class of all
  functions `c * (n+1)^k`; measure: the pointwise value. It is not a lower bound for any task.
* `checkWork_bound`, `checkWork_poly`: an UPPER bound. Task: check a rewriting certificate of at
  most `t` steps from `a` to `b` for a fixed rule list; measure: the declared work measure
  `checkWork` (per step: one scan of the current word, the rule sides, and the rule-list length for
  the index lookup; plus one final comparison). This measure is declared, not a machine step count.
* `choice_replay_iff_branching_reach` and `cert_iff_reachLe` are equivalences, not bounds.
  `choice_replay_iff_branching_reach` is choice replay for an abstract finite-branching step
  system: no time bound for the replay, no bit size of the choice sequence, no link to `NP` or to
  `CostModel`. `cert_iff_reachLe` is the certificate-check part of atlas Proposition 2.1; the NP
  membership that Proposition 2.1 states is NOT stated here (the checker is a Lean function, not a
  program of a cost model).

Differences from the sources:
* `PolyBounded` is `∃ c k` (19L57G1 has `∃ k c`); `polyBounded_add` and `polyBounded_const` are new.
  The legacy composition lemma needs no monotonicity; monotonicity is needed for composing POINTWISE
  bounds (`comp_bound_of_mono`), and `comp_bound_needs_mono` shows it cannot be dropped there.
* The witness bound of `NP` is the explicit polynomial `c * (|x|+1)^k`, not an arbitrary
  `PolyBounded` function: transporting NP needs the verifier to check the witness length
  (`guard`), and an arbitrary `Nat → Nat` bound need not be computable, so a guard law for it would
  be false for Turing machines.
* Atlas Proposition 6.1 assumes both round trips; `p_transport` and `np_transport` need only
  `g ∘ f = id`, with the translated family taken as the preimage under `g`. The size bounds of the
  translations are derived from `size_law` (`polyProg_size`), not assumed.
  Dropping `g ∘ f = id` is refuted by `transport_needs_round_trip` (P) and
  `np_transport_needs_round_trip` (NP); `hf`, `hg` are not shown to be needed (see above).
* The atlas certificate lists intermediate words; here it lists (position, rule index) pairs and the
  words are recomputed by replay. The atlas "at most t local comparisons" is made precise as the
  declared work measure.
-/

namespace OmegaCodex.Computation.PolyTimeClasses

open OmegaCodex.Computation.Rewriting

/-! ## Part 1. Polynomial budgets (19L57G1 Budgets.lean, core-only) -/

abbrev Budget := Nat → Nat

/-- Bounded by `c * (n + 1) ^ k` for some `c`, `k`. -/
def PolyBounded (f : Budget) : Prop := ∃ c k, ∀ n, f n ≤ c * (n + 1) ^ k

theorem powBound_mono (c k : Nat) {m n : Nat} (h : m ≤ n) :
    c * (m + 1) ^ k ≤ c * (n + 1) ^ k :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ h) k)

theorem polyBounded_powBound (c k : Nat) : PolyBounded (fun n => c * (n + 1) ^ k) :=
  ⟨c, k, fun _ => Nat.le_refl _⟩

theorem polyBounded_const (a : Nat) : PolyBounded (fun _ => a) :=
  ⟨a, 0, fun n => by rw [Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl a⟩

theorem polyBounded_id : PolyBounded (fun n => n) :=
  ⟨1, 1, fun n => by rw [Nat.pow_one, Nat.one_mul]; exact Nat.le_succ n⟩

theorem polyBounded_of_le {f g : Budget} (h : ∀ n, f n ≤ g n) (hg : PolyBounded g) :
    PolyBounded f := by
  obtain ⟨c, k, hb⟩ := hg
  exact ⟨c, k, fun n => Nat.le_trans (h n) (hb n)⟩

theorem polyBounded_add {f g : Budget} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n + g n) := by
  obtain ⟨c1, k1, h1⟩ := hf
  obtain ⟨c2, k2, h2⟩ := hg
  refine ⟨c1 + c2, k1 + k2, fun n => ?_⟩
  have hp1 : (n + 1) ^ k1 ≤ (n + 1) ^ (k1 + k2) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_right k1 k2)
  have hp2 : (n + 1) ^ k2 ≤ (n + 1) ^ (k1 + k2) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left k2 k1)
  have a1 := Nat.le_trans (h1 n) (Nat.mul_le_mul_left c1 hp1)
  have a2 := Nat.le_trans (h2 n) (Nat.mul_le_mul_left c2 hp2)
  rw [Nat.add_mul]
  exact Nat.add_le_add a1 a2

theorem polyBounded_mul {f g : Budget} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n * g n) := by
  obtain ⟨c1, k1, h1⟩ := hf
  obtain ⟨c2, k2, h2⟩ := hg
  refine ⟨c1 * c2, k1 + k2, fun n => ?_⟩
  calc f n * g n ≤ c1 * (n + 1) ^ k1 * (c2 * (n + 1) ^ k2) :=
        Nat.mul_le_mul (h1 n) (h2 n)
    _ = c1 * c2 * (n + 1) ^ (k1 + k2) := by
        rw [Nat.mul_mul_mul_comm, ← Nat.pow_add]

/-- Composition of polynomially bounded budgets (no monotonicity needed: the bound of the outer
function is applied at the inner value). -/
theorem polyBounded_comp {f g : Budget} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f (g n)) := by
  obtain ⟨c1, k1, h1⟩ := hf
  obtain ⟨c2, k2, h2⟩ := hg
  refine ⟨c1 * (c2 + 1) ^ k1, k2 * k1, fun n => ?_⟩
  have hpos : 0 < (n + 1) ^ k2 := Nat.pow_pos (Nat.succ_pos n)
  have hg1 : g n + 1 ≤ (c2 + 1) * (n + 1) ^ k2 := by
    have hb := h2 n
    have e : (c2 + 1) * (n + 1) ^ k2 = c2 * (n + 1) ^ k2 + (n + 1) ^ k2 :=
      Nat.succ_mul c2 ((n + 1) ^ k2)
    omega
  calc f (g n) ≤ c1 * (g n + 1) ^ k1 := h1 (g n)
    _ ≤ c1 * ((c2 + 1) * (n + 1) ^ k2) ^ k1 :=
        Nat.mul_le_mul_left c1 (Nat.pow_le_pow_left hg1 k1)
    _ = c1 * (c2 + 1) ^ k1 * (n + 1) ^ (k2 * k1) := by
        rw [Nat.mul_pow, Nat.pow_mul, Nat.mul_assoc]

/-- Pointwise monotone. -/
def Mono (f : Budget) : Prop := ∀ m n, m ≤ n → f m ≤ f n

/-- Composing POINTWISE bounds needs a monotone outer bound. -/
theorem comp_bound_of_mono {f p g q : Budget} (hp : Mono p) (hf : ∀ n, f n ≤ p n)
    (hg : ∀ n, g n ≤ q n) : ∀ n, f (g n) ≤ p (q n) :=
  fun n => Nat.le_trans (hf (g n)) (hp _ _ (hg n))

/-- Countermodel: without monotonicity of the outer bound, pointwise bounds do not compose. -/
theorem comp_bound_needs_mono :
    ∃ f p g q : Budget, (∀ n, f n ≤ p n) ∧ (∀ n, g n ≤ q n) ∧ ¬ ∀ n, f (g n) ≤ p (q n) := by
  refine ⟨fun n => if n = 1 then 1 else 0, fun n => if n = 1 then 1 else 0,
    fun _ => 1, fun _ => 2, fun _ => Nat.le_refl _, fun _ => Nat.le_succ 1, fun h => ?_⟩
  have := h 0
  simp at this

/-- Linear budgets: `a * n + b`. -/
def Linear (f : Budget) : Prop := ∃ a b, ∀ n, f n = a * n + b

/-- The closure of a declared generator set under the two declared operations: composition and
pointwise product (19L57G1 `Gen`). -/
inductive Gen (B : Budget → Prop) : Budget → Prop where
  | base {f} : B f → Gen B f
  | comp {f g} : Gen B f → Gen B g → Gen B (fun n => f (g n))
  | mul {f g} : Gen B f → Gen B g → Gen B (fun n => f n * g n)

/-- The doubling budget. -/
def TwoPow : Budget := fun n => 2 ^ n

theorem linear_polyBounded {f : Budget} (h : Linear f) : PolyBounded f := by
  obtain ⟨a, b, hf⟩ := h
  refine ⟨a + b, 1, fun n => ?_⟩
  rw [hf n, Nat.pow_one]
  have e : (a + b) * (n + 1) = a * n + a + (b * n + b) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
  omega

theorem gen_linear_polyBounded {f : Budget} (h : Gen Linear f) : PolyBounded f := by
  induction h with
  | base hb => exact linear_polyBounded hb
  | comp _ _ ihf ihg => exact polyBounded_comp ihf ihg
  | mul _ _ ihf ihg => exact polyBounded_mul ihf ihg

theorem gen_congr {B : Budget → Prop} {f g : Budget} (h : ∀ n, f n = g n)
    (hf : Gen B f) : Gen B g :=
  (funext h : f = g) ▸ hf

theorem pow_in_gen_linear (k : Nat) : Gen Linear (fun n => (n + 1) ^ k) := by
  induction k with
  | zero =>
    exact gen_congr (fun n => (Nat.pow_zero (n + 1)).symm)
      (Gen.base (f := fun _ => 1) ⟨0, 1, fun n => by rw [Nat.zero_mul, Nat.zero_add]⟩)
  | succ k ih =>
    have hlin : Gen Linear (fun n => n + 1) :=
      Gen.base ⟨1, 1, fun n => by rw [Nat.one_mul]⟩
    exact gen_congr (fun n => (Nat.pow_succ (n + 1) k).symm) (Gen.mul ih hlin)

theorem sq_le_two_pow : ∀ s, 4 ≤ s → s * s ≤ 2 ^ s := by
  intro s
  induction s with
  | zero => intro h; exact absurd h (by decide)
  | succ s ih =>
    intro hs
    rcases Nat.lt_or_ge s 4 with h4 | h4
    · have h3 : s = 3 := by omega
      subst h3
      decide
    · have h1 := ih h4
      have e : (s + 1) * (s + 1) = s * s + s + (s + 1) := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      have h4s : 4 * s ≤ s * s := Nat.mul_le_mul_right s h4
      have hstep : (s + 1) * (s + 1) ≤ 2 * (s * s) := by omega
      calc (s + 1) * (s + 1) ≤ 2 * (s * s) := hstep
        _ ≤ 2 * 2 ^ s := Nat.mul_le_mul_left 2 h1
        _ = 2 ^ (s + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem self_lt_two_pow : ∀ n : Nat, n < 2 ^ n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have e : (2 : Nat) ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ]
      omega
    omega

/-- The doubling budget beats every bound `c * (n+1)^k` somewhere. -/
theorem two_pow_escapes (c k : Nat) : ∃ n, c * (n + 1) ^ k < 2 ^ n := by
  refine ⟨k * (k + c + 4) + c + 1, ?_⟩
  have hs4 : 4 ≤ k + c + 4 := by omega
  have hsq := sq_le_two_pow (k + c + 4) hs4
  have hB : (k + c + 4) * (k + c + 4) =
      k * (k + c + 4) + c * (k + c + 4) + 4 * (k + c + 4) := by
    rw [Nat.add_mul, Nat.add_mul]
  have hc : c ≤ c * (k + c + 4) := by
    have := Nat.mul_le_mul_left c (show 1 ≤ k + c + 4 by omega)
    rw [Nat.mul_one] at this
    exact this
  have hn1 : k * (k + c + 4) + c + 1 + 1 ≤ 2 ^ (k + c + 4) := by omega
  have hpk : (k * (k + c + 4) + c + 1 + 1) ^ k ≤ 2 ^ ((k + c + 4) * k) := by
    calc (k * (k + c + 4) + c + 1 + 1) ^ k ≤ (2 ^ (k + c + 4)) ^ k :=
          Nat.pow_le_pow_left hn1 k
      _ = 2 ^ ((k + c + 4) * k) := (Nat.pow_mul 2 (k + c + 4) k).symm
  have hlt : c < 2 ^ (c + 1) := by
    have h1 := self_lt_two_pow c
    have h2 : (2 : Nat) ^ c ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hXpos : 0 < 2 ^ ((k + c + 4) * k) := Nat.pow_pos (by omega)
  have hmul1 : c * ((k * (k + c + 4) + c + 1 + 1) ^ k) ≤ c * 2 ^ ((k + c + 4) * k) :=
    Nat.mul_le_mul_left c hpk
  have hsucc : (c + 1) * 2 ^ ((k + c + 4) * k) =
      c * 2 ^ ((k + c + 4) * k) + 2 ^ ((k + c + 4) * k) :=
    Nat.succ_mul c (2 ^ ((k + c + 4) * k))
  have hmul2 : (c + 1) * 2 ^ ((k + c + 4) * k) ≤ 2 ^ (c + 1) * 2 ^ ((k + c + 4) * k) :=
    Nat.mul_le_mul_right (2 ^ ((k + c + 4) * k)) (by omega)
  have hpowadd : (2 : Nat) ^ (c + 1) * 2 ^ ((k + c + 4) * k) =
      2 ^ (c + 1 + (k + c + 4) * k) := (Nat.pow_add 2 (c + 1) ((k + c + 4) * k)).symm
  have hexp : c + 1 + (k + c + 4) * k = k * (k + c + 4) + c + 1 := by
    rw [Nat.mul_comm]
    omega
  rw [hexp] at hpowadd
  omega

/-- The doubling budget is not polynomially bounded. -/
theorem two_pow_not_polyBounded : ¬ PolyBounded TwoPow := by
  intro h
  obtain ⟨c, k, hb⟩ := h
  obtain ⟨n, hn⟩ := two_pow_escapes c k
  have hbn : (2 : Nat) ^ n ≤ c * (n + 1) ^ k := hb n
  omega

/-- Summary conjunction (19L57G1 BC2, legacy name kept): the first and third conjuncts restate
`gen_linear_polyBounded` and `two_pow_not_polyBounded`; the middle conjunct holds by definition
(`Gen.base`) and carries no content of its own. -/
theorem generators_decide_the_class :
    (∀ f, Gen Linear f → PolyBounded f) ∧
      Gen (fun f => Linear f ∨ f = TwoPow) TwoPow ∧ ¬ PolyBounded TwoPow :=
  ⟨fun _ h => gen_linear_polyBounded h, Gen.base (Or.inr rfl), two_pow_not_polyBounded⟩

/-- Dominated by some member of the closure. -/
def Dominated (B : Budget → Prop) (f : Budget) : Prop := ∃ g, Gen B g ∧ ∀ n, f n ≤ g n

/-- 19L57G1 BC1 repaired: the polynomial class is the domination closure of `Gen Linear`. -/
theorem polyBounded_iff_dominated (f : Budget) : PolyBounded f ↔ Dominated Linear f := by
  constructor
  · intro h
    obtain ⟨c, k, hb⟩ := h
    have hc : Gen Linear (fun _ => c) :=
      Gen.base ⟨0, c, fun n => by rw [Nat.zero_mul, Nat.zero_add]⟩
    exact ⟨fun n => c * (n + 1) ^ k, Gen.mul hc (pow_in_gen_linear k), hb⟩
  · intro h
    obtain ⟨g, hg, hle⟩ := h
    exact polyBounded_of_le hle (gen_linear_polyBounded hg)

theorem linear_mono {f : Budget} (h : Linear f) : Mono f := by
  obtain ⟨a, b, hf⟩ := h
  intro m n hmn
  rw [hf m, hf n]
  have := Nat.mul_le_mul_left a hmn
  omega

theorem gen_linear_mono {f : Budget} (h : Gen Linear f) : Mono f := by
  induction h with
  | base hb => exact linear_mono hb
  | comp _ _ ihf ihg => exact fun m n hmn => ihf _ _ (ihg m n hmn)
  | mul _ _ ihf ihg => exact fun m n hmn => Nat.mul_le_mul (ihf m n hmn) (ihg m n hmn)

/-- The parity budget. -/
def Parity : Budget := fun n => n % 2

/-- 19L57G1 separation: a polynomially bounded budget outside `Gen Linear`. -/
theorem polyBounded_without_gen_linear : PolyBounded Parity ∧ ¬ Gen Linear Parity := by
  refine ⟨⟨1, 0, fun n => ?_⟩, fun h => absurd (gen_linear_mono h 1 2 (by decide)) (by decide)⟩
  show n % 2 ≤ 1 * (n + 1) ^ 0
  have h : n % 2 < 2 := Nat.mod_lt n (by decide)
  rw [Nat.pow_zero, Nat.mul_one]
  omega

/-! ## Part 2. P and NP relative to a declared cost model -/

/-- Inputs and outputs are bit words. -/
abbrev Word := List Bool

/-- A declared cost model. `run e x` is the output word and the step count of program `e` on `x`
(programs here are total). Laws, as named fields:
* `comp_out`: `comp q p` runs `p` then `q`;
* `comp_cost`: composition costs at most `κ` times the sum of the two step counts plus the input
  length plus one (additive cost with a linear overhead);
* `size_law`: a run writes at most one output letter per step beyond the input length.
The concrete binary tape machine instance is supplied downstream (`OWE-54`, `OWE-62`; see
`Computation.StandardTapeClasses`). -/
structure CostModel where
  Prog : Type
  run : Prog → Word → Word × Nat
  comp : Prog → Prog → Prog
  κ : Nat
  comp_out : ∀ q p x, (run (comp q p) x).1 = (run q (run p x).1).1
  comp_cost : ∀ q p x, (run (comp q p) x).2 ≤
    κ * ((run p x).2 + (run q (run p x).1).2 + x.length + 1)
  size_law : ∀ p x, (run p x).1.length ≤ (run p x).2 + x.length

namespace CostModel
variable (M : CostModel)
/-- Output of a run. -/
def out (e : M.Prog) (x : Word) : Word := (M.run e x).1
/-- Step count of a run. -/
def steps (e : M.Prog) (x : Word) : Nat := (M.run e x).2
end CostModel

/-- A program runs within a polynomial budget in the input length. -/
def PolyProg (M : CostModel) (e : M.Prog) : Prop :=
  ∃ c k, ∀ w, M.steps e w ≤ c * (w.length + 1) ^ k

/-- `e` decides `L`: accept means output exactly `[true]`. -/
def Decides (M : CostModel) (e : M.Prog) (L : Word → Prop) : Prop :=
  ∀ w, L w ↔ M.out e w = [true]

/-- P relative to `M`: decided by a program within a polynomial budget in `|w|`. -/
def InP (M : CostModel) (L : Word → Prop) : Prop := ∃ e, PolyProg M e ∧ Decides M e L

/-- NP relative to `M` and a pairing `pair`: an explicit polynomial witness bound and a P-verifier on
pairs, with `x ∈ L ↔ ∃ y, |y| ≤ c (|x|+1)^k ∧ V (pair x y)`. -/
def NP (M : CostModel) (pair : Word → Word → Word) (L : Word → Prop) : Prop :=
  ∃ c k, ∃ V : Word → Prop, InP M V ∧
    ∀ x, L x ↔ ∃ y, y.length ≤ c * (x.length + 1) ^ k ∧ V (pair x y)

/-- Declared size law of a pairing: linear size. Used only by `verifier_poly_in_x`. -/
structure PairLen (pair : Word → Word → Word) where
  pairConst : Nat
  pair_len : ∀ x y, (pair x y).length ≤ pairConst * (x.length + y.length + 1)

/-- Declared projection law of a pairing over a cost model: a first projection program
(`proj_out`, `proj_poly`). Used only by `p_sub_np`. -/
structure Projection (M : CostModel) (pair : Word → Word → Word) where
  fst : M.Prog
  proj_out : ∀ x y, M.out fst (pair x y) = x
  proj_poly : PolyProg M fst

/-- Declared transport laws of a pairing over a cost model: a first-component map (`pmap_out`,
`pmap_poly`) and a witness-length guard for explicit polynomials (`guard_out`, `guard_poly`).
Used only by `np_preimage` and `np_transport`. -/
structure PairTransport (M : CostModel) (pair : Word → Word → Word) where
  pmap : M.Prog → M.Prog
  pmap_out : ∀ h x y, M.out (pmap h) (pair x y) = pair (M.out h x) y
  pmap_poly : ∀ h, PolyProg M h → PolyProg M (pmap h)
  guard : Nat → Nat → M.Prog → M.Prog
  guard_out : ∀ c k e x y, M.out (guard c k e) (pair x y) =
    if y.length ≤ c * (x.length + 1) ^ k then M.out e (pair x y) else []
  guard_poly : ∀ c k e, PolyProg M e → PolyProg M (guard c k e)

/-- "P = NP within the declared model `M` with pairing `pair`": every NP language of the model is
in P of the model. MODEL-RELATIVE: it holds in the degenerate `fnModel` (`fnModel_PEqualsNP`), so
on arbitrary `CostModel` instances it is not the Clay question. For the binary tape model
discharging `OWE-54` and `OWE-62` (`Computation.StandardTapeClasses.p_iff`, `np_iff`), it coincides
with the deterministic Turing-machine question (`OWE-51`), which remains open. -/
def PEqualsNP (M : CostModel) (pair : Word → Word → Word) : Prop := ∀ L, NP M pair L → InP M L

section Model
variable {M : CostModel}

theorem out_comp (q p : M.Prog) (x : Word) : M.out (M.comp q p) x = M.out q (M.out p x) :=
  M.comp_out q p x

/-- Polynomial time gives a polynomial output size (from `size_law`). -/
theorem polyProg_size {e : M.Prog} (he : PolyProg M e) :
    ∃ c k, ∀ w, (M.out e w).length ≤ c * (w.length + 1) ^ k := by
  obtain ⟨c, k, hb⟩ := he
  obtain ⟨c', k', hF⟩ := polyBounded_add (polyBounded_powBound c k) polyBounded_id
  exact ⟨c', k', fun w => Nat.le_trans (Nat.le_trans (M.size_law e w)
    (Nat.add_le_add_right (hb w) _)) (hF w.length)⟩

/-- Composition stays within a polynomial budget. -/
theorem comp_poly {p q : M.Prog} (hp : PolyProg M p) (hq : PolyProg M q) :
    PolyProg M (M.comp q p) := by
  obtain ⟨cp, kp, hbp⟩ := hp
  obtain ⟨cq, kq, hbq⟩ := hq
  have hA := polyBounded_powBound cp kp
  have hB : PolyBounded (fun n => cp * (n + 1) ^ kp + n) := polyBounded_add hA polyBounded_id
  have hC : PolyBounded (fun n => cq * ((cp * (n + 1) ^ kp + n) + 1) ^ kq) :=
    polyBounded_comp (f := fun m => cq * (m + 1) ^ kq) (polyBounded_powBound cq kq) hB
  have hD : PolyBounded (fun n => cp * (n + 1) ^ kp + cq * ((cp * (n + 1) ^ kp + n) + 1) ^ kq
      + n + 1) :=
    polyBounded_add (polyBounded_add (polyBounded_add hA hC) polyBounded_id) (polyBounded_const 1)
  obtain ⟨c, k, hF⟩ := polyBounded_mul (polyBounded_const M.κ) hD
  refine ⟨c, k, fun w => Nat.le_trans ?_ (hF w.length)⟩
  have h1 := hbp w
  have hsz : (M.out p w).length ≤ cp * (w.length + 1) ^ kp + w.length :=
    Nat.le_trans (M.size_law p w) (Nat.add_le_add_right h1 _)
  have h2 : M.steps q (M.out p w) ≤ cq * ((cp * (w.length + 1) ^ kp + w.length) + 1) ^ kq :=
    Nat.le_trans (hbq _) (powBound_mono cq kq hsz)
  have hc := M.comp_cost q p w
  exact Nat.le_trans hc (Nat.mul_le_mul_left M.κ
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h1 h2) _) _))

theorem inP_congr {L L' : Word → Prop} (h : ∀ w, L w ↔ L' w) (hL : InP M L) : InP M L' := by
  obtain ⟨e, he, hd⟩ := hL
  exact ⟨e, he, fun w => (h w).symm.trans (hd w)⟩

/-- P is closed under preimages along polynomial-time programs. -/
theorem inP_preimage {L : Word → Prop} (hL : InP M L) {h : M.Prog} (hh : PolyProg M h) :
    InP M (fun w => L (M.out h w)) := by
  obtain ⟨e, he, hd⟩ := hL
  exact ⟨M.comp e h, comp_poly hh he, fun w => by rw [out_comp]; exact hd _⟩

/-- Atlas Proposition 6.1, P half: with `g ∘ f = id` and both translations polynomial, membership
in P transports both ways between `L` and its translation `L' = L ∘ g`. -/
theorem p_transport {f g : M.Prog} (hf : PolyProg M f) (hg : PolyProg M g)
    (hgf : ∀ x, M.out g (M.out f x) = x) {L L' : Word → Prop}
    (hL' : ∀ w, L' w ↔ L (M.out g w)) : InP M L ↔ InP M L' := by
  constructor
  · intro hL
    exact inP_congr (fun w => (hL' w).symm) (inP_preimage hL hg)
  · intro hL
    refine inP_congr (fun x => ?_) (inP_preimage hL hf)
    show L' (M.out f x) ↔ L x
    rw [hL', hgf]

theorem np_congr {pair : Word → Word → Word} {L L' : Word → Prop} (h : ∀ w, L w ↔ L' w)
    (hL : NP M pair L) : NP M pair L' := by
  obtain ⟨c, k, V, hV, hx⟩ := hL
  exact ⟨c, k, V, hV, fun x => (h x).symm.trans (hx x)⟩

/-- NP is closed under preimages along polynomial-time programs (uses `pmap` and `guard`). -/
theorem np_preimage {pair : Word → Word → Word} (pt : PairTransport M pair) {L : Word → Prop}
    (hL : NP M pair L) {h : M.Prog}
    (hh : PolyProg M h) : NP M pair (fun w => L (M.out h w)) := by
  obtain ⟨c, k, V, ⟨eV, heV, hdV⟩, hx⟩ := hL
  obtain ⟨ch, kh, hsz⟩ := polyProg_size hh
  obtain ⟨c2, k2, hF⟩ := polyBounded_comp (polyBounded_powBound c k) (polyBounded_powBound ch kh)
  let e' := M.comp (pt.guard c k eV) (pt.pmap h)
  refine ⟨c2, k2, fun w => M.out e' w = [true],
    ⟨e', comp_poly (pt.pmap_poly h hh) (pt.guard_poly c k eV heV), fun _ => Iff.rfl⟩,
    fun w => ?_⟩
  have key : ∀ y, M.out e' (pair w y) =
      if y.length ≤ c * ((M.out h w).length + 1) ^ k then M.out eV (pair (M.out h w) y)
      else [] := by
    intro y
    show M.out (M.comp (pt.guard c k eV) (pt.pmap h)) (pair w y) = _
    rw [out_comp, pt.pmap_out, pt.guard_out]
  have hbig : c * ((M.out h w).length + 1) ^ k ≤ c2 * (w.length + 1) ^ k2 :=
    Nat.le_trans (powBound_mono c k (hsz w)) (hF w.length)
  show L (M.out h w) ↔ _
  rw [hx]
  constructor
  · rintro ⟨y, hy, hv⟩
    refine ⟨y, Nat.le_trans hy hbig, ?_⟩
    show M.out e' (pair w y) = [true]
    rw [key, if_pos hy]
    exact (hdV _).mp hv
  · rintro ⟨y, _, hv⟩
    have hv' : M.out e' (pair w y) = [true] := hv
    rw [key] at hv'
    by_cases hy : y.length ≤ c * ((M.out h w).length + 1) ^ k
    · rw [if_pos hy] at hv'
      exact ⟨y, hy, (hdV _).mpr hv'⟩
    · rw [if_neg hy] at hv'
      exact absurd hv' (by decide)

/-- Atlas Proposition 6.1, NP half. -/
theorem np_transport {pair : Word → Word → Word} (pt : PairTransport M pair) {f g : M.Prog} (hf : PolyProg M f) (hg : PolyProg M g)
    (hgf : ∀ x, M.out g (M.out f x) = x) {L L' : Word → Prop}
    (hL' : ∀ w, L' w ↔ L (M.out g w)) : NP M pair L ↔ NP M pair L' := by
  constructor
  · intro hL
    exact np_congr (fun w => (hL' w).symm) (np_preimage pt hL hg)
  · intro hL
    refine np_congr (fun x => ?_) (np_preimage pt hL hf)
    show L' (M.out f x) ↔ L x
    rw [hL', hgf]

/-- P ⊆ NP in the declared model: the verifier projects to `x` (projection law) and runs the
decider; the empty witness suffices. -/
theorem p_sub_np {pair : Word → Word → Word} (pr : Projection M pair) {L : Word → Prop}
    (hL : InP M L) : NP M pair L := by
  obtain ⟨e, he, hd⟩ := hL
  refine ⟨0, 0, fun w => M.out (M.comp e pr.fst) w = [true],
    ⟨M.comp e pr.fst, comp_poly pr.proj_poly he, fun _ => Iff.rfl⟩, fun x => ?_⟩
  have key : ∀ y, M.out (M.comp e pr.fst) (pair x y) = M.out e x := by
    intro y; rw [out_comp, pr.proj_out]
  constructor
  · intro hx
    refine ⟨[], Nat.zero_le _, ?_⟩
    show M.out (M.comp e pr.fst) (pair x []) = [true]
    rw [key]; exact (hd x).mp hx
  · rintro ⟨y, _, hv⟩
    have hv' : M.out (M.comp e pr.fst) (pair x y) = [true] := hv
    rw [key] at hv'
    exact (hd x).mpr hv'

/-- The verifier's run time is polynomial in `|x|` on admissible witnesses (uses `pair_len`). -/
theorem verifier_poly_in_x {pair : Word → Word → Word} (pl : PairLen pair) {e : M.Prog} (he : PolyProg M e) (c k : Nat) :
    ∃ c' k', ∀ x y, y.length ≤ c * (x.length + 1) ^ k →
      M.steps e (pair x y) ≤ c' * (x.length + 1) ^ k' := by
  obtain ⟨ce, ke, hb⟩ := he
  have hS : PolyBounded (fun n => pl.pairConst * (n + c * (n + 1) ^ k + 1)) :=
    polyBounded_mul (polyBounded_const _)
      (polyBounded_add (polyBounded_add polyBounded_id (polyBounded_powBound c k))
        (polyBounded_const 1))
  obtain ⟨c', k', hF⟩ := polyBounded_comp (polyBounded_powBound ce ke) hS
  refine ⟨c', k', fun x y hy => Nat.le_trans (hb _) (Nat.le_trans ?_ (hF x.length))⟩
  apply powBound_mono
  exact Nat.le_trans (pl.pair_len x y) (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add_left hy _) _))

end Model

/-! ### Instances of the declared laws (neither is a machine model) -/

/-- The degenerate function model: programs are all functions, cost is output length. -/
def fnModel : CostModel where
  Prog := Word → Word
  run e x := (e x, (e x).length)
  comp q p := fun x => q (p x)
  κ := 1
  comp_out _ _ _ := rfl
  comp_cost q p x := by
    show (q (p x)).length ≤ 1 * ((p x).length + (q (p x)).length + x.length + 1)
    omega
  size_law _ _ := Nat.le_add_right _ _

/-- Bit doubling. -/
def dbl : Word → Word
  | [] => []
  | b :: x => b :: b :: dbl x

/-- Pairing: doubled first component, separator `true false`, then the second component. -/
def tpair (x y : Word) : Word := dbl x ++ true :: false :: y

/-- Decoder of `tpair`. -/
def dec : Word → Word × Word
  | a :: b :: rest => if a = b then (a :: (dec rest).1, (dec rest).2) else ([], rest)
  | _ => ([], [])

theorem dbl_length (x : Word) : (dbl x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [dbl, List.length_cons, ih]; omega

theorem dec_tpair (x y : Word) : dec (tpair x y) = (x, y) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have ih' : dec (dbl x ++ true :: false :: y) = (x, y) := ih
    show dec (b :: b :: (dbl x ++ true :: false :: y)) = (b :: x, y)
    simp only [dec, if_pos, ih']

theorem dec_length : ∀ w : Word, (dec w).1.length ≤ w.length ∧ (dec w).2.length ≤ w.length
  | [] => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | [_] => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | a :: b :: rest => by
    have ih := dec_length rest
    by_cases h : a = b
    · simp only [dec, if_pos h, List.length_cons]
      exact ⟨by omega, by omega⟩
    · simp only [dec, if_neg h, List.length_cons, List.length_nil]
      exact ⟨by omega, by omega⟩

/-- The function model carries the pairing laws (size, projection, transport). -/
def fnPairLen : PairLen tpair where
  pairConst := 2
  pair_len x y := by
    show (dbl x ++ true :: false :: y).length ≤ 2 * (x.length + y.length + 1)
    rw [List.length_append, dbl_length]; simp only [List.length_cons]; omega

def fnProjection : Projection fnModel tpair where
  fst := fun w => (dec w).1
  proj_out x y := by show (dec (tpair x y)).1 = x; rw [dec_tpair]
  proj_poly := ⟨1, 1, fun w => by
    show (dec w).1.length ≤ 1 * (w.length + 1) ^ 1
    have := (dec_length w).1; rw [Nat.pow_one, Nat.one_mul]; omega⟩

def fnTransport : PairTransport fnModel tpair where
  pmap h := fun w => tpair (h (dec w).1) (dec w).2
  pmap_out h x y := by show tpair (h (dec (tpair x y)).1) (dec (tpair x y)).2 = _; rw [dec_tpair]; rfl
  pmap_poly h hh := by
    obtain ⟨c, k, hb⟩ := hh
    have hS : PolyBounded (fun n => 2 * (c * (n + 1) ^ k) + 2 + n) :=
      polyBounded_add (polyBounded_add (polyBounded_mul (polyBounded_const 2)
        (polyBounded_powBound c k)) (polyBounded_const 2)) polyBounded_id
    obtain ⟨c', k', hF⟩ := hS
    refine ⟨c', k', fun w => Nat.le_trans ?_ (hF w.length)⟩
    show (dbl (h (dec w).1) ++ true :: false :: (dec w).2).length ≤ _
    rw [List.length_append, dbl_length]
    simp only [List.length_cons]
    have h1 : (h (dec w).1).length ≤ c * (w.length + 1) ^ k :=
      Nat.le_trans (hb (dec w).1) (powBound_mono c k (dec_length w).1)
    have h2 := (dec_length w).2
    omega
  guard c k e := fun w =>
    if (dec w).2.length ≤ c * ((dec w).1.length + 1) ^ k then e w else []
  guard_out c k e x y := by
    show (if (dec (tpair x y)).2.length ≤ c * ((dec (tpair x y)).1.length + 1) ^ k
      then e (tpair x y) else []) = _
    rw [dec_tpair]; rfl
  guard_poly c k e he := by
    obtain ⟨c', k', hb⟩ := he
    refine ⟨c', k', fun w => Nat.le_trans ?_ (hb w)⟩
    show (if (dec w).2.length ≤ c * ((dec w).1.length + 1) ^ k then e w else []).length ≤
      (e w).length
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

/-- In the degenerate function model every decidable language is in P; so `fnModel` witnesses that
the laws are jointly satisfiable and says nothing about machines. -/
theorem fnModel_all_in_P (L : Word → Prop) [DecidablePred L] : InP fnModel L := by
  refine ⟨fun w => if L w then [true] else [], ⟨1, 0, fun w => ?_⟩, fun w => ?_⟩
  · show (if L w then [true] else []).length ≤ 1 * (w.length + 1) ^ 0
    rw [Nat.pow_zero]; split <;> simp
  · show L w ↔ (if L w then [true] else []) = [true]
    by_cases h : L w
    · rw [if_pos h]; exact ⟨fun _ => rfl, fun _ => h⟩
    · rw [if_neg h]; exact ⟨fun h' => absurd h' h, fun h' => absurd h' (by decide)⟩

/-- All words of length at most `n`. -/
def allWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => [] :: ((allWords n).map (true :: ·) ++ (allWords n).map (false :: ·))

theorem mem_allWords : ∀ (n : Nat) (y : Word), y.length ≤ n → y ∈ allWords n
  | 0, [], _ => by simp [allWords]
  | 0, _ :: _, h => by simp at h
  | n + 1, [], _ => by simp [allWords]
  | n + 1, b :: y, h => by
    have ih := mem_allWords n y (by simp at h; omega)
    cases b <;> simp [allWords, ih]

theorem len_allWords : ∀ (n : Nat) (y : Word), y ∈ allWords n → y.length ≤ n
  | 0, y, h => by simp [allWords] at h; subst h; simp
  | n + 1, y, h => by
    simp only [allWords, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · simp
    · have := len_allWords n z hz; simp; omega
    · have := len_allWords n z hz; simp; omega

/-- `PEqualsNP` holds in the degenerate function model (the witness space below the bound is finite
and every function is a program of output-length cost). So `PEqualsNP` is a property of the
declared model, not the Clay question. -/
theorem fnModel_PEqualsNP : PEqualsNP fnModel tpair := by
  intro L ⟨c, k, V, ⟨eV, _, hdV⟩, hx⟩
  refine ⟨fun x => if (allWords (c * (x.length + 1) ^ k)).any
      (fun y => decide (eV (tpair x y) = [true])) then [true] else [], ⟨1, 0, fun w => ?_⟩,
      fun x => ?_⟩
  · show (if _ then [true] else []).length ≤ _
    split <;> simp
  · show L x ↔ (if _ then [true] else []) = [true]
    rw [hx]
    constructor
    · rintro ⟨y, hy, hv⟩
      have : (allWords (c * (x.length + 1) ^ k)).any
          (fun y => decide (eV (tpair x y) = [true])) = true :=
        List.any_eq_true.mpr ⟨y, mem_allWords _ _ hy, by
          have h2 : eV (tpair x y) = [true] := (hdV _).mp hv; simp [h2]⟩
      rw [if_pos this]
    · intro h
      split at h
      · rename_i hh
        obtain ⟨y, hm, hv⟩ := List.any_eq_true.mp hh
        exact ⟨y, len_allWords _ _ hm, (hdV _).mpr (by
          have h2 : eV (tpair x y) = [true] := of_decide_eq_true hv; exact h2)⟩
      · exact absurd h (by decide)

/-- Programs of the minimal model: identity, constants, composition. -/
inductive MProg where
  | idp : MProg
  | constp : Word → MProg
  | comp : MProg → MProg → MProg

def MProg.eval : MProg → Word → Word × Nat
  | .idp, x => (x, 0)
  | .constp w, _ => (w, w.length)
  | .comp q p, x => (q.eval (p.eval x).1).1 |> fun o =>
      (o, (p.eval x).2 + (q.eval (p.eval x).1).2)

theorem MProg.eval_size : ∀ (p : MProg) (x : Word), (p.eval x).1.length ≤ (p.eval x).2 + x.length
  | .idp, x => by simp [MProg.eval]
  | .constp w, _ => Nat.le_add_right _ _
  | .comp q p, x => by
    have h1 := MProg.eval_size p x
    have h2 := MProg.eval_size q (p.eval x).1
    show (q.eval (p.eval x).1).1.length ≤ (p.eval x).2 + (q.eval (p.eval x).1).2 + x.length
    omega

/-- The minimal model (for countermodels). -/
def minModel : CostModel where
  Prog := MProg
  run := MProg.eval
  comp := MProg.comp
  κ := 1
  comp_out _ _ _ := rfl
  comp_cost q p x := by
    show ((MProg.comp q p).eval x).2 ≤ 1 * ((p.eval x).2 + (q.eval (p.eval x).1).2 + x.length + 1)
    simp only [MProg.eval]
    omega
  size_law := MProg.eval_size

/-- Every program of `minModel` computes the identity or a constant. -/
theorem minModel_out_shape :
    ∀ p : MProg, (∀ x, (p.eval x).1 = x) ∨ ∃ w, ∀ x, (p.eval x).1 = w
  | .idp => Or.inl fun _ => rfl
  | .constp w => Or.inr ⟨w, fun _ => rfl⟩
  | .comp q p => by
    rcases minModel_out_shape q with hq | ⟨wq, hq⟩
    · rcases minModel_out_shape p with hp | ⟨wp, hp⟩
      · exact Or.inl fun x => by show (q.eval (p.eval x).1).1 = x; rw [hq, hp]
      · exact Or.inr ⟨wp, fun x => by show (q.eval (p.eval x).1).1 = wp; rw [hq, hp]⟩
    · exact Or.inr ⟨wq, fun x => by show (q.eval (p.eval x).1).1 = wq; rw [hq]⟩

/-- A language outside P of `minModel`: all words other than `[true]`. -/
theorem minModel_not_inP : ¬ InP minModel (fun x => x ≠ [true]) := by
  rintro ⟨e, _, hd⟩
  have h1 := hd [true]
  have h2 := hd [false]
  change ([true] ≠ [true] ↔ (MProg.eval e [true]).1 = [true]) at h1
  change ([false] ≠ [true] ↔ (MProg.eval e [false]).1 = [true]) at h2
  rcases minModel_out_shape e with he | ⟨w, he⟩
  · rw [he] at h1; exact h1.mpr rfl rfl
  · rw [he] at h1 h2
    exact h1.mpr (h2.mp (by decide)) rfl

theorem minModel_const_poly (w : Word) : PolyProg minModel (MProg.constp w) :=
  ⟨w.length, 0, fun _ => by
    show w.length ≤ w.length * (_ + 1) ^ 0; rw [Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl _⟩

theorem minModel_id_poly : PolyProg minModel MProg.idp :=
  ⟨0, 0, fun _ => Nat.le_refl 0⟩

/-- Countermodel for `p_transport`: without the round trip `g ∘ f = id`, a language outside P
has a translation (along polynomial programs) that is in P. -/
theorem transport_needs_round_trip :
    ∃ (f g : MProg) (L L' : Word → Prop), PolyProg minModel f ∧ PolyProg minModel g ∧
      (∀ w, L' w ↔ L (minModel.out g w)) ∧ InP minModel L' ∧ ¬ InP minModel L := by
  refine ⟨MProg.idp, MProg.constp [], fun x => x ≠ [true], fun _ => True, minModel_id_poly,
    minModel_const_poly [], fun w => ?_, ?_, minModel_not_inP⟩
  · show True ↔ ([] : Word) ≠ [true]
    exact ⟨fun _ => by decide, fun _ => trivial⟩
  · refine ⟨MProg.constp [true], minModel_const_poly _, fun w => ?_⟩
    show True ↔ [true] = [true]
    exact ⟨fun _ => rfl, fun _ => trivial⟩

/-- Countermodel for `p_sub_np`: with a pairing that forgets `x` (so no projection law), the
language `{[true]}`, which is in P, is not in NP. -/
theorem p_sub_np_needs_projection :
    InP minModel (fun x => x = [true]) ∧ ¬ NP minModel (fun _ y => y) (fun x => x = [true]) := by
  refine ⟨⟨MProg.idp, minModel_id_poly, fun w => Iff.rfl⟩, ?_⟩
  rintro ⟨c, k, V, _, hx⟩
  obtain ⟨y, hy, hv⟩ := (hx [true]).mp rfl
  have : [false] = [true] := (hx [false]).mpr ⟨y, hy, hv⟩
  exact absurd this (by decide)

/-! ### A syntactic model with an injective program code (host of the NP countermodel) -/

/-- Programs of the syntactic model. -/
inductive SProg where
  | idp : SProg
  | fstp : SProg
  | constp : Word → SProg
  | comp : SProg → SProg → SProg
  | pmap : SProg → SProg
  | guard : Nat → Nat → SProg → SProg

def SProg.out : SProg → Word → Word
  | .idp, x => x
  | .fstp, x => (dec x).1
  | .constp w, _ => w
  | .comp q p, x => q.out (p.out x)
  | .pmap h, w => tpair (h.out (dec w).1) (dec w).2
  | .guard c k e, w =>
    if (dec w).2.length ≤ c * ((dec w).1.length + 1) ^ k then e.out w else []

def SProg.steps : SProg → Word → Nat
  | .idp, x => x.length
  | .fstp, x => x.length
  | .constp w, _ => w.length
  | .comp q p, x => p.steps x + q.steps (p.out x)
  | .pmap h, w => 2 * h.steps (dec w).1 + 2 + w.length
  | .guard _ _ e, w => e.steps w

theorem SProg.out_le_steps : ∀ (p : SProg) (x : Word), (p.out x).length ≤ p.steps x
  | .idp, _ => Nat.le_refl _
  | .fstp, x => (dec_length x).1
  | .constp _, _ => Nat.le_refl _
  | .comp q p, x => by
    have h1 := SProg.out_le_steps q (p.out x)
    show (q.out (p.out x)).length ≤ p.steps x + q.steps (p.out x)
    omega
  | .pmap h, w => by
    have h1 := SProg.out_le_steps h (dec w).1
    have h2 := (dec_length w).2
    show (dbl (h.out (dec w).1) ++ true :: false :: (dec w).2).length ≤
      2 * h.steps (dec w).1 + 2 + w.length
    rw [List.length_append, dbl_length]; simp only [List.length_cons]; omega
  | .guard c k e, w => by
    have h1 := SProg.out_le_steps e w
    show (if (dec w).2.length ≤ c * ((dec w).1.length + 1) ^ k then e.out w else []).length ≤
      e.steps w
    split
    · exact h1
    · exact Nat.zero_le _

/-- The syntactic model: every program is a finite term, cost is computed along the term. -/
def synModel : CostModel where
  Prog := SProg
  run p x := (p.out x, p.steps x)
  comp := SProg.comp
  κ := 1
  comp_out _ _ _ := rfl
  comp_cost q p x := by
    show p.steps x + q.steps (p.out x) ≤ 1 * (p.steps x + q.steps (p.out x) + x.length + 1)
    omega
  size_law p x := Nat.le_trans (SProg.out_le_steps p x) (Nat.le_add_right _ _)

def synProjection : Projection synModel tpair where
  fst := SProg.fstp
  proj_out x y := by show (dec (tpair x y)).1 = x; rw [dec_tpair]
  proj_poly := ⟨1, 1, fun w => by
    show w.length ≤ 1 * (w.length + 1) ^ 1
    rw [Nat.pow_one, Nat.one_mul]; exact Nat.le_succ _⟩

def synTransport : PairTransport synModel tpair where
  pmap := SProg.pmap
  pmap_out h x y := by
    show tpair (h.out (dec (tpair x y)).1) (dec (tpair x y)).2 = _
    rw [dec_tpair]; rfl
  pmap_poly h hh := by
    obtain ⟨c, k, hb⟩ := hh
    have hS : PolyBounded (fun n => 2 * (c * (n + 1) ^ k) + 2 + n) :=
      polyBounded_add (polyBounded_add (polyBounded_mul (polyBounded_const 2)
        (polyBounded_powBound c k)) (polyBounded_const 2)) polyBounded_id
    obtain ⟨c', k', hF⟩ := hS
    refine ⟨c', k', fun w => Nat.le_trans ?_ (hF w.length)⟩
    show 2 * h.steps (dec w).1 + 2 + w.length ≤ 2 * (c * (w.length + 1) ^ k) + 2 + w.length
    have h1 : h.steps (dec w).1 ≤ c * (w.length + 1) ^ k :=
      Nat.le_trans (hb (dec w).1) (powBound_mono c k (dec_length w).1)
    omega
  guard := SProg.guard
  guard_out c k e x y := by
    show (if (dec (tpair x y)).2.length ≤ c * ((dec (tpair x y)).1.length + 1) ^ k
      then e.out (tpair x y) else []) = _
    rw [dec_tpair]; rfl
  guard_poly _ _ _ he := he

/-- Every program of `synModel` is polynomial; so `synModel` cannot host a countermodel for the
polynomiality hypotheses `hf`, `hg` of the transport theorems. -/
theorem synModel_all_poly : ∀ p : SProg, PolyProg synModel p
  | .idp => ⟨1, 1, fun w => by
      show w.length ≤ 1 * (w.length + 1) ^ 1
      rw [Nat.pow_one, Nat.one_mul]; exact Nat.le_succ _⟩
  | .fstp => synProjection.proj_poly
  | .constp w => ⟨w.length, 0, fun _ => by
      show w.length ≤ w.length * (_ + 1) ^ 0
      rw [Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl _⟩
  | .comp q p => comp_poly (M := synModel) (synModel_all_poly p) (synModel_all_poly q)
  | .pmap h => synTransport.pmap_poly h (synModel_all_poly h)
  | .guard c k e => synTransport.guard_poly c k e (synModel_all_poly e)

/-- Unary code of a number, self-delimiting. -/
def encNat : Nat → Word
  | 0 => [false]
  | n + 1 => true :: encNat n

theorem encNat_app : ∀ (n m : Nat) (r s : Word), encNat n ++ r = encNat m ++ s → n = m ∧ r = s
  | 0, 0, r, s, h => ⟨rfl, by simpa [encNat] using h⟩
  | 0, _ + 1, _, _, h => by simp [encNat] at h
  | _ + 1, 0, _, _, h => by simp [encNat] at h
  | n + 1, m + 1, r, s, h => by
    simp only [encNat, List.cons_append, List.cons.injEq, true_and] at h
    have := encNat_app n m r s h
    exact ⟨by rw [this.1], this.2⟩

/-- Length-prefixed code of a word. -/
def encWord (w : Word) : Word := encNat w.length ++ w

theorem encWord_app (w v r s : Word) (h : encWord w ++ r = encWord v ++ s) : w = v ∧ r = s := by
  unfold encWord at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hl, h2⟩ := encNat_app _ _ _ _ h
  exact List.append_inj h2 hl

/-- A self-delimiting code of programs. -/
def SProg.enc : SProg → Word
  | .idp => encNat 0
  | .fstp => encNat 1
  | .constp w => encNat 2 ++ encWord w
  | .comp q p => encNat 3 ++ (q.enc ++ p.enc)
  | .pmap h => encNat 4 ++ h.enc
  | .guard c k e => encNat 5 ++ (encNat c ++ (encNat k ++ e.enc))

theorem SProg.enc_app (a : SProg) : ∀ (b : SProg) (r s : Word), a.enc ++ r = b.enc ++ s →
    a = b ∧ r = s := by
  induction a with
  | idp =>
    intro b r s h
    cases b <;> simp only [SProg.enc, List.append_assoc] at h <;>
      obtain ⟨ht, h⟩ := encNat_app _ _ _ _ h <;> first | exact absurd ht (by decide) | skip
    exact ⟨rfl, h⟩
  | fstp =>
    intro b r s h
    cases b <;> simp only [SProg.enc, List.append_assoc] at h <;>
      obtain ⟨ht, h⟩ := encNat_app _ _ _ _ h <;> first | exact absurd ht (by decide) | skip
    exact ⟨rfl, h⟩
  | constp w =>
    intro b r s h
    cases b <;> simp only [SProg.enc, List.append_assoc] at h <;>
      obtain ⟨ht, h⟩ := encNat_app _ _ _ _ h <;> first | exact absurd ht (by decide) | skip
    obtain ⟨h1, h2⟩ := encWord_app _ _ _ _ h
    exact ⟨by rw [h1], h2⟩
  | comp q p ihq ihp =>
    intro b r s h
    cases b <;> simp only [SProg.enc, List.append_assoc] at h <;>
      obtain ⟨ht, h⟩ := encNat_app _ _ _ _ h <;> first | exact absurd ht (by decide) | skip
    obtain ⟨h1, h2⟩ := ihq _ _ _ h
    obtain ⟨h3, h4⟩ := ihp _ _ _ h2
    exact ⟨by rw [h1, h3], h4⟩
  | pmap g ih =>
    intro b r s h
    cases b <;> simp only [SProg.enc, List.append_assoc] at h <;>
      obtain ⟨ht, h⟩ := encNat_app _ _ _ _ h <;> first | exact absurd ht (by decide) | skip
    obtain ⟨h1, h2⟩ := ih _ _ _ h
    exact ⟨by rw [h1], h2⟩
  | guard c k e ih =>
    intro b r s h
    cases b <;> simp only [SProg.enc, List.append_assoc] at h <;>
      obtain ⟨ht, h⟩ := encNat_app _ _ _ _ h <;> first | exact absurd ht (by decide) | skip
    obtain ⟨h1, h⟩ := encNat_app _ _ _ _ h
    obtain ⟨h2, h⟩ := encNat_app _ _ _ _ h
    obtain ⟨h3, h4⟩ := ih _ _ _ h
    exact ⟨by rw [h1, h2, h3], h4⟩

/-- Diagonal language against the NP verifiers of `synModel`: the code of `guard c k e` is in it
iff no witness within `c (|x|+1)^k` makes `e` accept. -/
def synDiag (x : Word) : Prop :=
  ∃ c k e, x = (SProg.guard c k e).enc ∧
    ¬ ∃ y : Word, y.length ≤ c * (x.length + 1) ^ k ∧ SProg.out e (tpair x y) = [true]

/-- The diagonal language is not in NP of `synModel`. -/
theorem synDiag_not_NP : ¬ NP synModel tpair synDiag := by
  rintro ⟨c, k, V, ⟨eV, _, hd⟩, hx⟩
  have hiff : synDiag (SProg.guard c k eV).enc ↔ ¬ ∃ y : Word,
      y.length ≤ c * ((SProg.guard c k eV).enc.length + 1) ^ k ∧
      SProg.out eV (tpair (SProg.guard c k eV).enc y) = [true] := by
    constructor
    · rintro ⟨c', k', e', he, hn⟩
      have hinj := (SProg.enc_app (SProg.guard c k eV) (SProg.guard c' k' e') [] [] (by rw [List.append_nil, List.append_nil]; exact he)).1
      injection hinj with h1 h2 h3
      subst h1; subst h2; subst h3
      exact hn
    · intro hn; exact ⟨c, k, eV, rfl, hn⟩
  have h2 : synDiag (SProg.guard c k eV).enc ↔ ∃ y : Word,
      y.length ≤ c * ((SProg.guard c k eV).enc.length + 1) ^ k ∧
      SProg.out eV (tpair (SProg.guard c k eV).enc y) = [true] := by
    rw [hx]
    exact ⟨fun ⟨y, hy, hv⟩ => ⟨y, hy, (hd _).mp hv⟩, fun ⟨y, hy, hv⟩ => ⟨y, hy, (hd _).mpr hv⟩⟩
  have hn : ¬ synDiag (SProg.guard c k eV).enc := fun h => (hiff.mp h) (h2.mp h)
  exact hn (hiff.mpr fun h => hn (h2.mpr h))

/-- Countermodel for `np_transport`: without the round trip `g ∘ f = id`, a language outside NP
has a translation (along polynomial programs, in a model carrying the transport laws
`synTransport`) that is in NP. -/
theorem np_transport_needs_round_trip :
    ∃ (f g : SProg) (L L' : Word → Prop), PolyProg synModel f ∧ PolyProg synModel g ∧
      (∀ w, L' w ↔ L (synModel.out g w)) ∧ NP synModel tpair L' ∧ ¬ NP synModel tpair L := by
  refine ⟨SProg.idp, SProg.constp [], synDiag, fun _ => False, synModel_all_poly _,
    synModel_all_poly _, fun w => ?_, ?_, synDiag_not_NP⟩
  · show False ↔ synDiag []
    refine ⟨False.elim, ?_⟩
    rintro ⟨c, k, e, he, _⟩
    simp [SProg.enc, encNat] at he
  · refine ⟨0, 0, fun _ => False, ⟨SProg.constp [], synModel_all_poly _, fun w => ?_⟩,
      fun x => ⟨False.elim, fun ⟨_, _, h⟩ => h⟩⟩
    show False ↔ ([] : Word) = [true]
    exact ⟨False.elim, fun h => absurd h (by decide)⟩

/-! ## Part 3. Choice replay for an abstract finite-branching step system -/

section Branching
variable {σ : Type} (succs : σ → List σ)

/-- Nondeterministic reach in at most `t` steps; the successors of `s` are `succs s`. -/
inductive NReachLe : Nat → σ → σ → Prop where
  | refl (t : Nat) (s : σ) : NReachLe t s s
  | step {t : Nat} {s s' s'' : σ} : s' ∈ succs s → NReachLe t s' s'' → NReachLe (t + 1) s s''

/-- Deterministic replay of a choice sequence. -/
def replayN {b : Nat} : σ → List (Fin b) → Option σ
  | s, [] => some s
  | s, i :: cs => match (succs s)[i.val]? with
    | none => none
    | some s' => replayN s' cs

/-- The deterministic check: replay the choices and test acceptance. -/
def replayAccepts {b : Nat} (acc : σ → Bool) (s : σ) (cs : List (Fin b)) : Bool :=
  match replayN succs s cs with
  | some s' => acc s'
  | none => false

theorem mem_of_getElem_some {β : Type} : ∀ (L : List β) (i : Nat) (x : β), L[i]? = some x → x ∈ L
  | [], _, _, h => by simp at h
  | y :: L, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact List.mem_cons_self
  | y :: L, i + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    exact List.mem_cons_of_mem _ (mem_of_getElem_some L i x h)

theorem getElem_some_of_mem {β : Type} : ∀ (L : List β) (x : β), x ∈ L →
    ∃ i, i < L.length ∧ L[i]? = some x
  | [], _, h => absurd h List.not_mem_nil
  | y :: L, x, h => by
    rcases List.mem_cons.mp h with h | h
    · exact ⟨0, by simp, by rw [h]; rfl⟩
    · obtain ⟨i, hi, he⟩ := getElem_some_of_mem L x h
      exact ⟨i + 1, by simp; omega, by simpa using he⟩

theorem NReachLe.mono {t t' : Nat} {s s' : σ} (h : NReachLe succs t s s') (ht : t ≤ t') :
    NReachLe succs t' s s' := by
  induction h generalizing t' with
  | refl => exact NReachLe.refl _ _
  | step hs _ ih =>
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    exact NReachLe.step hs (ih (by omega))

theorem replayN_sound {b : Nat} : ∀ (s : σ) (cs : List (Fin b)) (s' : σ),
    replayN succs s cs = some s' → NReachLe succs cs.length s s'
  | s, [], s', h => by
    simp only [replayN, Option.some.injEq] at h; subst h; exact NReachLe.refl _ _
  | s, i :: cs, s', h => by
    simp only [replayN] at h
    split at h
    · exact absurd h (by simp)
    · rename_i s1 hs1
      exact NReachLe.step (mem_of_getElem_some _ _ _ hs1) (replayN_sound s1 cs s' h)

theorem replayN_complete {b : Nat} (hb : ∀ s, (succs s).length ≤ b) {t : Nat} {s s' : σ}
    (h : NReachLe succs t s s') : ∃ cs : List (Fin b), cs.length ≤ t ∧ replayN succs s cs = some s' := by
  induction h with
  | refl t s => exact ⟨[], Nat.zero_le _, rfl⟩
  | @step t s s1 s2 hs _ ih =>
    obtain ⟨cs, hl, hr⟩ := ih
    obtain ⟨i, hi, he⟩ := getElem_some_of_mem _ _ hs
    refine ⟨⟨i, Nat.lt_of_lt_of_le hi (hb s)⟩ :: cs, by simp; omega, ?_⟩
    simp only [replayN, he]
    exact hr

/-- Choice replay for an abstract step system (the combinatorial half of the atlas
"verifier = branching"; no time bound, no bit size, no link to `NP` or `CostModel`): with at most
`b` successors per state, an accepting run of length at most
`t` exists iff some choice sequence in `Fin b` of length at most `t`, replayed deterministically,
accepts. -/
theorem choice_replay_iff_branching_reach {b : Nat} (hb : ∀ s, (succs s).length ≤ b) (acc : σ → Bool)
    (t : Nat) (s : σ) :
    (∃ s', NReachLe succs t s s' ∧ acc s' = true) ↔
      ∃ cs : List (Fin b), cs.length ≤ t ∧ replayAccepts succs acc s cs = true := by
  constructor
  · rintro ⟨s', hr, ha⟩
    obtain ⟨cs, hl, hrep⟩ := replayN_complete succs hb hr
    exact ⟨cs, hl, by simp only [replayAccepts, hrep]; exact ha⟩
  · rintro ⟨cs, hl, ha⟩
    unfold replayAccepts at ha
    split at ha
    · rename_i s' hs'
      exact ⟨s', (replayN_sound succs s cs s' hs').mono succs hl, ha⟩
    · exact absurd ha (by decide)

end Branching

/-- Countermodel: the branching bound is needed. State `0` has three successors and only the third
accepts; with choices in `Fin 2` no replay accepts. -/
theorem branching_bound_needed :
    (∃ s', NReachLe (fun s : Nat => if s = 0 then [1, 2, 3] else []) 1 0 s' ∧
        (s' == 3) = true) ∧
      ¬ ∃ cs : List (Fin 2), cs.length ≤ 1 ∧
        replayAccepts (fun s : Nat => if s = 0 then [1, 2, 3] else []) (fun s => s == 3) 0 cs
          = true := by
  refine ⟨⟨3, NReachLe.step (by simp) (NReachLe.refl 0 3), rfl⟩, ?_⟩
  rintro ⟨cs, hl, ha⟩
  match cs, hl with
  | [], _ => exact absurd ha (by decide)
  | [⟨v, hv⟩], _ =>
    match v, hv with
    | 0, _ => simp [replayAccepts, replayN] at ha
    | 1, _ => simp [replayAccepts, replayN] at ha
    | _ + 2, h => omega
  | _ :: _ :: _, hl => simp at hl

/-! ## Part 4. Step-bounded rewriting reach as an NP certificate -/

section Certificates
variable {α : Type} [DecidableEq α]

/-- Reach in at most `t` steps. -/
inductive ReachLe (R : List α → List α → Prop) : Nat → List α → List α → Prop where
  | refl (t : Nat) (w : List α) : ReachLe R t w w
  | step {t : Nat} {a b c : List α} : Step R a b → ReachLe R t b c → ReachLe R (t + 1) a c

omit [DecidableEq α] in
theorem ReachLe.mono {R : List α → List α → Prop} {t t' : Nat} {a b : List α}
    (h : ReachLe R t a b) (ht : t ≤ t') : ReachLe R t' a b := by
  induction h generalizing t' with
  | refl => exact ReachLe.refl _ _
  | step hs _ ih =>
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    exact ReachLe.step hs (ih (by omega))

omit [DecidableEq α] in
theorem ReachLe.toReach {R : List α → List α → Prop} {t : Nat} {a b : List α}
    (h : ReachLe R t a b) : Reach R a b := by
  induction h with
  | refl => exact Reach.refl _
  | step hs _ ih => exact Reach.head hs ih

omit [DecidableEq α] in
theorem ReachLe.tail {R : List α → List α → Prop} {t : Nat} {a b c : List α}
    (h : ReachLe R t a b) (hs : Step R b c) : ReachLe R (t + 1) a c := by
  induction h with
  | refl t w => exact ReachLe.step hs (ReachLe.refl t c)
  | step hs' _ ih => exact ReachLe.step hs' (ih hs)

omit [DecidableEq α] in
theorem reach_iff_exists_reachLe {R : List α → List α → Prop} {a b : List α} :
    Reach R a b ↔ ∃ t, ReachLe R t a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, ReachLe.refl 0 _⟩
    | tail _ hs ih => obtain ⟨t, ht⟩ := ih; exact ⟨t + 1, ht.tail hs⟩
  · rintro ⟨t, h⟩; exact h.toReach

/-- One certificate step `(position, rule index)`: apply rule `RL[i]` at `pos`. -/
def applyAt (RL : List (List α × List α)) (w : List α) (s : Nat × Nat) : Option (List α) :=
  match RL[s.2]? with
  | none => none
  | some (l, r) =>
    if (w.drop s.1).take l.length = l then some (w.take s.1 ++ r ++ w.drop (s.1 + l.length))
    else none

/-- Replay of a certificate. -/
def replay (RL : List (List α × List α)) : List α → List (Nat × Nat) → Option (List α)
  | w, [] => some w
  | w, s :: cs => match applyAt RL w s with
    | none => none
    | some w' => replay RL w' cs

/-- The Bool checker. -/
def check (RL : List (List α × List α)) (a b : List α) (cert : List (Nat × Nat)) : Bool :=
  match replay RL a cert with
  | some w => decide (w = b)
  | none => false

theorem check_iff (RL : List (List α × List α)) (a b : List α) (cert : List (Nat × Nat)) :
    check RL a b cert = true ↔ replay RL a cert = some b := by
  unfold check
  split
  · rename_i w hw
    rw [hw]; simp
  · rename_i hw
    rw [hw]; simp

theorem applyAt_step {RL : List (List α × List α)} {w w' : List α} {s : Nat × Nat}
    (h : applyAt RL w s = some w') :
    ∃ u v l r, (l, r) ∈ RL ∧ w = u ++ l ++ v ∧ w' = u ++ r ++ v := by
  unfold applyAt at h
  split at h
  · exact absurd h (by simp)
  · rename_i l r hlr
    split at h
    · rename_i htake
      simp only [Option.some.injEq] at h
      refine ⟨w.take s.1, w.drop (s.1 + l.length), l, r, mem_of_getElem_some _ _ _ hlr, ?_, h.symm⟩
      have e1 := List.take_append_drop s.1 w
      have e2 := List.take_append_drop l.length (w.drop s.1)
      rw [htake, List.drop_drop] at e2
      rw [List.append_assoc, e2, e1]
    · exact absurd h (by simp)

theorem applyAt_of_step {RL : List (List α × List α)} {u v l r : List α} (h : (l, r) ∈ RL) :
    ∃ i, i < RL.length ∧ applyAt RL (u ++ l ++ v) (u.length, i) = some (u ++ r ++ v) := by
  obtain ⟨i, hi, he⟩ := getElem_some_of_mem _ _ h
  refine ⟨i, hi, ?_⟩
  have d1 : (u ++ l ++ v).drop u.length = l ++ v := by
    rw [List.append_assoc]; exact List.drop_left' rfl
  have d2 : (l ++ v).take l.length = l := List.take_left' rfl
  have d3 : (u ++ l ++ v).take u.length = u := by
    rw [List.append_assoc]; exact List.take_left' rfl
  have d4 : (u ++ l ++ v).drop (u.length + l.length) = v := by
    rw [← List.drop_drop, d1]; exact List.drop_left' rfl
  simp only [applyAt, he, d1, d2, d3, d4, if_pos]

theorem replay_sound (RL : List (List α × List α)) : ∀ (a : List α) (cert : List (Nat × Nat))
    (b : List α), replay RL a cert = some b → ReachLe (inRules RL) cert.length a b
  | a, [], b, h => by
    simp only [replay, Option.some.injEq] at h; subst h; exact ReachLe.refl _ _
  | a, s :: cs, b, h => by
    simp only [replay] at h
    split at h
    · exact absurd h (by simp)
    · rename_i w' hw'
      obtain ⟨u, v, l, r, hm, h1, h2⟩ := applyAt_step hw'
      exact ReachLe.step ⟨u, v, l, r, hm, h1, h2⟩ (replay_sound RL w' cs b h)

theorem replay_complete (RL : List (List α × List α)) {t : Nat} {a b : List α}
    (h : ReachLe (inRules RL) t a b) :
    ∃ cert : List (Nat × Nat), cert.length ≤ t ∧ (∀ s ∈ cert, s.2 < RL.length) ∧
      replay RL a cert = some b := by
  induction h with
  | refl t w => exact ⟨[], Nat.zero_le _, fun _ h => absurd h List.not_mem_nil, rfl⟩
  | step hs _ ih =>
    obtain ⟨u, v, l, r, hm, rfl, rfl⟩ := hs
    obtain ⟨cert, hl, hidx, hr⟩ := ih
    obtain ⟨i, hi, ha⟩ := applyAt_of_step (u := u) (v := v) hm
    refine ⟨(u.length, i) :: cert, by simp; omega, fun s hs => ?_, ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact hi
      · exact hidx s hs
    · simp only [replay, ha]; exact hr

/-- Certificate-check part of atlas Proposition 2.1 (NP membership not stated): a certificate of length at most `t` accepted by the Bool
checker exists iff `a` reaches `b` in at most `t` steps of the finite rule list. -/
theorem cert_iff_reachLe (RL : List (List α × List α)) (t : Nat) (a b : List α) :
    (∃ cert : List (Nat × Nat), cert.length ≤ t ∧ check RL a b cert = true) ↔
      ReachLe (inRules RL) t a b := by
  constructor
  · rintro ⟨cert, hl, hc⟩
    exact (replay_sound RL a cert b ((check_iff RL a b cert).mp hc)).mono hl
  · intro h
    obtain ⟨cert, hl, _, hr⟩ := replay_complete RL h
    exact ⟨cert, hl, (check_iff RL a b cert).mpr hr⟩

omit [DecidableEq α] in
/-- One step grows the word by at most `c` when every right side has length at most `c`. -/
theorem step_length {RL : List (List α × List α)} {c : Nat} (hc : ∀ p ∈ RL, p.2.length ≤ c)
    {w w' : List α} (h : Step (inRules RL) w w') : w'.length ≤ w.length + c := by
  obtain ⟨u, v, l, r, hm, rfl, rfl⟩ := h
  have : r.length ≤ c := hc (l, r) hm
  simp only [List.length_append]
  omega

omit [DecidableEq α] in
theorem reachLe_length {RL : List (List α × List α)} {c : Nat} (hc : ∀ p ∈ RL, p.2.length ≤ c)
    {t : Nat} {a b : List α} (h : ReachLe (inRules RL) t a b) : b.length ≤ a.length + t * c := by
  induction h with
  | refl => exact Nat.le_add_right _ _
  | step hs _ ih =>
    have := step_length hc hs
    rw [Nat.succ_mul]
    omega

/-- Every intermediate word of an accepted-length certificate replay has length at most
`|a| + t·c`. -/
theorem intermediate_length (RL : List (List α × List α)) {c : Nat}
    (hc : ∀ p ∈ RL, p.2.length ≤ c) {t : Nat} (a : List α) (cert : List (Nat × Nat))
    (hl : cert.length ≤ t) (j : Nat) (w : List α) (hw : replay RL a (cert.take j) = some w) :
    w.length ≤ a.length + t * c := by
  have h1 := reachLe_length hc (replay_sound RL a _ w hw)
  have h2 : (cert.take j).length ≤ t := by rw [List.length_take]; omega
  have h3 := Nat.mul_le_mul_right c h2
  omega

/-- Countermodel: without the right-side bound the length bound fails. -/
theorem length_bound_needs_rhs_bound :
    ∃ (RL : List (List Bool × List Bool)) (a b : List Bool),
      ReachLe (inRules RL) 1 a b ∧ ¬ b.length ≤ a.length + 1 * 0 :=
  ⟨[([], [true])], [], [true], ReachLe.step ⟨[], [], [], [true], List.mem_singleton_self _,
    rfl, rfl⟩ (ReachLe.refl 0 _), by decide⟩

/-- Small certificates: the complete certificate has positions at most `|a| + t·c` and rule
indices below `|RL|`, so its size is polynomial in `|a| + t` (unary `t`) for a fixed rule list. -/
theorem replay_complete_small (RL : List (List α × List α)) {c : Nat}
    (hc : ∀ p ∈ RL, p.2.length ≤ c) {t : Nat} {a b : List α}
    (h : ReachLe (inRules RL) t a b) :
    ∃ cert : List (Nat × Nat), cert.length ≤ t ∧
      (∀ s ∈ cert, s.1 ≤ a.length + t * c ∧ s.2 < RL.length) ∧ check RL a b cert = true := by
  induction h with
  | refl t w => exact ⟨[], Nat.zero_le _, fun _ h => absurd h List.not_mem_nil,
      (check_iff RL w w []).mpr rfl⟩
  | @step t a1 a2 b2 hs _ ih =>
    have hlen := step_length hc hs
    obtain ⟨u, v, l, r, hm, rfl, rfl⟩ := hs
    obtain ⟨cert, hl, hpos, hr⟩ := ih
    obtain ⟨i, hi, ha⟩ := applyAt_of_step (u := u) (v := v) hm
    refine ⟨(u.length, i) :: cert, by simp; omega, fun s hs => ?_, ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · refine ⟨?_, hi⟩
        simp only [List.length_append]
        omega
      · obtain ⟨h1, h2⟩ := hpos s hs
        refine ⟨?_, h2⟩
        rw [Nat.succ_mul]
        omega
    · rw [check_iff] at hr ⊢
      simp only [replay, ha]; exact hr

/-- Declared work of one certificate step: scan the word, read the rule sides, and walk the rule
list for the index; a failed lookup costs the walk only. -/
def stepWork (RL : List (List α × List α)) (w : List α) (s : Nat × Nat) : Nat :=
  match RL[s.2]? with
  | none => RL.length + 1
  | some (l, r) => w.length + l.length + r.length + RL.length + 1

/-- Declared work of a replay. -/
def replayWork (RL : List (List α × List α)) : List α → List (Nat × Nat) → Nat
  | _, [] => 0
  | w, s :: cs => stepWork RL w s + match applyAt RL w s with
    | none => 0
    | some w' => replayWork RL w' cs

/-- Declared work of the checker: replay plus the final comparison. -/
def checkWork (RL : List (List α × List α)) (a b : List α) (cert : List (Nat × Nat)) : Nat :=
  replayWork RL a cert + match replay RL a cert with
    | some w => w.length + b.length + 1
    | none => 1

omit [DecidableEq α] in
theorem stepWork_le {RL : List (List α × List α)} {c L : Nat}
    (hc : ∀ p ∈ RL, p.2.length ≤ c) (hL : ∀ p ∈ RL, p.1.length ≤ L) (w : List α) (s : Nat × Nat) :
    stepWork RL w s ≤ w.length + (L + c + RL.length + 1) := by
  unfold stepWork
  split
  · omega
  · rename_i l r hlr
    have hm := mem_of_getElem_some _ _ _ hlr
    have := hc _ hm
    have := hL _ hm
    simp only at *
    omega

theorem replayWork_le {RL : List (List α × List α)} {c L : Nat}
    (hc : ∀ p ∈ RL, p.2.length ≤ c) (hL : ∀ p ∈ RL, p.1.length ≤ L) :
    ∀ (w : List α) (cs : List (Nat × Nat)),
      replayWork RL w cs ≤ cs.length * (w.length + cs.length * c + (L + c + RL.length + 1))
  | w, [] => by simp [replayWork]
  | w, s :: cs => by
    have hs := stepWork_le hc hL w s
    simp only [replayWork, List.length_cons]
    split
    · rw [Nat.succ_mul]
      have : w.length + (L + c + RL.length + 1) ≤
          w.length + (cs.length + 1) * c + (L + c + RL.length + 1) := by omega
      omega
    · rename_i w' hw'
      obtain ⟨u, v, l, r, hm, h1, h2⟩ := applyAt_step hw'
      have hlen := step_length hc ⟨u, v, l, r, hm, h1, h2⟩
      have ih := replayWork_le hc hL w' cs
      have hmono : cs.length * (w'.length + cs.length * c + (L + c + RL.length + 1)) ≤
          cs.length * (w.length + (cs.length + 1) * c + (L + c + RL.length + 1)) := by
        apply Nat.mul_le_mul_left
        rw [Nat.succ_mul]
        omega
      rw [Nat.succ_mul]
      have : w.length + (L + c + RL.length + 1) ≤
          w.length + (cs.length + 1) * c + (L + c + RL.length + 1) := by omega
      omega

/-- Checker work, explicit form: with `K = L + c + |RL| + 1` (`L`, `c` bound the left and right
sides), checking a certificate of at most `t` steps costs at most
`t·(|a| + t·c + K) + |a| + t·c + |b| + 1` in the declared measure. -/
theorem checkWork_bound (RL : List (List α × List α)) {c L : Nat}
    (hc : ∀ p ∈ RL, p.2.length ≤ c) (hL : ∀ p ∈ RL, p.1.length ≤ L) {t : Nat}
    (a b : List α) (cert : List (Nat × Nat)) (hl : cert.length ≤ t) :
    checkWork RL a b cert ≤
      t * (a.length + t * c + (L + c + RL.length + 1)) + (a.length + t * c + b.length + 1) := by
  have h1 := replayWork_le hc hL a cert
  have hm1 : cert.length * c ≤ t * c := Nat.mul_le_mul_right c hl
  have h2 : cert.length * (a.length + cert.length * c + (L + c + RL.length + 1)) ≤
      t * (a.length + t * c + (L + c + RL.length + 1)) :=
    Nat.mul_le_mul hl (by omega)
  unfold checkWork
  split
  · rename_i w hw
    have := reachLe_length hc (replay_sound RL a cert w hw)
    show replayWork RL a cert + (w.length + b.length + 1) ≤ _
    omega
  · omega

/-- Checker work is quadratic in `N = |a| + |b| + t + 1` for a fixed rule list. -/
theorem checkWork_poly (RL : List (List α × List α)) {c L : Nat}
    (hc : ∀ p ∈ RL, p.2.length ≤ c) (hL : ∀ p ∈ RL, p.1.length ≤ L) {t : Nat}
    (a b : List α) (cert : List (Nat × Nat)) (hl : cert.length ≤ t) :
    checkWork RL a b cert ≤
      (L + 3 * c + RL.length + 3) * ((a.length + b.length + t + 1) ^ 2) := by
  have hb := checkWork_bound RL hc hL a b cert hl
  generalize hN : a.length + b.length + t + 1 = N
  generalize hK : L + c + RL.length + 1 = K at hb
  have hta : t ≤ N := by omega
  have h1 : t * (a.length + t * c + K) ≤ N * (N + N * c + K) :=
    Nat.mul_le_mul hta (Nat.add_le_add_right (Nat.add_le_add (by omega)
      (Nat.mul_le_mul_right c hta)) K)
  have h2 : t * c ≤ N * c := Nat.mul_le_mul_right c hta
  have hN1 : 1 ≤ N := by omega
  have hK' : K ≤ N * K := by
    have := Nat.mul_le_mul_right K hN1; rw [Nat.one_mul] at this; exact this
  have hc' : c ≤ N * c := by
    have := Nat.mul_le_mul_right c hN1; rw [Nat.one_mul] at this; exact this
  have e1 : N * (N + N * c + K) = N * N + N * c * N + N * K := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm N (N * c)]
  have e2 : (L + 3 * c + RL.length + 3) * N ^ 2 = (K + 2 * c + 2) * (N * N) := by
    rw [Nat.pow_two]; congr 1; omega
  have f1 : K * (N * N) = N * K * N := by rw [Nat.mul_comm K, Nat.mul_right_comm N N K]
  have f2 : 2 * c * (N * N) = 2 * (N * c * N) := by
    rw [Nat.mul_assoc 2 c, ← Nat.mul_assoc c N N, Nat.mul_comm c N]
  have e3 : (K + 2 * c + 2) * (N * N) = N * K * N + 2 * (N * c * N) + 2 * (N * N) := by
    rw [Nat.add_mul, Nat.add_mul, f1, f2]
  have hKN : N * K ≤ N * K * N := by
    have := Nat.mul_le_mul_left (N * K) hN1; rw [Nat.mul_one] at this; exact this
  have hcN : N * c ≤ N * c * N := by
    have := Nat.mul_le_mul_left (N * c) hN1; rw [Nat.mul_one] at this; exact this
  have hNN : N ≤ N * N := by
    have := Nat.mul_le_mul_left N hN1; rw [Nat.mul_one] at this; exact this
  rw [e2, e3]
  omega

end Certificates

end OmegaCodex.Computation.PolyTimeClasses
