import WitnessedDifference.CfNegativeMassFixtures
import WitnessedDifference.ContextParityCertificates
import WitnessedDifference.ObserverDescent
import WitnessedDifference.SignedGraphBalance
import WitnessedDifference.PauliStrings

/-!
# Contextuality beyond CHSH: Fine converse, noncontextual fraction, descent, parity and
divisibility obstructions

Sources (read-only; reconstructed from the stated claims, no proof text copied):
- TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
  `code/rust/src/finite_probability/bell_separator_extension.rs` (Frechet caps, separator
  intervals, split triples, conditional glue), `bell_joint_extension.rs`, `cech_f2.rs`,
  `cabello_obstruction.rs` (degree and gcd test);
  `code/rust/src/sheaf_theory/empirical_presheaf/model.rs` (noncontextual fraction,
  supported global assignments) and `lp.rs`;
  `code/python/src/qm/bell_separator_extension.py`;
  `code/python/src/majorana/test_mermin_peres_observer.py`;
  `dag/derivations/35_foc035_observer_presheaf/tfq_2501` (pushforward functor), `tfq_2502`
  (parity holonomy), `tfq_2503` (NCF 1 iff a global section), `tfq_2504` (strong
  contextuality iff NCF 0), `tfq_2505` (noisy PR box), `tfq_2506` (maximal-cover descent),
  `tfq_2507` (arc-cover witness), `tfq_2508` (sub-cover non-gluing is not contextuality),
  `tfq_2510` (zero cocycle blind), `tfq_2511` (parity cycles), `tfq_2517` (underdetermination
  rows K and Adm).
- PFP at revision `8050c66900899771766f33e8f5fdd200b7dd9120`:
  `code/rust/core_quantum_physics/src/pauli_context_table.rs` (Mermin's table),
  `finite_bell_extension.rs`, `contextuality_obstruction.rs`,
  `code/rust/core_finite_probability/src/joint_table.rs` (Frechet bounds).

Layer: structural obstruction, with formal distinctions (NCF readings, sub-cover non-gluing
versus contextuality). It is not an LP solver, not a Bell experiment, not an operational
specification and not a performed witnessing.

Content.
- Pushforward of finite measures (`push`, `push_id`, `push_comp`, `mass_push`,
  `weightAt_push`): functoriality of image measures with Nat weights.
- `frechet_bounds`: a nonnegative table with given row and column sums `pa`, `pb` and total
  `D` has every cell between `max 0 (pa i + pb j - D)` and `min (pa i) (pb j)` (attainment is
  not carried).
- A general finite scenario (`Scenario`: 0/1 incidence of global assignments on cells, every
  assignment meets one cell per context, contexts of equal mass). The noncontextual fraction
  is read as a packing: weights `b >= 0` on assignments with `M b <= e` (`Feasible`).
  `ncf_one_iff_global_section`: a feasible packing of full mass exists iff a global section
  (`M b = e`) exists. `support_iff_positive_packing` and `strong_iff_ncf_zero`: the model is
  strongly contextual (no assignment is supported) iff every feasible packing is zero.
  Bound: task = pack global assignments under the model, comparison class = nonnegative
  rational packings (cleared to Int at a scale), cost measure = total packed mass; the
  optimum value is certified by `packing_weak_duality` with a dual cover
  (`bell_packing_optimum_of_certificate`).
- `maximal_cover_descent`, `global_support_iff_glued`: on the maximal cover, a compatible
  family of supported local sections glues to a unique supported global section, a corollary
  of `ObserverDescent.glued_report_unique`. `arc_cover_counts`: on the two-arc sub-cover of
  the stated model there are 4 matching families, 2 glue and 2 have no gluing, while
  `arc_model_global_support` and `arc_model_global_section` show the model has a global
  section, and `arc_support_eq_model_support` ties the supports used by the count to the
  positive cells of `arcModel`; so non-gluing on a sub-cover is not contextuality.
- `joint_measure_iff_even_holonomy`, `no_joint_measure_of_odd_holonomy`: a parity cycle has a
  supported global assignment iff its holonomy (xor of the edge parities) is even.
- `divisor_context_obstruction`, `gcd_context_obstruction`: if every variable lies in a
  multiple of `d` contexts (or `d` is the gcd of the degrees) and the number of
  exactly-one contexts is not a multiple of `d`, no 0/1 valuation meets every context
  exactly once; fixtures `triangle_gcd_obstruction`, `triples_gcd_obstruction`,
  `even_gcd_control`, `gcd_test_incomplete` (the test is one-sided).
- Mermin square on `PauliStrings`: `mermin_hermitian_involutions`,
  `mermin_context_commute`, `mermin_signs` (products +I five times and -I once),
  `mermin_operator_no_assignment` via `ContextParityCertificates.mermin_peres_no_assignment`.
- The Bell scenario (cells `4 j + 2 a + b`, context `j = 2 x + y`): `bell_scenario`,
  `IsPairData` (nonnegative, normalised, no-signalling Int data at scale `D`), the eight
  CHSH facets (`facet`, `FacetsHold`; `facetMasks_odd_parity`: the masks are the sign
  patterns with an odd number of minus signs), and `fine_converse`: for pair data at scale `D`, a
  nonnegative Int joint law at a positive scale `K` projecting to `K` times the data exists
  iff all eight facets are at most `2 D`. The construction (`separator_iff_facets`,
  `glue`, `Kscale`, `glue_extends`) is division-free: the separator `sep` is chosen in the
  intersection of the two setting intervals, the triples `T` split each setting, and the
  conditional glue is multiplied through by the product `Kscale` of the nonzero separator
  marginals. `facets_of_jointExt` carries the easy direction. `violation_of_disjoint` names
  a violated facet when the intervals are disjoint.
- Fixtures: PR box (`pr_strongly_contextual`, `pr_ncf_zero`, `pr_acyclic_subcover_section`,
  `pr_variants_no_joint`, `zero_cocycle_blind`: the PR box is no-signalling, so its
  coboundary vanishes, yet it has no supported assignment); the isotropic box at visibility
  3/5 (`iso35_full_support_no_joint`: full support, facet 48 > 40); noisy PR boxes
  (`noisyQuarter_packing_optimum`: NCF 1/2 at scale 16; `noisyHalf_packing_optimum`: NCF 1
  with a global section; `noisy_ncf_readings`); `uniform_nonunique_extension`.

Admissions: `S0_lean_core_host`; the chosen carriers (assignments and cells are `Nat`
indices, weights are `Int` or `Nat`, measures are lists of (value, weight)); rational data
enter only by clearing denominators to `Int` at a positive scale; the reading of the
noncontextual fraction as the packing value (the maximum is certified by a dual, not
computed); `DecidableEq` on `Nat` and `Bool`; the Pauli-string carrier of
`WitnessedDifference.PauliStrings` with its phase convention.

Restated: (1) the legacy separator construction divides by the separator marginals; here the
glue is multiplied through by their product, so the joint law lives at scale `K D`.
(2) The legacy checks the empty-interval direction at run time; both directions of the Fine
converse are carried. (3) Strong contextuality iff NCF 0 needs no minimum over supports: a
supported assignment gives a positive packing by scaling its indicator by a count.
(4) The gcd test is carried for exactly-one contexts; `gcd_test_incomplete` shows that gcd 1
does not give a valuation. (5) NCF values are over rational points only.

Left out: Frechet attainment; real-valued versions; the norm and Term rows of the
underdetermination table (only the K and Adm rows); general Ax <= b certificate generation;
an LP optimiser; Cech H^1 (the companion check reports the cokernel of delta0 only). The
L1-hull and packing receipts, the coboundary identities, the 56-case parity-cycle census, the
F2 decision on Mermin-Peres and Cabello, and the Farkas replay at visibility 3/5 are exact
Python checks in `scripts/check_contextuality_beyond_chsh.py`, not Lean theorems.
-/


set_option linter.unusedSimpArgs false

namespace WitnessedDifference.ContextualityBeyondChsh

open WitnessedDifference.CfNegativeMassFixtures (sumL sumL_le sumL_eq sumL_mul sumL_swap fn
  packing_weak_duality)

/-! ### Pushforward of finite measures -/

/-- A finitely supported measure with natural-number weights: a list of (value, weight). -/
abbrev Meas (A : Type) := List (A × Nat)

/-- Pushforward along `f`: each value is mapped by `f` and keeps its weight. -/
def push {A B : Type} (f : A → B) (p : Meas A) : Meas B := p.map (fun e => (f e.1, e.2))

/-- Total weight. -/
def mass {A : Type} : Meas A → Nat
  | [] => 0
  | e :: t => e.2 + mass t

/-- Weight of the entries with value `b`. -/
def weightAt {B : Type} [DecidableEq B] (p : Meas B) (b : B) : Nat :=
  mass (p.filter (fun e => decide (e.1 = b)))

theorem push_id {A : Type} (p : Meas A) : push (fun a => a) p = p := by
  induction p with
  | nil => rfl
  | cons e t ih =>
    show (e.1, e.2) :: push (fun a => a) t = e :: t
    rw [ih]

theorem push_comp {A B C : Type} (f : A → B) (g : B → C) (p : Meas A) :
    push (fun a => g (f a)) p = push g (push f p) := by
  induction p with
  | nil => rfl
  | cons e t ih =>
    show (g (f e.1), e.2) :: push (fun a => g (f a)) t = (g (f e.1), e.2) :: push g (push f t)
    rw [ih]

theorem mass_push {A B : Type} (f : A → B) (p : Meas A) : mass (push f p) = mass p := by
  induction p with
  | nil => rfl
  | cons e t ih =>
    show e.2 + mass (push f t) = e.2 + mass t
    rw [ih]

theorem weightAt_push {A B : Type} [DecidableEq B] (f : A → B) (p : Meas A) (b : B) :
    weightAt (push f p) b = mass (p.filter (fun e => decide (f e.1 = b))) := by
  induction p with
  | nil => rfl
  | cons e t ih =>
    unfold weightAt at ih ⊢
    by_cases h : f e.1 = b
    · rw [show push f (e :: t) = (f e.1, e.2) :: push f t from rfl, List.filter_cons_of_pos
        (by simp only [h, decide_true]), List.filter_cons_of_pos (by simp only [h, decide_true])]
      show e.2 + mass _ = e.2 + mass _
      rw [ih]
    · rw [show push f (e :: t) = (f e.1, e.2) :: push f t from rfl, List.filter_cons_of_neg
        (by simp only [h, decide_false, Bool.false_eq_true, not_false_eq_true]),
        List.filter_cons_of_neg (by simp only [h, decide_false, Bool.false_eq_true,
          not_false_eq_true])]
      exact ih

/-- Two restriction maps that agree after a further restriction to the overlap give the same
overlap marginal of every measure on global values. -/
theorem matching_on_overlap {G AC AC' AW : Type} (rC : G → AC) (rC' : G → AC')
    (ρ : AC → AW) (ρ' : AC' → AW) (h : ∀ g, ρ (rC g) = ρ' (rC' g)) (q : Meas G) :
    push ρ (push rC q) = push ρ' (push rC' q) := by
  induction q with
  | nil => rfl
  | cons e t ih =>
    show (ρ (rC e.1), e.2) :: push ρ (push rC t) = (ρ' (rC' e.1), e.2) :: push ρ' (push rC' t)
    rw [h e.1, ih]

theorem zero_weight_entries {B : Type} [DecidableEq B] (p : Meas B) (b : B)
    (h : weightAt p b = 0) : ∀ e, e ∈ p → e.1 = b → e.2 = 0 := by
  induction p with
  | nil => intro e he; cases he
  | cons x t ih =>
    intro e he hb
    unfold weightAt at h ih
    by_cases hx : x.1 = b
    · rw [List.filter_cons_of_pos (by simp only [hx, decide_true])] at h
      have h' : x.2 + mass (t.filter (fun e => decide (e.1 = b))) = 0 := h
      rcases List.mem_cons.mp he with rfl | het
      · omega
      · exact ih (by omega) e het hb
    · rw [List.filter_cons_of_neg (by simp only [hx, decide_false, Bool.false_eq_true,
        not_false_eq_true])] at h
      rcases List.mem_cons.mp he with rfl | het
      · exact absurd hb hx
      · exact ih h e het hb

theorem exists_pos_entry {A : Type} (q : Meas A) (h : 0 < mass q) : ∃ e, e ∈ q ∧ 0 < e.2 := by
  induction q with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons x t ih =>
    by_cases hx : 0 < x.2
    · exact ⟨x, List.mem_cons_self, hx⟩
    · have h' : 0 < x.2 + mass t := h
      obtain ⟨e, he, hp⟩ := ih (by omega)
      exact ⟨e, List.mem_cons_of_mem _ he, hp⟩

/-! ### Frechet-Hoeffding cell bounds -/

theorem sumL_zero (l : List Nat) : sumL (fun _ => (0 : Int)) l = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => show 0 + _ = 0; rw [ih]; rfl

theorem sumL_nonneg (f : Nat → Int) (l : List Nat) (hf : ∀ a, a ∈ l → 0 ≤ f a) :
    0 ≤ sumL f l := by
  have := sumL_le (fun _ => 0) f l hf
  rw [sumL_zero] at this
  exact this

theorem single_le_sumL (f : Nat → Int) (l : List Nat) (hf : ∀ a, a ∈ l → 0 ≤ f a) {x : Nat}
    (hx : x ∈ l) : f x ≤ sumL f l := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    show f x ≤ f a + sumL f l
    have hl : 0 ≤ sumL f l := sumL_nonneg f l (fun b hb => hf b (List.mem_cons_of_mem a hb))
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have := ih (fun b hb => hf b (List.mem_cons_of_mem a hb)) hx'
      have := hf a List.mem_cons_self
      omega

theorem sumL_sub (f g : Nat → Int) (l : List Nat) :
    sumL (fun a => f a - g a) l = sumL f l - sumL g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a - g a + sumL (fun a => f a - g a) l = f a + sumL f l - (g a + sumL g l)
    rw [ih]
    omega

/-- Frechet-Hoeffding bounds: every Int-scaled coupling `w` of `pa` (on `n` points) and `pb`
(on `m` points), with total mass `D`, satisfies
`max 0 (pa i + pb j - D) <= w i j <= min (pa i) (pb j)` on every cell. -/
theorem frechet_bounds (n m : Nat) (w : Nat → Nat → Int) (pa pb : Nat → Int) (D : Int)
    (hw : ∀ i, i < n → ∀ j, j < m → 0 ≤ w i j)
    (hrow : ∀ i, i < n → sumL (fun j => w i j) (List.range m) = pa i)
    (hcol : ∀ j, j < m → sumL (fun i => w i j) (List.range n) = pb j)
    (hD : sumL pa (List.range n) = D) (i j : Nat) (hi : i < n) (hj : j < m) :
    max 0 (pa i + pb j - D) ≤ w i j ∧ w i j ≤ min (pa i) (pb j) := by
  have hwi : w i j ≤ pa i := by
    rw [← hrow i hi]
    exact single_le_sumL (fun j => w i j) _ (fun b hb => hw i hi b (List.mem_range.mp hb))
      (List.mem_range.mpr hj)
  have hwj : w i j ≤ pb j := by
    rw [← hcol j hj]
    exact single_le_sumL (fun i => w i j) _ (fun a ha => hw a (List.mem_range.mp ha) j hj)
      (List.mem_range.mpr hi)
  have hlow : pa i + pb j - D ≤ w i j := by
    have hf : ∀ a, a ∈ List.range n → 0 ≤ pa a - w a j := by
      intro a ha
      have ha' := List.mem_range.mp ha
      rw [← hrow a ha']
      have := single_le_sumL (fun j => w a j) _ (fun b hb => hw a ha' b (List.mem_range.mp hb))
        (List.mem_range.mpr hj)
      omega
    have h1 := single_le_sumL (fun a => pa a - w a j) _ hf (List.mem_range.mpr hi)
    rw [sumL_sub, hD, hcol j hj] at h1
    exact (by omega)
  have h0 := hw i hi j hj
  exact ⟨by omega, by omega⟩

/-! ### Noncontextual fraction over a general finite scenario -/

/-- Packing feasibility at scale `k`: nonnegative weights on global assignments `gs` whose
weight on the assignments restricting to each cell is at most `k` times the cell value. -/
def Feasible (cells gs : List Nat) (inc : Nat → Nat → Int) (e : Nat → Int) (k : Int)
    (b : Nat → Int) : Prop :=
  (∀ g, g ∈ gs → 0 ≤ b g) ∧ ∀ c, c ∈ cells → sumL (fun g => b g * inc c g) gs ≤ k * e c

/-- A global section at scale `k`: nonnegative weights with the empirical model as marginals. -/
def GlobalSection (cells gs : List Nat) (inc : Nat → Nat → Int) (e : Nat → Int) (k : Int)
    (b : Nat → Int) : Prop :=
  (∀ g, g ∈ gs → 0 ≤ b g) ∧ ∀ c, c ∈ cells → sumL (fun g => b g * inc c g) gs = k * e c

/-- The scenario: contexts partition the cells, every global assignment meets exactly one cell
of every context, and the model has mass `D` in every context. -/
structure Scenario (cells gs : List Nat) (ctxs : List (List Nat)) (inc : Nat → Nat → Int)
    (e : Nat → Int) (D : Int) : Prop where
  inc01 : ∀ c g, inc c g = 0 ∨ inc c g = 1
  nonneg : ∀ c, c ∈ cells → 0 ≤ e c
  ctx_cells : ∀ C, C ∈ ctxs → ∀ c, c ∈ C → c ∈ cells
  cells_ctx : ∀ c, c ∈ cells → ∃ C, C ∈ ctxs ∧ c ∈ C
  one_cell : ∀ C, C ∈ ctxs → ∀ g, g ∈ gs → sumL (fun c => inc c g) C = 1
  mass_ctx : ∀ C, C ∈ ctxs → sumL e C = D

theorem ctx_total (gs : List Nat) (inc : Nat → Nat → Int) (b : Nat → Int) (C : List Nat)
    (h1 : ∀ g, g ∈ gs → sumL (fun c => inc c g) C = 1) :
    sumL (fun c => sumL (fun g => b g * inc c g) gs) C = sumL b gs := by
  rw [← sumL_swap (fun c g => b g * inc c g) C gs]
  apply sumL_eq
  intro g hg
  rw [sumL_mul (b g) (fun c => inc c g) C, h1 g hg, Int.mul_one]

/-- `NCF <= 1`: every feasible packing at scale `k` has total at most `k D`. -/
theorem packing_le_mass {cells gs ctxs inc e D} (S : Scenario cells gs ctxs inc e D)
    {C : List Nat} (hC : C ∈ ctxs) (k : Int) (b : Nat → Int)
    (hb : Feasible cells gs inc e k b) : sumL b gs ≤ k * D := by
  rw [← ctx_total gs inc b C (S.one_cell C hC), ← S.mass_ctx C hC, ← sumL_mul]
  exact sumL_le _ _ C (fun c hc => hb.2 c (S.ctx_cells C hC c hc))

theorem eq_of_le_of_sumL_eq (f g : Nat → Int) (l : List Nat) (h : ∀ a, a ∈ l → f a ≤ g a)
    (hs : sumL f l = sumL g l) : ∀ a, a ∈ l → f a = g a := by
  induction l with
  | nil => intro a ha; cases ha
  | cons x l ih =>
    have h1 := h x List.mem_cons_self
    have h2 := sumL_le f g l (fun a ha => h a (List.mem_cons_of_mem x ha))
    have hs' : f x + sumL f l = g x + sumL g l := hs
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · omega
    · exact ih (fun b hb => h b (List.mem_cons_of_mem x hb)) (by omega) a ha'

/-- Proposition B3(1): the noncontextual fraction is 1 (a feasible packing of total `k D` at
some positive scale) exactly when a global section exists (at some positive scale). A global
section at scale `k` is the same datum as `e` in the convex hull of the deterministic models,
with weights `b g / (k D)`. -/
theorem ncf_one_iff_global_section {cells gs ctxs inc e D} (S : Scenario cells gs ctxs inc e D)
    {C0 : List Nat} (hC0 : C0 ∈ ctxs) :
    (∃ k, 0 < k ∧ ∃ b, Feasible cells gs inc e k b ∧ sumL b gs = k * D) ↔
      ∃ k, 0 < k ∧ ∃ b, GlobalSection cells gs inc e k b := by
  constructor
  · rintro ⟨k, hk, b, hb, hs⟩
    refine ⟨k, hk, b, hb.1, ?_⟩
    intro c hc
    obtain ⟨C, hC, hcC⟩ := S.cells_ctx c hc
    have hsum : sumL (fun c => sumL (fun g => b g * inc c g) gs) C = sumL (fun c => k * e c) C := by
      rw [ctx_total gs inc b C (S.one_cell C hC), sumL_mul, S.mass_ctx C hC, hs]
    exact eq_of_le_of_sumL_eq _ _ C (fun c' hc' => hb.2 c' (S.ctx_cells C hC c' hc')) hsum c hcC
  · rintro ⟨k, hk, b, hb⟩
    refine ⟨k, hk, b, ⟨hb.1, fun c hc => Int.le_of_eq (hb.2 c hc)⟩, ?_⟩
    rw [← ctx_total gs inc b C0 (S.one_cell C0 hC0), ← S.mass_ctx C0 hC0, ← sumL_mul]
    exact sumL_eq _ _ C0 (fun c hc => hb.2 c (S.ctx_cells C0 hC0 c hc))

/-- `g` is in the global support `G(e)`: every cell it restricts to has positive weight. -/
def Supported (cells : List Nat) (inc : Nat → Nat → Int) (e : Nat → Int) (g : Nat) : Prop :=
  ∀ c, c ∈ cells → inc c g ≠ 0 → 0 < e c

theorem exists_pos_of_sumL_pos (f : Nat → Int) (l : List Nat) (h : 0 < sumL f l) :
    ∃ a, a ∈ l ∧ 0 < f a := by
  induction l with
  | nil => exact absurd h (Int.lt_irrefl 0)
  | cons x l ih =>
    by_cases hx : 0 < f x
    · exact ⟨x, List.mem_cons_self, hx⟩
    · have h' : 0 < f x + sumL f l := h
      obtain ⟨a, ha, hp⟩ := ih (by omega)
      exact ⟨a, List.mem_cons_of_mem x ha, hp⟩

/-- Indicator count of `g` in `gs`. -/
def cnt (gs : List Nat) (g : Nat) : Int := sumL (fun g' => if g' = g then 1 else 0) gs

theorem cnt_pos (gs : List Nat) (g : Nat) (hg : g ∈ gs) : 1 ≤ cnt gs g := by
  have := single_le_sumL (fun g' => if g' = g then (1 : Int) else 0) gs
    (fun a _ => by by_cases h : a = g <;> simp only [h, ↓reduceIte] <;> decide) hg
  simp only [↓reduceIte] at this
  exact this

/-- Proposition B3(3), first form: `G(e)` is nonempty exactly when some feasible packing at a
positive scale has positive total. -/
theorem support_iff_positive_packing {cells gs ctxs inc e D}
    (S : Scenario cells gs ctxs inc e D) :
    (∃ g, g ∈ gs ∧ Supported cells inc e g) ↔
      ∃ k, 0 < k ∧ ∃ b, Feasible cells gs inc e k b ∧ 0 < sumL b gs := by
  constructor
  · rintro ⟨g, hg, hsup⟩
    have hc := cnt_pos gs g hg
    refine ⟨cnt gs g, by omega, fun g' => if g' = g then 1 else 0, ⟨?_, ?_⟩, by
      have := single_le_sumL (fun g' => if g' = g then (1 : Int) else 0) gs
        (fun a _ => by by_cases h : a = g <;> simp only [h, ↓reduceIte] <;> decide) hg
      simp only [↓reduceIte] at this
      omega⟩
    · intro a _
      by_cases h : a = g <;> simp only [h, ↓reduceIte] <;> decide
    · intro c hcell
      have hsum : sumL (fun g' => (if g' = g then (1 : Int) else 0) * inc c g') gs =
          inc c g * cnt gs g := by
        rw [cnt, ← sumL_mul]
        apply sumL_eq
        intro a _
        by_cases h : a = g
        · subst h; simp only [↓reduceIte, Int.one_mul, Int.mul_one]
        · simp only [h, ↓reduceIte, Int.zero_mul, Int.mul_zero]
      rw [hsum]
      have he := S.nonneg c hcell
      rcases S.inc01 c g with h0 | h1
      · rw [h0, Int.zero_mul]
        exact Int.mul_nonneg (by omega) he
      · have hpos := hsup c hcell (by omega)
        rw [h1, Int.one_mul]
        have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ e c by omega)
          (show 0 ≤ cnt gs g by omega)
        omega
  · rintro ⟨k, hk, b, hb, hpos⟩
    obtain ⟨g, hg, hbg⟩ := exists_pos_of_sumL_pos b gs hpos
    refine ⟨g, hg, fun c hc hinc => ?_⟩
    have h1 : inc c g = 1 := by
      rcases S.inc01 c g with h | h
      · exact absurd h hinc
      · exact h
    have hle := single_le_sumL (fun g' => b g' * inc c g') gs (fun a ha => by
      have := hb.1 a ha
      rcases S.inc01 c a with h | h
      · rw [h, Int.mul_zero]; exact Int.le_refl 0
      · rw [h, Int.mul_one]; exact this) hg
    simp only [h1, Int.mul_one] at hle
    have := hb.2 c hc
    have hke : 0 < k * e c := by omega
    rcases Int.lt_or_le 0 (e c) with h | h
    · exact h
    · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hk)
      omega

/-- Proposition B3(3): `e` is strongly contextual (`G(e)` empty) exactly when its noncontextual
fraction is 0 (every feasible packing at every positive scale has total 0). -/
theorem strong_iff_ncf_zero {cells gs ctxs inc e D} (S : Scenario cells gs ctxs inc e D) :
    (¬ ∃ g, g ∈ gs ∧ Supported cells inc e g) ↔
      ∀ k, 0 < k → ∀ b, Feasible cells gs inc e k b → sumL b gs = 0 := by
  rw [support_iff_positive_packing S]
  constructor
  · intro h k hk b hb
    have hnn : 0 ≤ sumL b gs := sumL_nonneg b gs hb.1
    rcases Int.lt_or_le 0 (sumL b gs) with hp | hp
    · exact absurd ⟨k, hk, b, hb, hp⟩ h
    · omega
  · rintro h ⟨k, hk, b, hb, hp⟩
    have := h k hk b hb
    omega

/-! ### Maximal-cover descent -/

open WitnessedDifference.ObserverDescent (Compatible Restricts UnionReport union_restricts
  glued_report_unique)

/-- `supp i s` reads only the values of `s` on the members of context `i`. -/
def LocalSupport {Point Context Value : Type} (member : Context → Point → Prop)
    (supp : Context → (Point → Value) → Prop) : Prop :=
  ∀ i s t, (∀ x, member i x → s x = t x) → (supp i s ↔ supp i t)

/-- Proposition B4(1): over a cover by contexts that covers every measurement, every
compatible family of locally supported sections glues to exactly one global assignment, and that
assignment is supported in every context (it lies in `G(e)`). -/
theorem maximal_cover_descent {Point Context Value : Type} (member : Context → Point → Prop)
    (owner : Point → Context) (covers : ∀ x, member (owner x) x)
    (supp : Context → (Point → Value) → Prop) (hloc : LocalSupport member supp)
    (sections : Context → Point → Value) (hcomp : Compatible member sections)
    (hsupp : ∀ i, supp i (sections i)) :
    ∃ g, (∀ i, supp i g) ∧ Restricts member sections g ∧
      ∀ h, Restricts member sections h → h = g := by
  have hr := union_restricts member owner sections covers hcomp
  refine ⟨UnionReport owner sections, fun i => ?_, hr, fun h hh =>
    glued_report_unique member owner sections covers h _ hh hr⟩
  exact (hloc i _ (sections i) (fun x hx => hr i x hx)).2 (hsupp i)

/-- `S(M) = G(e)`: a global assignment is in the global support exactly when it is the gluing of
a compatible family of supported local sections. -/
theorem global_support_iff_glued {Point Context Value : Type} (member : Context → Point → Prop)
    (supp : Context → (Point → Value) → Prop) (hloc : LocalSupport member supp)
    (g : Point → Value) :
    (∀ i, supp i g) ↔ ∃ sections : Context → Point → Value, Compatible member sections ∧
      (∀ i, supp i (sections i)) ∧ Restricts member sections g := by
  constructor
  · intro hg
    exact ⟨fun _ => g, fun _ _ _ _ _ => rfl, hg, fun _ _ _ => rfl⟩
  · rintro ⟨sections, _, hs, hr⟩ i
    exact (hloc i g (sections i) (fun x hx => hr i x hx)).2 (hs i)

/-! ### Arc cover: matching families that do not glue, for a noncontextual model -/

/-- Global assignment `(a0, a1, b0, b1)` of the Bell scenario. -/
abbrev Quad := Bool × Bool × Bool × Bool

/-- Restriction of a global assignment to the context `(A_x, B_y)`. -/
def restrictQ (x y : Bool) (g : Quad) : Bool × Bool :=
  (if x then g.2.1 else g.1, if y then g.2.2.2 else g.2.2.1)

/-- The two global assignments of the model `e = (1/2)(delta_g1 + delta_g2)`. -/
def arcG1 : Quad := (false, false, false, false)
def arcG2 : Quad := (true, false, false, true)

/-- Support of `e` in context `(A_x, B_y)`. -/
def arcSupp (x y : Bool) (w : Bool × Bool) : Bool :=
  decide (w = restrictQ x y arcG1) || decide (w = restrictQ x y arcG2)

def bools3 : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => (a, b, c)

def quads : List Quad :=
  [false, true].flatMap fun a => bools3.map fun t => (a, t)

/-- `S(U1)` on `U1 = {A0, A1, B0}` (contexts `A0B0`, `A1B0`); entries `(a0, a1, b0)`. -/
def arcS1 : List (Bool × Bool × Bool) :=
  bools3.filter fun t => arcSupp false false (t.1, t.2.2) && arcSupp true false (t.2.1, t.2.2)

/-- `S(U2)` on `U2 = {A1, B0, B1}` (contexts `A1B0`, `A1B1`); entries `(a1, b0, b1)`. -/
def arcS2 : List (Bool × Bool × Bool) :=
  bools3.filter fun t => arcSupp true false (t.1, t.2.1) && arcSupp true true (t.1, t.2.2)

/-- Matching families: sections on `U1` and `U2` that agree on the overlap `{A1, B0}`. -/
def arcFamilies : List ((Bool × Bool × Bool) × (Bool × Bool × Bool)) :=
  (arcS1.flatMap fun s => arcS2.map fun t => (s, t)).filter
    fun f => f.1.2.1 == f.2.1 && f.1.2.2 == f.2.2.1

/-- Supported in all four contexts (membership in `S(M) = G(e)`). -/
def suppAll (g : Quad) : Bool :=
  arcSupp false false (restrictQ false false g) && arcSupp false true (restrictQ false true g) &&
  arcSupp true false (restrictQ true false g) && arcSupp true true (restrictQ true true g)

/-- Gluings of a family in `S(M)`: global assignments restricting to both sections. -/
def gluings (f : (Bool × Bool × Bool) × (Bool × Bool × Bool)) : List Quad :=
  quads.filter fun g => suppAll g && g.1 == f.1.1 && g.2.1 == f.1.2.1 &&
    g.2.2.1 == f.1.2.2 && g.2.1 == f.2.1 && g.2.2.1 == f.2.2.1 && g.2.2.2 == f.2.2.2

/-- The arc-cover countermodel: 4 matching families, 2 with exactly one gluing and 2 with none;
`G(e)` has 2 elements. -/
theorem arc_cover_counts :
    arcFamilies.length = 4 ∧
    (arcFamilies.filter fun f => (gluings f).length == 1).length = 2 ∧
    (arcFamilies.filter fun f => (gluings f).length == 0).length = 2 ∧
    (quads.filter suppAll).length = 2 := by decide

/-- On the maximal cover every supported global assignment is one of the two that make up the
model, so the noncontextual model has no failed gluing there. -/
theorem arc_model_global_support : quads.filter suppAll = [arcG1, arcG2] := by decide

/-! ### Parity cycles: no joint measure under odd holonomy -/

open WitnessedDifference.SignedGraphBalance (xorAll cycle_parity_iff)

/-- Restriction of a global assignment to context `i` of the `n`-cycle. -/
def cycleRestrict (n i : Nat) (g : Nat → Bool) : Bool × Bool := (g i, g ((i + 1) % n))

/-- Every context marginal of `q` is supported on the pairs of parity `l_i`. -/
def ParitySupported (l : List Bool) (q : Meas (Nat → Bool)) : Prop :=
  ∀ i, i < l.length → ∀ w : Bool × Bool, (w.1 ^^ w.2) ≠ l.getD i false →
    weightAt (push (cycleRestrict l.length i) q) w = 0

/-- A positive-mass natural-weight measure on global assignments with parity-supported cycle
marginals exists exactly when the holonomy (xor of the labels) is 0. -/
theorem joint_measure_iff_even_holonomy (l : List Bool) :
    (∃ q : Meas (Nat → Bool), 0 < mass q ∧ ParitySupported l q) ↔ xorAll l = false := by
  constructor
  · rintro ⟨q, hpos, hsupp⟩
    obtain ⟨e, he, hp⟩ := exists_pos_entry q hpos
    apply (cycle_parity_iff l).mp
    refine ⟨e.1, fun i hi => ?_⟩
    by_cases hc : (e.1 i ^^ e.1 ((i + 1) % l.length)) = l.getD i false
    · exact hc
    · exfalso
      have hz := hsupp i hi (cycleRestrict l.length i e.1) hc
      have hmem : (cycleRestrict l.length i e.1, e.2) ∈ push (cycleRestrict l.length i) q :=
        List.mem_map.mpr ⟨e, he, rfl⟩
      have := zero_weight_entries _ _ hz _ hmem rfl
      omega
  · intro hx
    obtain ⟨s, hs⟩ := (cycle_parity_iff l).mpr hx
    refine ⟨[(s, 1)], (show 0 < 1 + 0 by decide), fun i hi w hw => ?_⟩
    have hne : (s i, s ((i + 1) % l.length)) ≠ w := by
      intro h
      apply hw
      rw [← h]
      exact hs i hi
    show mass ([((s i, s ((i + 1) % l.length)), 1)].filter (fun e => decide (e.1 = w))) = 0
    rw [List.filter_cons_of_neg (by simp only [hne, decide_false, Bool.false_eq_true,
      not_false_eq_true])]
    rfl

/-- The clause of TFQ-2502: odd holonomy forbids a positive-mass joint measure. -/
theorem no_joint_measure_of_odd_holonomy (l : List Bool) (hodd : xorAll l = true)
    (q : Meas (Nat → Bool)) (hpos : 0 < mass q) (hsupp : ParitySupported l q) : False := by
  have := (joint_measure_iff_even_holonomy l).mp ⟨q, hpos, hsupp⟩
  rw [hodd] at this
  exact Bool.noConfusion this

/-! ### Divisibility obstruction for one-ray-per-context valuations -/

open WitnessedDifference.ContextParityCertificates (ctxSum total degree sum_split
  count_filter_ne count_filter_self sum_flatten sum_const_ctx)

theorem sum_dvd_of_count_dvd (d : Nat) (v : Nat → Nat) :
    ∀ (n : Nat) (L : List Nat), L.length ≤ n → (∀ r, d ∣ L.count r) → d ∣ (L.map v).sum := by
  intro n
  induction n with
  | zero =>
    intro L hl _
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact Nat.dvd_zero d
  | succ n ih =>
    intro L hl hd
    cases L with
    | nil => exact Nat.dvd_zero d
    | cons x xs =>
      rw [sum_split v x (x :: xs)]
      have hfl : (x :: xs).filter (fun y => y != x) = xs.filter (fun y => y != x) := by
        simp
      have hlen : ((x :: xs).filter (fun y => y != x)).length ≤ n := by
        rw [hfl]
        have := List.length_filter_le (fun y => y != x) xs
        simp at hl
        omega
      have hrest : ∀ r, d ∣ ((x :: xs).filter (fun y => y != x)).count r := by
        intro r
        by_cases h : r = x
        · subst h
          rw [count_filter_self]
          exact Nat.dvd_zero d
        · rw [count_filter_ne _ x r h]
          exact hd r
      exact Nat.dvd_add (Nat.dvd_trans (hd x) (Nat.dvd_mul_right _ _)) (ih _ hlen hrest)

/-- If a common divisor `d` of all ray degrees does not divide the number of contexts, no
`Nat` valuation gives exactly one ray per context (the `d = 2` case is DER-116's parity
certificate). -/
theorem divisor_context_obstruction (cs : List (List Nat)) (d : Nat)
    (hdeg : ∀ r, d ∣ degree cs r) (hN : ¬ d ∣ cs.length) :
    ¬ ∃ v : Nat → Nat, ∀ c, c ∈ cs → ctxSum v c = 1 := by
  rintro ⟨v, hv⟩
  have h1 : d ∣ total v cs := by
    rw [sum_flatten]
    exact sum_dvd_of_count_dvd d v _ _ (Nat.le_refl _) hdeg
  have h2 : total v cs = cs.length * 1 := sum_const_ctx cs (ctxSum v) 1 hv
  rw [h2, Nat.mul_one] at h1
  exact hN h1

/-- gcd of the degrees of the declared rays `R`. -/
def degGcd (cs : List (List Nat)) (R : List Nat) : Nat :=
  R.foldr (fun r g => Nat.gcd (degree cs r) g) 0

theorem degGcd_dvd (cs : List (List Nat)) (R : List Nat) (r : Nat) (hr : r ∈ R) :
    degGcd cs R ∣ degree cs r := by
  induction R with
  | nil => cases hr
  | cons r0 R ih =>
    show Nat.gcd (degree cs r0) (degGcd cs R) ∣ degree cs r
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (ih hr')

/-- The gcd form: when `R` lists every ray that occurs, `d = gcd of the degrees` and `d` does not
divide the number of contexts, there is no one-ray-per-context valuation. -/
theorem gcd_context_obstruction (cs : List (List Nat)) (R : List Nat)
    (hcov : ∀ x, x ∈ cs.flatten → x ∈ R) (hN : cs.length % degGcd cs R ≠ 0) :
    ¬ ∃ v : Nat → Nat, ∀ c, c ∈ cs → ctxSum v c = 1 := by
  apply divisor_context_obstruction cs (degGcd cs R)
  · intro r
    by_cases hr : r ∈ R
    · exact degGcd_dvd cs R r hr
    · have : degree cs r = 0 := List.count_eq_zero_of_not_mem (fun hm => hr (hcov r hm))
      rw [this]
      exact Nat.dvd_zero _
  · intro hd
    exact hN (Nat.mod_eq_zero_of_dvd hd)

def gcdTriangle : List (List Nat) := [[0, 2], [0, 1], [1, 2]]
def gcdTriples : List (List Nat) := [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]
def gcdEven : List (List Nat) := [[0, 1, 2, 3], [0, 1, 2, 3]]
def gcdIncomplete : List (List Nat) := [[0], [0], [1], [0, 1]]

/-- The source fixture: degrees 2, 2, 2, divisor 2, three contexts. -/
theorem triangle_gcd_obstruction : degGcd gcdTriangle [0, 1, 2] = 2 ∧
    ¬ ∃ v : Nat → Nat, ∀ c, c ∈ gcdTriangle → ctxSum v c = 1 :=
  ⟨by decide, gcd_context_obstruction gcdTriangle [0, 1, 2] (by decide) (by decide)⟩

/-- Every ray of the four triples of `{0,1,2,3}` has degree 3 (odd, so the parity certificate
does not apply), the gcd is 3 and does not divide 4. -/
theorem triples_gcd_obstruction : degree gcdTriples 0 % 2 = 1 ∧ degGcd gcdTriples [0, 1, 2, 3] = 3 ∧
    ¬ ∃ v : Nat → Nat, ∀ c, c ∈ gcdTriples → ctxSum v c = 1 :=
  ⟨by decide, by decide, gcd_context_obstruction gcdTriples [0, 1, 2, 3] (by decide) (by decide)⟩

/-- Control: divisor 2 divides the 2 contexts, and a valuation exists. -/
theorem even_gcd_control : degGcd gcdEven [0, 1, 2, 3] = 2 ∧ gcdEven.length % 2 = 0 ∧
    ∃ v : Nat → Nat, ∀ c, c ∈ gcdEven → ctxSum v c = 1 :=
  ⟨by decide, by decide, ⟨fun r => if r = 0 then 1 else 0, by decide⟩⟩

/-- The test is one-sided: gcd 1 divides every count, yet no valuation exists. -/
theorem gcd_test_incomplete : degGcd gcdIncomplete [0, 1] = 1 ∧
    ¬ ∃ v : Nat → Nat, ∀ c, c ∈ gcdIncomplete → ctxSum v c = 1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨v, hv⟩
  have h0 := hv [0] (by decide)
  have h1 := hv [1] (by decide)
  have h2 := hv [0, 1] (by decide)
  simp only [ctxSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0 h1 h2
  omega

/-! ### Mermin-Peres square: operator signs from Pauli products -/

open WitnessedDifference.PauliStrings (Pauli Site ofWord ident herm symp)

/-- Mermin's table, row by row: `XI IX XX / IY YI YY / XY YX ZZ`. -/
def mermin : List Pauli :=
  [ofWord [.X, .I], ofWord [.I, .X], ofWord [.X, .X],
   ofWord [.I, .Y], ofWord [.Y, .I], ofWord [.Y, .Y],
   ofWord [.X, .Y], ofWord [.Y, .X], ofWord [.Z, .Z]]

def mm (i : Nat) : Pauli := mermin.getD i (ident 2)

/-- Rows, then columns. -/
def merminCtxs : List (List Nat) :=
  [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8]]

def ctxProduct (c : List Nat) : Pauli :=
  c.foldl (fun acc i => PauliStrings.mul acc (mm i)) (ident 2)

/-- `some false` for `+I`, `some true` for `-I`, `none` otherwise. -/
def signOf (P : Pauli) : Option Bool :=
  if P = ident 2 then some false else if P = PauliStrings.neg (ident 2) then some true else none

/-- Every observable is a Hermitian involution. -/
theorem mermin_hermitian_involutions :
    ∀ i, i < 9 → herm (mm i) = true ∧ PauliStrings.mul (mm i) (mm i) = ident 2 := by decide

/-- The observables of each context pairwise commute. -/
theorem mermin_context_commute :
    ∀ c, c ∈ merminCtxs → ∀ i, i ∈ c → ∀ j, j ∈ c → symp (mm i) (mm j) = false := by decide

/-- Row products `+I, +I, +I`, column products `+I, +I, -I`. -/
theorem mermin_signs : merminCtxs.map (fun c => signOf (ctxProduct c)) =
    [some false, some false, some false, some false, some false, some true] := by decide

/-- Xor of the values on a context. -/
def ctxXor (v : Nat → Bool) (c : List Nat) : Bool := c.foldr (fun i acc => v i ^^ acc) false

/-- No Bool value assignment reproduces the operator sign of every context: the parity packet of
DER-116, here read off the operator products. -/
theorem mermin_operator_no_assignment (v : Nat → Bool) :
    ¬ ∀ k, k < 6 → some (ctxXor v (merminCtxs.getD k [])) =
      (merminCtxs.map (fun c => signOf (ctxProduct c))).getD k none := by
  rw [mermin_signs]
  intro h
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  simp only [merminCtxs, ctxXor, List.getD_cons_zero, List.getD_cons_succ, List.foldr_cons,
    List.foldr_nil, Bool.xor_false, Option.some.injEq] at h0 h1 h2 h3 h4 h5
  exact WitnessedDifference.ContextParityCertificates.mermin_peres_no_assignment
    (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
    ⟨by rw [← h0, Bool.xor_assoc], by rw [← h1, Bool.xor_assoc], by rw [← h2, Bool.xor_assoc],
     by rw [← h3, Bool.xor_assoc], by rw [← h4, Bool.xor_assoc], by rw [← h5, Bool.xor_assoc]⟩
/-! ### The Bell scenario: cells, global assignments, projection -/

/-- Bit `k` of `m`. -/
def bitOf (m k : Nat) : Nat := m / 2 ^ k % 2

/-- Global assignment `m` (bits `A0, A1, B0, B1`) restricts to cell `i = 4 (2x + y) + 2a + b`. -/
def agrees (m i : Nat) : Bool := bitOf m (i / 4 / 2) == i % 4 / 2 && bitOf m (2 + i / 4 % 2) == i % 2

/-- Pushforward of a weight on global assignments to the 16 context cells. -/
def proj (W : Nat → Int) (i : Nat) : Int := sumL (fun m => if agrees m i then W m else 0) (List.range 16)

theorem proj_cells (W : Nat → Int) :
    proj W 0 = W 0 + W 2 + W 8 + W 10 ∧
    proj W 1 = W 4 + W 6 + W 12 + W 14 ∧
    proj W 2 = W 1 + W 3 + W 9 + W 11 ∧
    proj W 3 = W 5 + W 7 + W 13 + W 15 ∧
    proj W 4 = W 0 + W 2 + W 4 + W 6 ∧
    proj W 5 = W 8 + W 10 + W 12 + W 14 ∧
    proj W 6 = W 1 + W 3 + W 5 + W 7 ∧
    proj W 7 = W 9 + W 11 + W 13 + W 15 ∧
    proj W 8 = W 0 + W 1 + W 8 + W 9 ∧
    proj W 9 = W 4 + W 5 + W 12 + W 13 ∧
    proj W 10 = W 2 + W 3 + W 10 + W 11 ∧
    proj W 11 = W 6 + W 7 + W 14 + W 15 ∧
    proj W 12 = W 0 + W 1 + W 4 + W 5 ∧
    proj W 13 = W 8 + W 9 + W 12 + W 13 ∧
    proj W 14 = W 2 + W 3 + W 6 + W 7 ∧
    proj W 15 = W 10 + W 11 + W 14 + W 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := { decide := true }) only [proj, sumL, List.range, List.range.loop, agrees,
      bitOf, ite_true, ite_false, Int.add_zero, Int.zero_add, Bool.false_eq_true] <;> omega


/-- Incidence of cell `i` and global assignment `m` in the Bell scenario. -/
def bellInc (i m : Nat) : Int := if agrees m i then 1 else 0

/-- The four maximal contexts `A0B0, A0B1, A1B0, A1B1` as cell lists. -/
def bellCtxs : List (List Nat) := [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15]]

theorem bellInc_01 (i m : Nat) : bellInc i m = 0 ∨ bellInc i m = 1 := by
  unfold bellInc
  split
  · exact Or.inr rfl
  · exact Or.inl rfl


/-- Pair data on the 2x2 Bell scenario, scaled by `D`. -/
def IsPairData (p : Nat → Int) (D : Int) : Prop :=
  (∀ i, i < 16 → 0 ≤ p i) ∧
  p 0 + p 1 + p 2 + p 3 = D ∧ p 4 + p 5 + p 6 + p 7 = D ∧
  p 8 + p 9 + p 10 + p 11 = D ∧ p 12 + p 13 + p 14 + p 15 = D ∧
  p 2 + p 3 = p 6 + p 7 ∧ p 10 + p 11 = p 14 + p 15 ∧
  p 1 + p 3 = p 9 + p 11 ∧ p 5 + p 7 = p 13 + p 15

theorem pd_nonneg {p : Nat → Int} {D : Int} (h : IsPairData p D) :
    0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ 0 ≤ p 3 ∧ 0 ≤ p 4 ∧ 0 ≤ p 5 ∧ 0 ≤ p 6 ∧ 0 ≤ p 7 ∧
    0 ≤ p 8 ∧ 0 ≤ p 9 ∧ 0 ≤ p 10 ∧ 0 ≤ p 11 ∧ 0 ≤ p 12 ∧ 0 ≤ p 13 ∧ 0 ≤ p 14 ∧ 0 ≤ p 15 :=
  ⟨h.1 0 (by decide), h.1 1 (by decide), h.1 2 (by decide), h.1 3 (by decide),
   h.1 4 (by decide), h.1 5 (by decide), h.1 6 (by decide), h.1 7 (by decide),
   h.1 8 (by decide), h.1 9 (by decide), h.1 10 (by decide), h.1 11 (by decide),
   h.1 12 (by decide), h.1 13 (by decide), h.1 14 (by decide), h.1 15 (by decide)⟩

macro "pd_unpack" h:ident : tactic =>
  `(tactic| (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := pd_nonneg $h
             obtain ⟨_, _, _, _, _, _, _, _, _⟩ := $h))

/-- Correlator of context `j`. -/
def corr (p : Nat → Int) (j : Nat) : Int :=
  p (4 * j) - p (4 * j + 1) - p (4 * j + 2) + p (4 * j + 3)

def sgnBit (mask j : Nat) : Int := if (mask / 2 ^ j) % 2 = 1 then -1 else 1

def facet (p : Nat → Int) (mask : Nat) : Int :=
  sgnBit mask 0 * corr p 0 + sgnBit mask 1 * corr p 1 +
  sgnBit mask 2 * corr p 2 + sgnBit mask 3 * corr p 3

def facetMasks : List Nat := [1, 2, 4, 7, 8, 11, 13, 14]

def FacetsHold (p : Nat → Int) (D : Int) : Prop := ∀ mask, mask ∈ facetMasks → facet p mask ≤ 2 * D

/-- The eight facet masks are exactly the sign patterns with an odd number of minus signs. -/
theorem facetMasks_odd_parity : facetMasks =
    (List.range 16).filter (fun m => (bitOf m 0 + bitOf m 1 + bitOf m 2 + bitOf m 3) % 2 == 1) := by
  decide

/-- Frechet caps for the triple `(A0, A1, B_y = b)`. -/
def capU (p : Nat → Int) (y b : Nat) : Int := p (4 * y + 2 + b)
def capV (p : Nat → Int) (y b : Nat) : Int := p (4 * (2 + y) + 2 + b)
def capW (p : Nat → Int) (y b : Nat) : Int := p (4 * y + b) + p (4 * y + 2 + b)
def lo (p : Nat → Int) (y b : Nat) : Int := max 0 (capU p y b + capV p y b - capW p y b)
def hi (p : Nat → Int) (y b : Nat) : Int := min (capU p y b) (capV p y b)
def Lo (p : Nat → Int) (y : Nat) : Int := lo p y 0 + lo p y 1
def Hi (p : Nat → Int) (y : Nat) : Int := hi p y 0 + hi p y 1

macro "caps" : tactic =>
  `(tactic| simp only [Lo, Hi, lo, hi, capU, capV, capW, Nat.reduceMul, Nat.reduceAdd])

/-- Bell pair data as an instance of the general scenario. -/
theorem bell_scenario (p : Nat → Int) (D : Int) (h : IsPairData p D) :
    Scenario (List.range 16) (List.range 16) bellCtxs bellInc p D := by
  obtain ⟨hn, h0, h1, h2, h3, -⟩ := h
  refine ⟨bellInc_01, fun c hc => hn c (List.mem_range.mp hc), by decide, by decide,
    by decide, ?_⟩
  intro C hC
  simp only [bellCtxs, List.mem_cons, List.mem_nil_iff, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl <;> simp only [sumL] <;> omega

/-- Packing optimum on the Bell scenario over all rational feasible points. -/
def BellPackingOptimum (e : Nat → Int) (v : Int) : Prop :=
  (∃ b, Feasible (List.range 16) (List.range 16) bellInc e 1 b ∧ sumL b (List.range 16) = v) ∧
  ∀ k b, Feasible (List.range 16) (List.range 16) bellInc e k b → sumL b (List.range 16) ≤ v * k

theorem bell_packing_optimum_of_certificate (e b0 y : Nat → Int) (v : Int)
    (hb0 : Feasible (List.range 16) (List.range 16) bellInc e 1 b0)
    (hv : sumL b0 (List.range 16) = v) (hy : ∀ c, c ∈ List.range 16 → 0 ≤ y c)
    (hcover : ∀ g, g ∈ List.range 16 → 1 ≤ sumL (fun c => y c * bellInc c g) (List.range 16))
    (hval : sumL (fun c => y c * e c) (List.range 16) = v) : BellPackingOptimum e v := by
  refine ⟨⟨b0, hb0, hv⟩, fun k b hb => ?_⟩
  have h := packing_weak_duality (List.range 16) (List.range 16) bellInc e b y k 1 hb.1 hy hb.2
    hcover
  rw [hval] at h
  have hc := Int.mul_comm k v
  omega

/-! ### Fixtures on the Bell scenario -/

/-- The PR box at scale 2 (cells of parity `x y` get weight 1). -/
def prBox : Nat → Int := fn [1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0]

/-- The eight PR variants: context `j` anticorrelated exactly when bit `j` of `mask` is set. -/
def prVariant (mask : Nat) (i : Nat) : Int :=
  if (i % 4 / 2 == i % 2) != (bitOf mask (i / 4) == 1) then 1 else 0

/-- Isotropic box at visibility 3/5, scale 20 (entries 8/20 and 2/20). -/
def iso35 : Nat → Int := fn [8, 2, 2, 8, 8, 2, 2, 8, 8, 2, 2, 8, 2, 8, 8, 2]

/-- Noisy PR box `(3/4) PR + (1/4) U`, scale 16 (entries 7/16 and 1/16). -/
def noisyQuarter : Nat → Int := fn [7, 1, 1, 7, 7, 1, 1, 7, 7, 1, 1, 7, 1, 7, 7, 1]

/-- Noisy PR box `(1/2) PR + (1/2) U`, scale 16 (entries 6/16 and 2/16). -/
def noisyHalf : Nat → Int := fn [6, 2, 2, 6, 6, 2, 2, 6, 6, 2, 2, 6, 2, 6, 6, 2]

/-- The eight assignments that violate exactly one PR parity constraint. -/
def oneViolation : Nat → Int := fn [1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1]

/-- Dual for the noisy box at `λ = 1/4`: weight 1 on the cells off the PR support. -/
def offSupport : Nat → Int := fn [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1]

/-- Dual for `λ = 1/2`: weight 1 on the cells of context `A0B0`. -/
def firstContext : Nat → Int := fn [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The arc-cover model `(1/2)(delta_0000 + delta_1001)` at scale 2, and its global weight. -/
def arcModel : Nat → Int := fn [1, 0, 1, 0, 1, 0, 0, 1, 2, 0, 0, 0, 1, 1, 0, 0]
def arcWeight : Nat → Int := fn [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]

/-- Uniform pair data, scale 4. -/
def uniform : Nat → Int := fun _ => 1

theorem pr_is_pair_data : IsPairData prBox 2 := by unfold IsPairData; decide

/-- The PR box is strongly contextual: no global assignment is supported in every context. -/
theorem pr_strongly_contextual :
    ¬ ∃ g, g ∈ List.range 16 ∧ Supported (List.range 16) bellInc prBox g := by
  unfold Supported; decide

/-- Hence its noncontextual fraction is 0. -/
theorem pr_ncf_zero : ∀ k, 0 < k → ∀ b, Feasible (List.range 16) (List.range 16) bellInc prBox k b →
    sumL b (List.range 16) = 0 :=
  (strong_iff_ncf_zero (bell_scenario prBox 2 pr_is_pair_data)).mp pr_strongly_contextual

/-- On the acyclic sub-cover `{A0B0, A0B1}` the PR box has a global section (`A0 = B0 = B1`
uniform), so the declared cover changes the verdict. -/
theorem pr_acyclic_subcover_section :
    ∀ i, i < 8 → proj (fn [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]) i = prBox i := by
  unfold proj; decide

theorem noisyHalf_is_pair_data : IsPairData noisyHalf 16 := by unfold IsPairData; decide

theorem noisyQuarter_is_pair_data : IsPairData noisyQuarter 16 := by unfold IsPairData; decide

/-- NCF of the noisy PR box at `λ = 1/4` is 8/16 = 1/2. -/
theorem noisyQuarter_packing_optimum : BellPackingOptimum noisyQuarter 8 := by
  refine bell_packing_optimum_of_certificate noisyQuarter oneViolation offSupport 8 ?_ ?_ ?_ ?_ ?_
  · unfold Feasible; decide
  all_goals decide

/-- NCF of the noisy PR box at `λ = 1/2` is 16/16 = 1, with an exact global section. -/
theorem noisyHalf_packing_optimum : BellPackingOptimum noisyHalf 16 ∧
    GlobalSection (List.range 16) (List.range 16) bellInc noisyHalf 1 (fun g => 2 * oneViolation g) := by
  refine ⟨bell_packing_optimum_of_certificate noisyHalf (fun g => 2 * oneViolation g) firstContext 16
    ?_ ?_ ?_ ?_ ?_, ?_⟩
  · unfold Feasible; decide
  all_goals first | (unfold GlobalSection; decide) | decide

/-- The noisy box at `λ = 1/2` has a rational joint law, read off as NCF 1 through
`ncf_one_iff_global_section`; at `λ = 1/4` the packing optimum 8 is below the mass 16. -/
theorem noisy_ncf_readings :
    (∃ k, 0 < k ∧ ∃ b, Feasible (List.range 16) (List.range 16) bellInc noisyHalf k b ∧
      sumL b (List.range 16) = k * 16) ∧
    ¬ (∃ k, 0 < k ∧ ∃ b, GlobalSection (List.range 16) (List.range 16) bellInc noisyQuarter k b) := by
  constructor
  · exact (ncf_one_iff_global_section (bell_scenario noisyHalf 16 noisyHalf_is_pair_data)
      (C0 := [0, 1, 2, 3]) (by decide)).2 ⟨1, by decide, _, noisyHalf_packing_optimum.2⟩
  · intro hg
    obtain ⟨k, hk, b, hb, hs⟩ := (ncf_one_iff_global_section
      (bell_scenario noisyQuarter 16 noisyQuarter_is_pair_data) (C0 := [0, 1, 2, 3])
      (by decide)).2 hg
    have h2 := noisyQuarter_packing_optimum.2 k b hb
    clear hb hg
    omega

/-- The arc-cover model has a global section (NCF 1). -/
theorem arc_model_global_section :
    GlobalSection (List.range 16) (List.range 16) bellInc arcModel 1 arcWeight := by
  unfold GlobalSection; decide

/-- The supports used by the arc-cover count are exactly the positive cells of `arcModel`, so
`arc_cover_counts` and `arc_model_global_section` speak about one model. -/
theorem arc_support_eq_model_support : ∀ x y a b : Bool,
    (arcSupp x y (a, b) = true ↔ 0 < arcModel (4 * (2 * (if x then 1 else 0) + (if y then 1 else 0)) +
      2 * (if a then 1 else 0) + (if b then 1 else 0))) := by decide

/-! ### Fine converse for 2x2 pair data: the facet lemma -/

/-- A rational joint law, as an Int weight at a positive scale `k`, with the pair data as
marginals. -/
def JointExt (p : Nat → Int) : Prop :=
  ∃ k : Int, 0 < k ∧ ∃ W : Nat → Int, (∀ m, m < 16 → 0 ≤ W m) ∧ ∀ i, i < 16 → proj W i = k * p i

/-- Easy direction: a joint law at a positive scale satisfies the eight facets. -/
theorem facets_of_jointExt (p : Nat → Int) (D : Int) (h : IsPairData p D) (hj : JointExt p) :
    FacetsHold p D := by
  obtain ⟨k, hk, W, hW, hproj⟩ := hj
  obtain ⟨_, hD, _, _, _, _, _, _, _⟩ := h
  have w0 := hW 0 (by decide); have w1 := hW 1 (by decide); have w2 := hW 2 (by decide)
  have w3 := hW 3 (by decide); have w4 := hW 4 (by decide); have w5 := hW 5 (by decide)
  have w6 := hW 6 (by decide); have w7 := hW 7 (by decide); have w8 := hW 8 (by decide)
  have w9 := hW 9 (by decide); have w10 := hW 10 (by decide); have w11 := hW 11 (by decide)
  have w12 := hW 12 (by decide); have w13 := hW 13 (by decide); have w14 := hW 14 (by decide)
  have w15 := hW 15 (by decide)
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := proj_cells W
  have q0 := hproj 0 (by decide); have q1 := hproj 1 (by decide); have q2 := hproj 2 (by decide)
  have q3 := hproj 3 (by decide); have q4 := hproj 4 (by decide); have q5 := hproj 5 (by decide)
  have q6 := hproj 6 (by decide); have q7 := hproj 7 (by decide); have q8 := hproj 8 (by decide)
  have q9 := hproj 9 (by decide); have q10 := hproj 10 (by decide)
  have q11 := hproj 11 (by decide); have q12 := hproj 12 (by decide)
  have q13 := hproj 13 (by decide); have q14 := hproj 14 (by decide)
  have q15 := hproj 15 (by decide)
  rw [e0] at q0; rw [e1] at q1; rw [e2] at q2; rw [e3] at q3; rw [e4] at q4; rw [e5] at q5
  rw [e6] at q6; rw [e7] at q7; rw [e8] at q8; rw [e9] at q9; rw [e10] at q10
  rw [e11] at q11; rw [e12] at q12; rw [e13] at q13; rw [e14] at q14; rw [e15] at q15
  have hkD : k * (2 * D) = 2 * (k * p 0 + k * p 1 + k * p 2 + k * p 3) := by
    rw [← hD, Int.mul_left_comm]; simp only [Int.mul_add]
  intro mask hm
  apply Int.le_of_mul_le_mul_left _ hk
  rw [hkD]
  simp only [facetMasks, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [facet, sgnBit, corr, Nat.reduceMul, Nat.reduceAdd,
      Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, ite_true, ite_false, Int.one_mul,
      Int.neg_one_mul, Int.mul_add, Int.mul_sub, Int.mul_neg] <;>
    simp only [← q0, ← q1, ← q2, ← q3, ← q4, ← q5, ← q6, ← q7, ← q8, ← q9, ← q10, ← q11,
      ← q12, ← q13, ← q14, ← q15] <;>
    clear e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 hproj hW q0 q1 q2 q3 q4 q5 q6 q7
      q8 q9 q10 q11 q12 q13 q14 q15 hkD hD <;> omega

/-- `max 0 x1 + max 0 x2 <= min u1 v1 + min u2 v2` as sixteen linear inequalities. -/
theorem maxmin_le_iff (x1 x2 u1 v1 u2 v2 : Int) :
    max 0 x1 + max 0 x2 ≤ min u1 v1 + min u2 v2 ↔
      (0 + 0 ≤ u1 + u2 ∧
      0 + 0 ≤ u1 + v2 ∧
      0 + 0 ≤ v1 + u2 ∧
      0 + 0 ≤ v1 + v2 ∧
      0 + x2 ≤ u1 + u2 ∧
      0 + x2 ≤ u1 + v2 ∧
      0 + x2 ≤ v1 + u2 ∧
      0 + x2 ≤ v1 + v2 ∧
      x1 + 0 ≤ u1 + u2 ∧
      x1 + 0 ≤ u1 + v2 ∧
      x1 + 0 ≤ v1 + u2 ∧
      x1 + 0 ≤ v1 + v2 ∧
      x1 + x2 ≤ u1 + u2 ∧
      x1 + x2 ≤ u1 + v2 ∧
      x1 + x2 ≤ v1 + u2 ∧
      x1 + x2 ≤ v1 + v2) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩
    omega

theorem separator_iff_facets (p : Nat → Int) (D : Int) (h : IsPairData p D) :
    (Lo p 0 ≤ Hi p 1 ∧ Lo p 1 ≤ Hi p 0) ↔ FacetsHold p D := by
  pd_unpack h
  simp only [Lo, Hi, lo, hi, capU, capV, capW, Nat.reduceMul, Nat.reduceAdd, maxmin_le_iff]
  constructor
  · rintro ⟨⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩⟩ mask hm
    simp only [facetMasks, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [facet, sgnBit, corr, Nat.reduceMul, Nat.reduceAdd,
        Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, ite_true, ite_false] <;> omega
  · intro hf
    have f1 := hf 1 (by decide); have f2 := hf 2 (by decide); have f4 := hf 4 (by decide)
    have f7 := hf 7 (by decide); have f8 := hf 8 (by decide); have f11 := hf 11 (by decide)
    have f13 := hf 13 (by decide); have f14 := hf 14 (by decide)
    simp (config := { decide := true }) only [facet, sgnBit, corr, Nat.reduceMul, Nat.reduceAdd,
      Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, ite_true, ite_false] at f1 f2 f4 f7 f8 f11 f13 f14
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> omega


/-! ### Construction: separator, split triples, conditional glue -/

/-- The separator `r = P(A0 = 1, A1 = 1)`: the lower end of the common interval. -/
def sep (p : Nat → Int) : Int := max (Lo p 0) (Lo p 1)

/-- The split of the separator over `B_y = 0, 1`. -/
def tsplit (p : Nat → Int) (y b : Nat) : Int :=
  if b = 0 then max (lo p y 0) (sep p - hi p y 1) else sep p - max (lo p y 0) (sep p - hi p y 1)

/-- Triple law on `(A0, A1, B_y)`, `s = a0 + 2 a1`. -/
def T (p : Nat → Int) (y s b : Nat) : Int :=
  if s = 0 then capW p y b - capU p y b - capV p y b + tsplit p y b
  else if s = 1 then capU p y b - tsplit p y b
  else if s = 2 then capV p y b - tsplit p y b
  else tsplit p y b

/-- Separator marginal `q(a0, a1)`. -/
def sq (p : Nat → Int) (s : Nat) : Int := T p 0 s 0 + T p 0 s 1

/-- Positive stand-in for `q(a0, a1)` (1 where `q` vanishes). -/
def qq (p : Nat → Int) (s : Nat) : Int := if sq p s = 0 then 1 else sq p s

def Kscale (p : Nat → Int) : Int := qq p 0 * qq p 1 * qq p 2 * qq p 3

def Mrest (p : Nat → Int) (s : Nat) : Int :=
  if s = 0 then qq p 1 * qq p 2 * qq p 3
  else if s = 1 then qq p 0 * qq p 2 * qq p 3
  else if s = 2 then qq p 0 * qq p 1 * qq p 3
  else qq p 0 * qq p 1 * qq p 2

/-- Glued weight, scaled by `Kscale p`: `T0 * T1 * (product of the other separator masses)`. -/
def Wf (p : Nat → Int) (s b0 b1 : Nat) : Int := T p 0 s b0 * T p 1 s b1 * Mrest p s

/-- The glued joint law on `m = a0 + 2 a1 + 4 b0 + 8 b1`. -/
def glue (p : Nat → Int) (m : Nat) : Int := Wf p (m % 4) (m / 4 % 2) (m / 8 % 2)

theorem cap_facts (p : Nat → Int) (D : Int) (h : IsPairData p D) (y b : Nat) (hy : y < 2)
    (hb : b < 2) :
    0 ≤ lo p y b ∧ capU p y b + capV p y b - capW p y b ≤ lo p y b ∧ lo p y b ≤ hi p y b ∧
    hi p y b ≤ capU p y b ∧ hi p y b ≤ capV p y b := by
  pd_unpack h
  have e1 : 0 ≤ lo p y b := by simp only [lo]; omega
  have e2 : capU p y b + capV p y b - capW p y b ≤ lo p y b := by simp only [lo]; omega
  have e4 : hi p y b ≤ capU p y b := by simp only [hi]; omega
  have e5 : hi p y b ≤ capV p y b := by simp only [hi]; omega
  have e3 : lo p y b ≤ hi p y b := by
    match y, hy, b, hb with
    | 0, _, 0, _ => simp only [lo, hi, capU, capV, capW, Nat.reduceMul, Nat.reduceAdd]; omega
    | 0, _, 1, _ => simp only [lo, hi, capU, capV, capW, Nat.reduceMul, Nat.reduceAdd]; omega
    | 1, _, 0, _ => simp only [lo, hi, capU, capV, capW, Nat.reduceMul, Nat.reduceAdd]; omega
    | 1, _, 1, _ => simp only [lo, hi, capU, capV, capW, Nat.reduceMul, Nat.reduceAdd]; omega
  exact ⟨e1, e2, e3, e4, e5⟩

theorem sep_range (p : Nat → Int) (D : Int) (h : IsPairData p D) (hf : FacetsHold p D)
    (y : Nat) (hy : y < 2) : Lo p y ≤ sep p ∧ sep p ≤ Hi p y := by
  obtain ⟨h1, h2⟩ := (separator_iff_facets p D h).2 hf
  have c0 := (cap_facts p D h y 0 hy (by decide)).2.2.1
  have c1 := (cap_facts p D h y 1 hy (by decide)).2.2.1
  match y, hy with
  | 0, _ => exact ⟨by simp only [sep]; omega, by simp only [sep, Lo, Hi] at *; omega⟩
  | 1, _ => exact ⟨by simp only [sep]; omega, by simp only [sep, Lo, Hi] at *; omega⟩

theorem tsplit_range (p : Nat → Int) (D : Int) (h : IsPairData p D) (hf : FacetsHold p D)
    (y b : Nat) (hy : y < 2) (hb : b < 2) :
    lo p y b ≤ tsplit p y b ∧ tsplit p y b ≤ hi p y b := by
  obtain ⟨s1, s2⟩ := sep_range p D h hf y hy
  have c0 := (cap_facts p D h y 0 hy (by decide)).2.2.1
  have c1 := (cap_facts p D h y 1 hy (by decide)).2.2.1
  simp only [Lo, Hi] at s1 s2
  match b, hb with
  | 0, _ => exact ⟨by simp only [tsplit, ↓reduceIte]; omega, by simp only [tsplit, ↓reduceIte]; omega⟩
  | 1, _ => exact ⟨by simp only [tsplit, ↓reduceIte]; omega, by simp only [tsplit, ↓reduceIte]; omega⟩

theorem T_nonneg (p : Nat → Int) (D : Int) (h : IsPairData p D) (hf : FacetsHold p D)
    (y s b : Nat) (hy : y < 2) (hs : s < 4) (hb : b < 2) : 0 ≤ T p y s b := by
  obtain ⟨c1, c2, -, c4, c5⟩ := cap_facts p D h y b hy hb
  obtain ⟨t1, t2⟩ := tsplit_range p D h hf y b hy hb
  match s, hs with
  | 0, _ => simp only [T, ↓reduceIte]; omega
  | 1, _ => simp only [T, ↓reduceIte]; omega
  | 2, _ => simp only [T, ↓reduceIte]; omega
  | 3, _ => simp only [T, ↓reduceIte]; omega


theorem tsplit_one (p : Nat → Int) (y : Nat) : tsplit p y 1 = sep p - tsplit p y 0 := by
  simp only [tsplit, ↓reduceIte, Nat.one_ne_zero]

macro "tcap" : tactic =>
  `(tactic| simp only [T, capU, capV, capW, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd,
      Nat.reduceEqDiff, Nat.succ_ne_self, Nat.one_ne_zero])

/-- The triple laws have the observed pair tables as marginals. -/
theorem T_marginals (p : Nat → Int) (D : Int) (h : IsPairData p D) (y b : Nat) (hy : y < 2)
    (hb : b < 2) :
    T p y 0 b + T p y 2 b = p (4 * y + b) ∧ T p y 1 b + T p y 3 b = p (4 * y + 2 + b) ∧
    T p y 0 b + T p y 1 b = p (4 * (2 + y) + b) ∧
    T p y 2 b + T p y 3 b = p (4 * (2 + y) + 2 + b) := by
  pd_unpack h
  match y, hy, b, hb with
  | 0, _, 0, _ => refine ⟨?_, ?_, ?_, ?_⟩ <;> tcap <;> omega
  | 0, _, 1, _ => refine ⟨?_, ?_, ?_, ?_⟩ <;> tcap <;> omega
  | 1, _, 0, _ => refine ⟨?_, ?_, ?_, ?_⟩ <;> tcap <;> omega
  | 1, _, 1, _ => refine ⟨?_, ?_, ?_, ?_⟩ <;> tcap <;> omega

/-- Both triples have the same `(A0, A1)` marginal. -/
theorem T_separator_agree (p : Nat → Int) (D : Int) (h : IsPairData p D) (s : Nat)
    (hs : s < 4) : T p 1 s 0 + T p 1 s 1 = sq p s := by
  pd_unpack h
  have e0 := tsplit_one p 0
  have e1 := tsplit_one p 1
  match s, hs with
  | 0, _ => simp only [sq]; tcap; omega
  | 1, _ => simp only [sq]; tcap; omega
  | 2, _ => simp only [sq]; tcap; omega
  | 3, _ => simp only [sq]; tcap; omega


/-- Conditional gluing, summed over the right factor: no division, the vanishing case is
handled by nonnegativity. -/
theorem glue_sum_right (A A' B0 B1 q M : Int) (hA : 0 ≤ A) (hA' : 0 ≤ A') (hq : A + A' = q)
    (hB : B0 + B1 = q) : A * B0 * M + A * B1 * M = (if q = 0 then 1 else q) * M * A := by
  by_cases h0 : q = 0
  · have : A = 0 := by omega
    subst this
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
  · rw [if_neg h0, ← Int.add_mul, ← Int.mul_add, hB, Int.mul_comm A q, Int.mul_assoc,
      Int.mul_assoc, Int.mul_comm A M]

theorem glue_sum_left (A0 A1 B B' q M : Int) (hB : 0 ≤ B) (hB' : 0 ≤ B') (hq : B + B' = q)
    (hA : A0 + A1 = q) : A0 * B * M + A1 * B * M = (if q = 0 then 1 else q) * M * B := by
  rw [Int.mul_comm A0 B, Int.mul_comm A1 B]
  exact glue_sum_right B B' A0 A1 q M hB hB' hq hA

theorem qq_pos (p : Nat → Int) (D : Int) (h : IsPairData p D) (hf : FacetsHold p D) (s : Nat)
    (hs : s < 4) : 0 < qq p s := by
  have a := T_nonneg p D h hf 0 s 0 (by decide) hs (by decide)
  have b := T_nonneg p D h hf 0 s 1 (by decide) hs (by decide)
  unfold qq
  split <;> simp only [sq] at * <;> omega

theorem Kscale_pos (p : Nat → Int) (D : Int) (h : IsPairData p D) (hf : FacetsHold p D) :
    0 < Kscale p :=
  Int.mul_pos (Int.mul_pos (Int.mul_pos (qq_pos p D h hf 0 (by decide))
    (qq_pos p D h hf 1 (by decide))) (qq_pos p D h hf 2 (by decide)))
    (qq_pos p D h hf 3 (by decide))

theorem Mrest_pos (p : Nat → Int) (D : Int) (h : IsPairData p D) (hf : FacetsHold p D)
    (s : Nat) (hs : s < 4) : 0 < Mrest p s := by
  have q0 := qq_pos p D h hf 0 (by decide)
  have q1 := qq_pos p D h hf 1 (by decide)
  have q2 := qq_pos p D h hf 2 (by decide)
  have q3 := qq_pos p D h hf 3 (by decide)
  match s, hs with
  | 0, _ => exact Int.mul_pos (Int.mul_pos q1 q2) q3
  | 1, _ => exact Int.mul_pos (Int.mul_pos q0 q2) q3
  | 2, _ => exact Int.mul_pos (Int.mul_pos q0 q1) q3
  | 3, _ => exact Int.mul_pos (Int.mul_pos q0 q1) q2

theorem qq_Mrest (p : Nat → Int) (s : Nat) (hs : s < 4) : qq p s * Mrest p s = Kscale p := by
  match s, hs with
  | 0, _ => simp only [Mrest, Kscale, ↓reduceIte, Int.mul_assoc]
  | 1, _ => simp only [Mrest, Kscale, ↓reduceIte, Nat.one_ne_zero, Int.mul_assoc, Int.mul_left_comm]
  | 2, _ => simp only [Mrest, Kscale, ↓reduceIte, Nat.reduceEqDiff, Int.mul_assoc, Int.mul_left_comm]
  | 3, _ => simp only [Mrest, Kscale, ↓reduceIte, Nat.reduceEqDiff, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem glue_nonneg (p : Nat → Int) (D : Int) (h : IsPairData p D) (hf : FacetsHold p D)
    (m : Nat) : 0 ≤ glue p m := by
  simp only [glue, Wf]
  have hs : m % 4 < 4 := Nat.mod_lt _ (by decide)
  exact Int.mul_nonneg (Int.mul_nonneg
    (T_nonneg p D h hf 0 _ _ (by decide) hs (Nat.mod_lt _ (by decide)))
    (T_nonneg p D h hf 1 _ _ (by decide) hs (Nat.mod_lt _ (by decide))))
    (Int.le_of_lt (Mrest_pos p D h hf _ hs))

/-- Summing the glued weight over `B1` returns the left triple, scaled. -/
theorem glue_marg_b1 (p : Nat → Int) (D : Int) (h : IsPairData p D) (hf : FacetsHold p D)
    (s b : Nat) (hs : s < 4) (hb : b < 2) :
    Wf p s b 0 + Wf p s b 1 = Kscale p * T p 0 s b := by
  have a0 := T_nonneg p D h hf 0 s 0 (by decide) hs (by decide)
  have a1 := T_nonneg p D h hf 0 s 1 (by decide) hs (by decide)
  have hq := T_separator_agree p D h s hs
  simp only [Wf]
  have key : ∀ A A', 0 ≤ A → 0 ≤ A' → A + A' = sq p s →
      A * T p 1 s 0 * Mrest p s + A * T p 1 s 1 * Mrest p s = Kscale p * A := by
    intro A A' hA hA' hAA
    rw [glue_sum_right A A' _ _ (sq p s) _ hA hA' hAA hq, ← qq_Mrest p s hs]
    simp only [qq]
  match b, hb with
  | 0, _ => exact key _ _ a0 a1 rfl
  | 1, _ => exact key _ _ a1 a0 (by simp only [sq]; omega)

/-- Summing the glued weight over `B0` returns the right triple, scaled. -/
theorem glue_marg_b0 (p : Nat → Int) (D : Int) (h : IsPairData p D) (hf : FacetsHold p D)
    (s b : Nat) (hs : s < 4) (hb : b < 2) :
    Wf p s 0 b + Wf p s 1 b = Kscale p * T p 1 s b := by
  have a0 := T_nonneg p D h hf 1 s 0 (by decide) hs (by decide)
  have a1 := T_nonneg p D h hf 1 s 1 (by decide) hs (by decide)
  have hq := T_separator_agree p D h s hs
  simp only [Wf]
  have key : ∀ B B', 0 ≤ B → 0 ≤ B' → B + B' = sq p s →
      T p 0 s 0 * B * Mrest p s + T p 0 s 1 * B * Mrest p s = Kscale p * B := by
    intro B B' hB hB' hBB
    rw [glue_sum_left _ _ B B' (sq p s) _ hB hB' hBB rfl, ← qq_Mrest p s hs]
    simp only [qq]
  match b, hb with
  | 0, _ => exact key _ _ a0 a1 hq
  | 1, _ => exact key _ _ a1 a0 (by omega)


/-- The glued law, at scale `Kscale p`, has the pair data as marginals. -/
theorem glue_extends (p : Nat → Int) (D : Int) (h : IsPairData p D) (hf : FacetsHold p D) :
    ∀ i, i < 16 → proj (glue p) i = Kscale p * p i := by
  intro i hi
  match i, hi with
  | 0, _ =>
    rw [(proj_cells (glue p)).1]
    have g1 := glue_marg_b1 p D h hf 0 0 (by decide) (by decide)
    have g2 := glue_marg_b1 p D h hf 2 0 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 0 0 (by decide) (by decide)).1
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 1, _ =>
    rw [(proj_cells (glue p)).2.1]
    have g1 := glue_marg_b1 p D h hf 0 1 (by decide) (by decide)
    have g2 := glue_marg_b1 p D h hf 2 1 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 0 1 (by decide) (by decide)).1
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 2, _ =>
    rw [(proj_cells (glue p)).2.2.1]
    have g1 := glue_marg_b1 p D h hf 1 0 (by decide) (by decide)
    have g2 := glue_marg_b1 p D h hf 3 0 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 0 0 (by decide) (by decide)).2.1
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 3, _ =>
    rw [(proj_cells (glue p)).2.2.2.1]
    have g1 := glue_marg_b1 p D h hf 1 1 (by decide) (by decide)
    have g2 := glue_marg_b1 p D h hf 3 1 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 0 1 (by decide) (by decide)).2.1
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 4, _ =>
    rw [(proj_cells (glue p)).2.2.2.2.1]
    have g1 := glue_marg_b0 p D h hf 0 0 (by decide) (by decide)
    have g2 := glue_marg_b0 p D h hf 2 0 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 1 0 (by decide) (by decide)).1
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 5, _ =>
    rw [(proj_cells (glue p)).2.2.2.2.2.1]
    have g1 := glue_marg_b0 p D h hf 0 1 (by decide) (by decide)
    have g2 := glue_marg_b0 p D h hf 2 1 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 1 1 (by decide) (by decide)).1
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 6, _ =>
    rw [(proj_cells (glue p)).2.2.2.2.2.2.1]
    have g1 := glue_marg_b0 p D h hf 1 0 (by decide) (by decide)
    have g2 := glue_marg_b0 p D h hf 3 0 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 1 0 (by decide) (by decide)).2.1
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 7, _ =>
    rw [(proj_cells (glue p)).2.2.2.2.2.2.2.1]
    have g1 := glue_marg_b0 p D h hf 1 1 (by decide) (by decide)
    have g2 := glue_marg_b0 p D h hf 3 1 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 1 1 (by decide) (by decide)).2.1
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 8, _ =>
    rw [(proj_cells (glue p)).2.2.2.2.2.2.2.2.1]
    have g1 := glue_marg_b1 p D h hf 0 0 (by decide) (by decide)
    have g2 := glue_marg_b1 p D h hf 1 0 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 0 0 (by decide) (by decide)).2.2.1
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 9, _ =>
    rw [(proj_cells (glue p)).2.2.2.2.2.2.2.2.2.1]
    have g1 := glue_marg_b1 p D h hf 0 1 (by decide) (by decide)
    have g2 := glue_marg_b1 p D h hf 1 1 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 0 1 (by decide) (by decide)).2.2.1
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 10, _ =>
    rw [(proj_cells (glue p)).2.2.2.2.2.2.2.2.2.2.1]
    have g1 := glue_marg_b1 p D h hf 2 0 (by decide) (by decide)
    have g2 := glue_marg_b1 p D h hf 3 0 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 0 0 (by decide) (by decide)).2.2.2
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 11, _ =>
    rw [(proj_cells (glue p)).2.2.2.2.2.2.2.2.2.2.2.1]
    have g1 := glue_marg_b1 p D h hf 2 1 (by decide) (by decide)
    have g2 := glue_marg_b1 p D h hf 3 1 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 0 1 (by decide) (by decide)).2.2.2
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 12, _ =>
    rw [(proj_cells (glue p)).2.2.2.2.2.2.2.2.2.2.2.2.1]
    have g1 := glue_marg_b0 p D h hf 0 0 (by decide) (by decide)
    have g2 := glue_marg_b0 p D h hf 1 0 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 1 0 (by decide) (by decide)).2.2.1
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 13, _ =>
    rw [(proj_cells (glue p)).2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have g1 := glue_marg_b0 p D h hf 0 1 (by decide) (by decide)
    have g2 := glue_marg_b0 p D h hf 1 1 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 1 1 (by decide) (by decide)).2.2.1
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 14, _ =>
    rw [(proj_cells (glue p)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have g1 := glue_marg_b0 p D h hf 2 0 (by decide) (by decide)
    have g2 := glue_marg_b0 p D h hf 3 0 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 1 0 (by decide) (by decide)).2.2.2
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | 15, _ =>
    rw [(proj_cells (glue p)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    have g1 := glue_marg_b0 p D h hf 2 1 (by decide) (by decide)
    have g2 := glue_marg_b0 p D h hf 3 1 (by decide) (by decide)
    have t := congrArg (Kscale p * ·) (T_marginals p D h 1 1 (by decide) (by decide)).2.2.2
    simp only [Int.mul_add, Nat.reduceMul, Nat.reduceAdd] at t
    simp only [glue, Nat.reduceMod, Nat.reduceDiv]
    omega
  | n + 16, hn => exact absurd hn (by omega)

/-- Fine's theorem for 2x2 binary pair data, over rational joint laws: a joint law exists
exactly when all eight CHSH facets are at most 2 (scaled: `2 D`). -/
theorem fine_converse (p : Nat → Int) (D : Int) (h : IsPairData p D) :
    JointExt p ↔ FacetsHold p D :=
  ⟨facets_of_jointExt p D h, fun hf => ⟨Kscale p, Kscale_pos p D h hf, glue p,
    fun m _ => glue_nonneg p D h hf m, glue_extends p D h hf⟩⟩

/-- First facet above `2 D`, searched in the order of `facetMasks`. -/
def firstViolation (p : Nat → Int) (D : Int) : Option Nat :=
  facetMasks.find? (fun mask => decide (2 * D < facet p mask))

/-- If the two separator intervals do not meet, the search returns a facet above `2 D`. -/
theorem violation_of_disjoint (p : Nat → Int) (D : Int) (h : IsPairData p D)
    (hd : ¬ (Lo p 0 ≤ Hi p 1 ∧ Lo p 1 ≤ Hi p 0)) :
    ∃ mask, firstViolation p D = some mask ∧ mask ∈ facetMasks ∧ 2 * D < facet p mask := by
  cases hfv : firstViolation p D with
  | none =>
    exfalso
    apply hd
    apply (separator_iff_facets p D h).2
    intro mask hm
    have := List.find?_eq_none.mp hfv mask hm
    simp only [decide_eq_true_eq] at this
    omega
  | some mask =>
    refine ⟨mask, rfl, List.mem_of_find?_eq_some hfv, ?_⟩
    have := List.find?_some hfv
    simpa only [decide_eq_true_eq] using this


/-! ### Fixtures for the Fine converse -/

/-- Zero-cocycle blindness: the PR box passes the overlap test (no-signalling, which is
`delta0 e = 0`) and is strongly contextual with no joint law. -/
theorem zero_cocycle_blind : IsPairData prBox 2 ∧
    (¬ ∃ g, g ∈ List.range 16 ∧ Supported (List.range 16) bellInc prBox g) ∧ ¬ JointExt prBox :=
  ⟨pr_is_pair_data, pr_strongly_contextual, fun hj => by
    have := (fine_converse prBox 2 pr_is_pair_data).mp hj 8 (by decide)
    revert this; decide⟩

/-- All eight PR variants: pair data, facet value 4 (scaled: 8), no joint law. -/
theorem pr_variants_no_joint : ∀ mask, mask ∈ facetMasks →
    IsPairData (prVariant mask) 2 ∧ facet (prVariant mask) mask = 8 ∧ ¬ JointExt (prVariant mask) := by
  intro mask hm
  have hp : IsPairData (prVariant mask) 2 := by
    simp only [facetMasks, List.mem_cons, List.mem_nil_iff, or_false] at hm
    unfold IsPairData
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hf : facet (prVariant mask) mask = 8 := by
    simp only [facetMasks, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨hp, hf, fun hj => ?_⟩
  have := (fine_converse _ 2 hp).mp hj mask hm
  omega

/-- Visibility 3/5 (CHSH 12/5): every assignment is supported, yet there is no joint law. -/
theorem iso35_full_support_no_joint : IsPairData iso35 20 ∧
    (∀ g, g ∈ List.range 16 → Supported (List.range 16) bellInc iso35 g) ∧
    facet iso35 8 = 48 ∧ ¬ JointExt iso35 := by
  have hp : IsPairData iso35 20 := by unfold IsPairData; decide
  refine ⟨hp, by unfold Supported; decide, by decide, fun hj => ?_⟩
  have := (fine_converse iso35 20 hp).mp hj 8 (by decide)
  revert this; decide

/-- Uniform data: the constructed separator is 0, the glued law at scale 4 has a zero weight,
and the uniform law is a second extension at the same scale, so extensions are not unique. -/
theorem uniform_nonunique_extension : IsPairData uniform 4 ∧ sep uniform = 0 ∧
    Kscale uniform = 4 ∧ (∀ i, i < 16 → proj (fun _ => 1) i = 4 * uniform i) ∧
    glue uniform 0 = 0 := by
  refine ⟨by unfold IsPairData; decide, by decide, by decide, by unfold proj; decide, by decide⟩

end WitnessedDifference.ContextualityBeyondChsh
