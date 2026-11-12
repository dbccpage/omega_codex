import WitnessedDifference.FiniteHermitianization

/-!
# Fusion rings and the pentagon: Z2 associators, gauge transport, Ising fusion laws

Sources. PFP (proposal_fidelity_protocol_pfp) at revision
`8050c66900899771766f33e8f5fdd200b7dd9120`: `code/rust/core_fusion_categories/src/fusion_category.rs`
(the pentagon convention, the gauge action, and the tests
`the_two_associators_of_z2_satisfy_the_pentagon_and_nothing_else_does` and
`the_pentagon_defect_reports_the_first_tuple_and_both_sides`),
`code/rust/core_fusion_categories/src/fusion_ring.rs` (the ring laws and the Ising table)
and `code/rust/tests/core_majorana/majorana_parity_algebra.rs` (the Ising table mutants and
the sigma path counts). TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`:
`code/rust/quality/category_homology/proofs/CategoryReplay.lean` (`gaugeFactor`,
`gauge_nonzero`, `gauge_undo`, `gauge_composition`, `pentagon_transport`,
`dimension_product_transport`, stated there over a Mathlib field and closed by
`field_simp`). This module is a Lean 4.33 core-only reconstruction from the statements,
not a copy. The exact cyclotomic checks of the pinned anyon data, the Frobenius-Perron
dimensions and the perturbation census are in `scripts/check_fusion_pentagon.py`.

Layer: formal distinction (which scalar associators solve the pentagon on the Z2 fusion
ring) together with a structural obstruction (the pentagon is invariant under vertex
gauge, so the invariant product of two F-entries separates the two solutions). It is not
a classification of fusion categories, not a statement about any material, and not an
operational specification or a performed witnessing.

Conventions (those of `fusion_category.rs`). `F a b c d e f` is `[F^{abc}_d]_{ef}`, the
coefficient of `|a (b c)_f; d>` in `|(a b)_e c; d>`; data are expected to vanish off the
admissible labels. The pentagon at the nine labels `(a, b, c, d, e, f, g, k, l)` is
`[F^{fcd}_e]_{gl} [F^{abl}_e]_{fk} = sum_h [F^{abc}_g]_{fh} [F^{ahd}_e]_{gk} [F^{bcd}_k]_{hl}`
(`pentL`, `pentR`, `PentagonAt`, `Pentagon`); a gauge `u` multiplies `[F^{abc}_d]_{ef}`
by `u^{ab}_e u^{ec}_d / (u^{bc}_f u^{af}_d)` (`gaugeF`).

Content.
* Fusion tables over `Nat` (`Table`) with the laws of `fusion_ring.rs`: unit,
  commutativity, associativity, duality and Frobenius reciprocity. The Ising and
  Fibonacci tables satisfy all of them (`ising_laws`, `fibonacci_laws`); the three source
  mutants of the Ising table each fail first at the named law: the laws checked before it
  hold, later laws may fail too (`ising_unit_mutant`, `ising_comm_mutant`,
  `ising_assoc_mutant`, the last with the two associativity counts 1 and 0 at
  `(sigma, sigma, psi)` with outcome the unit, label `0`); the doubled table
  `x x x = 2 * 1` is a unital, commutative, associative table with no dual
  (`doubled_no_dual`). For every `m` the fusion paths of `2m + 2` copies of sigma are
  `(2^m, 0, 2^m)` and of `2m + 1` copies `(0, 2^m, 0)` (`ising_sigma_paths`).
* The Z2 associators. `z2F ω` is the scalar F-data on the Z2 ring (`N_{ab}^c = 1` iff
  `c = a + b`) with `F^{111}_1 = ω` and every other admissible entry `1`. Over `Int` and over
  the constructive rationals `Q`, the pentagon holds iff `ω * ω = 1`
  (`z2_pentagon_iff_int`, `z2_pentagon_iff_q`), so exactly for `ω = 1` and `ω = -1`
  (`z2_pentagon_solutions_int`, `z2_pentagon_solutions_q`). For every `ω`, the only
  pentagon tuple that can fail is `(1,1,1,1,0,0,1,1,0)`, with left side `1` and right side
  `ω * ω` (`z2_defect_iff_int`, `z2_defect_sides_int`); at `ω = 3` the sides are `1` and `9`,
  the source's defect (`z2_omega_three_defect`). The reduction is decided over all `2^9`
  label tuples in monomial form (`z2_monomial_census`), not sampled.
* Gauge transport over `Q`, by clearing denominators: `gaugeFactor a b c d = a b / (c d)` is
  nonzero for nonzero arguments (`gaugeFactor_ne_zero`), is undone by the swapped factor
  (`gauge_undo`), is multiplicative (`gauge_composition`), and the factors of the two sides
  of every pentagon term agree (`pentagon_transport`). Hence for every rank `n`, every F-data
  and every nowhere-zero gauge, both sides of every pentagon tuple are multiplied by the
  same nonzero factor (`gauge_pentL`, `gauge_pentR`), and the gauged data satisfy the
  pentagon iff the original data do (`pentagon_gauge_iff`). The product of two F-entries
  with a common pair of gauge legs is invariant (`dimension_product_transport`); on Z2 the
  product `F^{111}_1 F^{101}_0` is gauge invariant and equals `ω`
  (`z2_gauge_invariant_product`), so a gauge that keeps `F^{101}_0 = 1` keeps `ω`
  (`z2_normalized_gauge_keeps_omega`), and no gauge `u` at all carries `z2F 1` to `z2F (-1)`
  (`z2_two_associators_distinct`, since `F^{101}_0 = 1` on both sides).

Admissions: `S0_lean_core_host`; the chosen carriers (labels `Fin n`, multiplicities `Nat`,
scalars `Int` and the `Q` of `FiniteHermitianization`); the conventions of the source for
F-symbols, the pentagon and the gauge action; F-data vanishing off admissible labels is
the data's responsibility (the Z2 data are built that way); in the rank-`n` transport
gauges are nowhere zero on all label triples (values off the vertices do not enter); the
Z2 statements name only the legs they read. Over `Q`, `0⁻¹ = 0`.

Restated: (1) the source test samples `ω ∈ {1, -1, 2, 0, 3}`; here `Pentagon (z2F ω) ↔ ω * ω = 1`
holds for every `ω` in `Int` and `Q`, and the single possible defect tuple is decided over all
`2^9` tuples. (2) TFQM's `pentagon_transport` assumes `u4, ..., u10` nonzero; only `u7, u8, u9,
u10` are needed (with `0⁻¹ = 0` both sides vanish together otherwise), so `u4, u5, u6` are
dropped. TFQM's `gauge_composition` assumes four nonzero arguments; none is needed. The
legacy statements are correct but weaker; the stronger forms here use `0⁻¹ = 0`. (3) The
abstract ten-variable identity is tied to the pentagon: `gauge_pentR` instantiates it at the
gauge legs of each term. (4) The legacy `bounded_cube`, `bounded_fourth`, `admitted_index`,
`charge_*`, `extension_bound` and `common_factor_sum` are budget lemmas and are not carried.

Left out: the classification of all pentagon solutions on Z2 up to gauge (the third
cohomology group), solutions with nonscalar or non-normalised F-data beyond `z2F`, the
hexagon equations, and every rank above 3 for the ring laws; these and the cyclotomic models
are Python checks only. No minimum or bound is claimed.
-/

namespace WitnessedDifference.FusionPentagon

open WitnessedDifference.FiniteHermitianization

set_option synthInstance.maxSize 4096

/-! ## Finite sums over `Fin n` -/

/-- `g 0 + g 1 + ... + g (n - 1)`, folded from the left label. -/
def finSum {α : Type} [Add α] [OfNat α 0] : (n : Nat) → (Fin n → α) → α
  | 0, _ => 0
  | n + 1, g => g 0 + finSum n (fun i => g i.succ)

/-! ## Fusion tables and their laws -/

/-- A fusion table of rank `n`: `T a b c = N_{ab}^c`. Label `0` is the unit. -/
abbrev Table (n : Nat) := Fin n → Fin n → Fin n → Nat

/-- `0 x a = a x 0 = a`. -/
abbrev UnitLaw {n : Nat} (T : Table (n + 1)) : Prop :=
  ∀ a c : Fin (n + 1), T 0 a c = (if c = a then 1 else 0) ∧ T a 0 c = (if c = a then 1 else 0)

/-- `a x b = b x a`. -/
abbrev CommLaw {n : Nat} (T : Table n) : Prop := ∀ a b c : Fin n, T a b c = T b a c

/-- `sum_e N_{ab}^e N_{ec}^d = sum_f N_{bc}^f N_{af}^d`. -/
abbrev AssocLaw {n : Nat} (T : Table n) : Prop :=
  ∀ a b c d : Fin n, finSum n (fun e => T a b e * T e c d) = finSum n (fun f => T b c f * T a f d)

/-- `dual a` is the unique label with `N_{a, dual a}^0 = 1`, the others give `0`, and `dual`
is an involution. -/
abbrev DualLaw {n : Nat} (T : Table (n + 1)) (dual : Fin (n + 1) → Fin (n + 1)) : Prop :=
  ∀ a : Fin (n + 1), T a (dual a) 0 = 1 ∧ (∀ b, b ≠ dual a → T a b 0 = 0) ∧ dual (dual a) = a

/-- Frobenius reciprocity `N_{ab}^c = N_{a* c}^b = N_{c b*}^a`. -/
abbrev RecipLaw {n : Nat} (T : Table n) (dual : Fin n → Fin n) : Prop :=
  ∀ a b c : Fin n, T a b c = T (dual a) c b ∧ T a b c = T c (dual b) a

/-- The Ising fusion rules on `1 = 0, sigma = 1, psi = 2`. -/
def isingTable : Table 3 := fun a b c =>
  match a.val, b.val, c.val with
  | 0, x, y => if x = y then 1 else 0
  | x, 0, y => if x = y then 1 else 0
  | 1, 1, 0 => 1
  | 1, 1, 2 => 1
  | 1, 2, 1 => 1
  | 2, 1, 1 => 1
  | 2, 2, 0 => 1
  | _, _, _ => 0

/-- The Fibonacci fusion rules on `1 = 0, tau = 1`: `tau x tau = 1 + tau`. -/
def fibonacciTable : Table 2 := fun a b c =>
  match a.val, b.val, c.val with
  | 0, x, y => if x = y then 1 else 0
  | x, 0, y => if x = y then 1 else 0
  | _, _, _ => 1

/-- Ising and Fibonacci satisfy every ring law, every label self-dual. -/
theorem ising_laws : UnitLaw isingTable ∧ CommLaw isingTable ∧ AssocLaw isingTable ∧
    DualLaw isingTable id ∧ RecipLaw isingTable id := by decide

theorem fibonacci_laws : UnitLaw fibonacciTable ∧ CommLaw fibonacciTable ∧
    AssocLaw fibonacciTable ∧ DualLaw fibonacciTable id ∧ RecipLaw fibonacciTable id := by
  decide

/-- Source mutant: `1 x sigma = psi`. -/
def isingUnitMutant : Table 3 := fun a b c =>
  if a = 0 ∧ b = 1 then (if c = 2 then 1 else 0) else isingTable a b c

/-- Source mutant: `psi x sigma = 1`. -/
def isingCommMutant : Table 3 := fun a b c =>
  if a = 2 ∧ b = 1 then (if c = 0 then 1 else 0) else isingTable a b c

/-- Source mutant: `sigma x psi = psi x sigma = psi`. -/
def isingAssocMutant : Table 3 := fun a b c =>
  if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then (if c = 2 then 1 else 0) else isingTable a b c

theorem ising_unit_mutant : ¬ UnitLaw isingUnitMutant := by decide

theorem ising_comm_mutant : UnitLaw isingCommMutant ∧ ¬ CommLaw isingCommMutant := by decide

/-- The associativity defect is at `(sigma, sigma, psi)` with outcome the unit (label `0`): the left
bracketing counts `1`, the right `0`. -/
theorem ising_assoc_mutant : UnitLaw isingAssocMutant ∧ CommLaw isingAssocMutant ∧
    ¬ AssocLaw isingAssocMutant ∧
    finSum 3 (fun e => isingAssocMutant 1 1 e * isingAssocMutant e 2 0) = 1 ∧
    finSum 3 (fun f => isingAssocMutant 1 2 f * isingAssocMutant 1 f 0) = 0 := by decide

/-- `x x x = 2 * 1` on rank 2. -/
def doubledTable : Table 2 := fun a b c =>
  match a.val, b.val, c.val with
  | 0, x, y => if x = y then 1 else 0
  | x, 0, y => if x = y then 1 else 0
  | _, _, 0 => 2
  | _, _, _ => 0

/-- The doubled table is a unital commutative associative table without any dual. -/
theorem doubled_no_dual : UnitLaw doubledTable ∧ CommLaw doubledTable ∧
    AssocLaw doubledTable ∧ ∀ dual, ¬ DualLaw doubledTable dual := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro dual h
  have h1 := (h 1).1
  have hcase : ∀ x : Fin 2, doubledTable 1 x 0 ≠ 1 := by decide
  exact hcase (dual 1) h1

/-- Fusion-path counts of `m` copies of the label `w`, by total charge. -/
def paths {n : Nat} (T : Table (n + 1)) (w : Fin (n + 1)) : Nat → Fin (n + 1) → Nat
  | 0 => fun c => if c = 0 then 1 else 0
  | m + 1 => fun c => finSum (n + 1) (fun a => paths T w m a * T a w c)

/-- For every `m`: `2m + 1` sigmas fuse only to sigma, in `2^m` ways; `2m + 2` sigmas fuse to
`1` and to `psi` in `2^m` ways each. -/
theorem ising_sigma_paths (m : Nat) :
    (paths isingTable 1 (2 * m + 1) 0 = 0 ∧ paths isingTable 1 (2 * m + 1) 1 = 2 ^ m ∧
      paths isingTable 1 (2 * m + 1) 2 = 0) ∧
    (paths isingTable 1 (2 * m + 2) 0 = 2 ^ m ∧ paths isingTable 1 (2 * m + 2) 1 = 0 ∧
      paths isingTable 1 (2 * m + 2) 2 = 2 ^ m) := by
  have step : ∀ k (c : Fin 3), paths isingTable 1 (k + 1) c =
      paths isingTable 1 k 0 * isingTable 0 1 c + (paths isingTable 1 k 1 * isingTable 1 1 c +
        (paths isingTable 1 k 2 * isingTable 2 1 c + 0)) := fun _ _ => rfl
  have odd : ∀ m, paths isingTable 1 (2 * m + 2) 0 = 2 ^ m →
      paths isingTable 1 (2 * m + 2) 1 = 0 → paths isingTable 1 (2 * m + 2) 2 = 2 ^ m →
      paths isingTable 1 (2 * m + 3) 0 = 0 ∧ paths isingTable 1 (2 * m + 3) 1 = 2 ^ (m + 1) ∧
        paths isingTable 1 (2 * m + 3) 2 = 0 := by
    intro m h0 h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> rw [step, h0, h1, h2] <;>
      simp [isingTable, Nat.pow_succ] <;> omega
  have even : ∀ m, paths isingTable 1 (2 * m + 1) 0 = 0 →
      paths isingTable 1 (2 * m + 1) 1 = 2 ^ m → paths isingTable 1 (2 * m + 1) 2 = 0 →
      paths isingTable 1 (2 * m + 2) 0 = 2 ^ m ∧ paths isingTable 1 (2 * m + 2) 1 = 0 ∧
        paths isingTable 1 (2 * m + 2) 2 = 2 ^ m := by
    intro m h0 h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> rw [step, h0, h1, h2] <;> simp [isingTable]
  induction m with
  | zero => exact ⟨by decide, by decide⟩
  | succ m ih =>
    have o := odd m ih.2.1 ih.2.2.1 ih.2.2.2
    have e := even (m + 1) o.1 o.2.1 o.2.2
    exact ⟨o, e⟩

/-! ## The pentagon for multiplicity-free scalar F-data -/

section Pentagon

variable {α : Type} [Add α] [Mul α] [OfNat α 0] {n : Nat}

/-- Scalar F-data: `F a b c d e f = [F^{abc}_d]_{ef}`. -/
abbrev FData (α : Type) (n : Nat) := Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → α

/-- `[F^{fcd}_e]_{gl} [F^{abl}_e]_{fk}`. -/
def pentL (F : FData α n) (a b c d e f g k l : Fin n) : α := F f c d e g l * F a b l e f k

/-- `sum_h [F^{abc}_g]_{fh} [F^{ahd}_e]_{gk} [F^{bcd}_k]_{hl}`. -/
def pentR (F : FData α n) (a b c d e f g k l : Fin n) : α :=
  finSum n (fun h => F a b c g f h * F a h d e g k * F b c d k h l)

def PentagonAt (F : FData α n) (a b c d e f g k l : Fin n) : Prop :=
  pentL F a b c d e f g k l = pentR F a b c d e f g k l

def Pentagon (F : FData α n) : Prop := ∀ a b c d e f g k l : Fin n, PentagonAt F a b c d e f g k l

end Pentagon

/-! ## The Z2 associators -/

/-- Admissibility on the Z2 ring: `e = a + b`, `d = e + c`, `f = b + c`, `d = a + f`. -/
def z2Adm (a b c d e f : Fin 2) : Prop := e = a + b ∧ d = e + c ∧ f = b + c ∧ d = a + f

instance (a b c d e f : Fin 2) : Decidable (z2Adm a b c d e f) := by
  unfold z2Adm; infer_instance

/-- `F^{111}_1 = ω`, every other admissible entry `1`, zero off the admissible labels. -/
def z2F {α : Type} [OfNat α 0] [OfNat α 1] (ω : α) : FData α 2 := fun a b c d e f =>
  if z2Adm a b c d e f then (if a = 1 ∧ b = 1 ∧ c = 1 then ω else 1) else 0

/-- The same entry in monomial form: `none` is zero, `some k` is `ω ^ k`. -/
def z2Exp (a b c d e f : Fin 2) : Option Nat :=
  if z2Adm a b c d e f then some (if a = 1 ∧ b = 1 ∧ c = 1 then 1 else 0) else none

def oprod : Option Nat → Option Nat → Option Nat
  | some j, some k => some (j + k)
  | _, _ => none

def otoList : Option Nat → List Nat
  | none => []
  | some k => [k]

/-- Exponents of the monomials of the left side. -/
abbrev lExp (a b c d e f g k l : Fin 2) : List Nat :=
  otoList (oprod (z2Exp f c d e g l) (z2Exp a b l e f k))

def termExp (a b c d e f g k l h : Fin 2) : List Nat :=
  otoList (oprod (oprod (z2Exp a b c g f h) (z2Exp a h d e g k)) (z2Exp b c d k h l))

/-- Exponents of the monomials of the right side (the terms `h = 0`, `h = 1`). -/
abbrev rExp (a b c d e f g k l : Fin 2) : List Nat :=
  termExp a b c d e f g k l 0 ++ (termExp a b c d e f g k l 1 ++ [])

/-- Over all `2^9` tuples the two sides have the same monomials, except at the single tuple
`(1,1,1,1,0,0,1,1,0)`, where they are `ω^0` and `ω^2`. -/
theorem z2_monomial_census :
    (∀ a b c d e f g k l : Fin 2, lExp a b c d e f g k l = rExp a b c d e f g k l ∨
      (a, b, c, d, e, f, g, k, l) = (1, 1, 1, 1, 0, 0, 1, 1, 0)) ∧
    lExp 1 1 1 1 0 0 1 1 0 = [0] ∧ rExp 1 1 1 1 0 0 1 1 0 = [2] := by decide

section IntEval

def monoI (ω : Int) : Nat → Int
  | 0 => 1
  | k + 1 => ω * monoI ω k

def evalOI (ω : Int) : Option Nat → Int
  | none => 0
  | some k => monoI ω k

def evalLI (ω : Int) : List Nat → Int
  | [] => 0
  | k :: ks => monoI ω k + evalLI ω ks

theorem monoI_add (ω : Int) (j k : Nat) : monoI ω (j + k) = monoI ω j * monoI ω k := by
  induction j with
  | zero => simp [monoI]
  | succ j ih => rw [Nat.succ_add, monoI, monoI, ih, Int.mul_assoc]

theorem evalOI_oprod (ω : Int) (x y : Option Nat) :
    evalOI ω (oprod x y) = evalOI ω x * evalOI ω y := by
  cases x <;> cases y <;> simp [oprod, evalOI, monoI_add]

theorem evalLI_otoList (ω : Int) (x : Option Nat) : evalLI ω (otoList x) = evalOI ω x := by
  cases x <;> simp [otoList, evalLI, evalOI]

theorem evalLI_append (ω : Int) (xs ys : List Nat) :
    evalLI ω (xs ++ ys) = evalLI ω xs + evalLI ω ys := by
  induction xs with
  | nil => simp [evalLI]
  | cons x xs ih => simp [evalLI, ih, Int.add_assoc]

theorem z2F_evalI (ω : Int) (a b c d e f : Fin 2) :
    z2F ω a b c d e f = evalOI ω (z2Exp a b c d e f) := by
  unfold z2F z2Exp
  split
  · split <;> simp [evalOI, monoI]
  · rfl

theorem pentL_evalI (ω : Int) (a b c d e f g k l : Fin 2) :
    pentL (z2F ω) a b c d e f g k l = evalLI ω (lExp a b c d e f g k l) := by
  simp only [pentL, lExp, evalLI_otoList, evalOI_oprod, z2F_evalI]

theorem pentR_evalI (ω : Int) (a b c d e f g k l : Fin 2) :
    pentR (z2F ω) a b c d e f g k l = evalLI ω (rExp a b c d e f g k l) := by
  simp only [pentR, rExp, termExp, finSum, evalLI_append, evalLI_otoList, evalOI_oprod,
    z2F_evalI, evalLI, Fin.succ_zero_eq_one]

/-- The Z2 pentagon at one tuple, for every integer `ω`: it can fail only at
`(1,1,1,1,0,0,1,1,0)`, and holds there iff `ω * ω = 1`. -/
theorem z2_pentagonAt_iff_int (ω : Int) (a b c d e f g k l : Fin 2) :
    PentagonAt (z2F ω) a b c d e f g k l ↔
      ((a, b, c, d, e, f, g, k, l) = (1, 1, 1, 1, 0, 0, 1, 1, 0) → ω * ω = 1) := by
  unfold PentagonAt
  rw [pentL_evalI, pentR_evalI]
  rcases z2_monomial_census.1 a b c d e f g k l with h | h
  · rw [h]
    refine ⟨fun _ ht => ?_, fun _ => rfl⟩
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ht
    rw [z2_monomial_census.2.1, z2_monomial_census.2.2] at h
    cases h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rw [z2_monomial_census.2.1, z2_monomial_census.2.2]
    simp only [evalLI, monoI, Int.mul_one, Int.add_zero]
    exact ⟨fun h _ => h.symm, fun h => (h trivial).symm⟩

/-- For every integer `ω` the only tuple at which the Z2 pentagon can fail is
`(1,1,1,1,0,0,1,1,0)`, and it fails there iff `ω * ω ≠ 1`. -/
theorem z2_defect_iff_int (ω : Int) (a b c d e f g k l : Fin 2) :
    ¬ PentagonAt (z2F ω) a b c d e f g k l ↔
      (a, b, c, d, e, f, g, k, l) = (1, 1, 1, 1, 0, 0, 1, 1, 0) ∧ ω * ω ≠ 1 := by
  rw [z2_pentagonAt_iff_int]
  constructor
  · intro hn
    match decEq (a, b, c, d, e, f, g, k, l) ((1, 1, 1, 1, 0, 0, 1, 1, 0) :
        Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) with
    | isTrue ht => exact ⟨ht, fun hw => hn (fun _ => hw)⟩
    | isFalse ht => exact absurd (fun h => absurd h ht) hn
  · intro ⟨ht, hw⟩ hn
    exact hw (hn ht)

/-- The two sides at the defect tuple are `1` and `ω * ω`. -/
theorem z2_defect_sides_int (ω : Int) :
    pentL (z2F ω) 1 1 1 1 0 0 1 1 0 = 1 ∧ pentR (z2F ω) 1 1 1 1 0 0 1 1 0 = ω * ω := by
  rw [pentL_evalI, pentR_evalI, z2_monomial_census.2.1, z2_monomial_census.2.2]
  simp [evalLI, monoI]

/-- The source fixture `ω = 3`: one defect, left side `1`, right side `9`. -/
theorem z2_omega_three_defect :
    ¬ PentagonAt (z2F (3 : Int)) 1 1 1 1 0 0 1 1 0 ∧
      pentL (z2F (3 : Int)) 1 1 1 1 0 0 1 1 0 = 1 ∧ pentR (z2F (3 : Int)) 1 1 1 1 0 0 1 1 0 = 9 :=
  ⟨(z2_defect_iff_int 3 1 1 1 1 0 0 1 1 0).2 ⟨rfl, by decide⟩, (z2_defect_sides_int 3).1,
    (z2_defect_sides_int 3).2⟩

/-- Over `Int`, the Z2 pentagon is the single equation `ω * ω = 1`. -/
theorem z2_pentagon_iff_int (ω : Int) : Pentagon (z2F ω) ↔ ω * ω = 1 :=
  ⟨fun h => (z2_pentagonAt_iff_int ω 1 1 1 1 0 0 1 1 0).1 (h 1 1 1 1 0 0 1 1 0) rfl,
    fun h a b c d e f g k l => (z2_pentagonAt_iff_int ω a b c d e f g k l).2 (fun _ => h)⟩

theorem int_mul_self_eq_one (ω : Int) : ω * ω = 1 ↔ ω = 1 ∨ ω = -1 := by
  constructor
  · intro h
    have hn : ω.natAbs * ω.natAbs = 1 := by
      have := @Int.natAbs_mul_self ω
      rw [h] at this
      exact Int.ofNat.inj this
    have h1 : ω.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hn
    rcases Int.natAbs_eq ω with h2 | h2
    · left; rw [h2, h1]; rfl
    · right; rw [h2, h1]; rfl
  · intro h
    rcases h with rfl | rfl <;> decide

/-- The two integer associators of Z2: `ω = 1` (trivial) and `ω = -1` (semion). -/
theorem z2_pentagon_solutions_int (ω : Int) : Pentagon (z2F ω) ↔ ω = 1 ∨ ω = -1 := by
  rw [z2_pentagon_iff_int, int_mul_self_eq_one]

end IntEval

section QEval

def monoQ (ω : Q) : Nat → Q
  | 0 => 1
  | k + 1 => ω * monoQ ω k

def evalOQ (ω : Q) : Option Nat → Q
  | none => 0
  | some k => monoQ ω k

def evalLQ (ω : Q) : List Nat → Q
  | [] => 0
  | k :: ks => monoQ ω k + evalLQ ω ks

theorem monoQ_add (ω : Q) (j k : Nat) : monoQ ω (j + k) = monoQ ω j * monoQ ω k := by
  induction j with
  | zero => simp [monoQ, Q.one_mul]
  | succ j ih => rw [Nat.succ_add, monoQ, monoQ, ih, Q.mul_assoc]

theorem evalOQ_oprod (ω : Q) (x y : Option Nat) :
    evalOQ ω (oprod x y) = evalOQ ω x * evalOQ ω y := by
  cases x <;> cases y <;> simp [oprod, evalOQ, monoQ_add, Q.zero_mul, Q.mul_zero]

theorem z2F_evalQ (ω : Q) (a b c d e f : Fin 2) :
    z2F ω a b c d e f = evalOQ ω (z2Exp a b c d e f) := by
  unfold z2F z2Exp
  split
  · split <;> simp [evalOQ, monoQ, Q.mul_one]
  · rfl

theorem evalLQ_otoList (ω : Q) (x : Option Nat) : evalLQ ω (otoList x) = evalOQ ω x := by
  cases x <;> simp [otoList, evalLQ, evalOQ, Q.add_zero]

theorem evalLQ_append (ω : Q) (xs ys : List Nat) :
    evalLQ ω (xs ++ ys) = evalLQ ω xs + evalLQ ω ys := by
  induction xs with
  | nil => simp [evalLQ, Q.zero_add]
  | cons x xs ih => simp [evalLQ, ih, Q.add_assoc]

theorem z2_pentagonAt_iff_q (ω : Q) (a b c d e f g k l : Fin 2) :
    PentagonAt (z2F ω) a b c d e f g k l ↔
      ((a, b, c, d, e, f, g, k, l) = (1, 1, 1, 1, 0, 0, 1, 1, 0) → ω * ω = 1) := by
  unfold PentagonAt
  have hL : pentL (z2F ω) a b c d e f g k l = evalLQ ω (lExp a b c d e f g k l) := by
    simp only [pentL, lExp, evalLQ_otoList, evalOQ_oprod, z2F_evalQ]
  have hR : pentR (z2F ω) a b c d e f g k l = evalLQ ω (rExp a b c d e f g k l) := by
    simp only [pentR, rExp, termExp, finSum, evalLQ_append, evalLQ_otoList, evalOQ_oprod,
      z2F_evalQ, evalLQ, Fin.succ_zero_eq_one]
  rw [hL, hR]
  rcases z2_monomial_census.1 a b c d e f g k l with h | h
  · rw [h]
    refine ⟨fun _ ht => ?_, fun _ => rfl⟩
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := ht
    rw [z2_monomial_census.2.1, z2_monomial_census.2.2] at h
    cases h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rw [z2_monomial_census.2.1, z2_monomial_census.2.2]
    simp only [evalLQ, monoQ, Q.mul_one, Q.add_zero]
    exact ⟨fun h _ => h.symm, fun h => (h trivial).symm⟩

/-- Over the constructive rationals, the Z2 pentagon is the single equation `ω * ω = 1`. -/
theorem z2_pentagon_iff_q (ω : Q) : Pentagon (z2F ω) ↔ ω * ω = 1 :=
  ⟨fun h => (z2_pentagonAt_iff_q ω 1 1 1 1 0 0 1 1 0).1 (h 1 1 1 1 0 0 1 1 0) rfl,
    fun h a b c d e f g k l => (z2_pentagonAt_iff_q ω a b c d e f g k l).2 (fun _ => h)⟩

theorem q_mul_self_eq_one (ω : Q) : ω * ω = 1 ↔ ω = 1 ∨ ω = -1 := by
  constructor
  · intro h
    have hz : (ω - 1) * (ω + 1) = 0 := by
      have e : (ω - 1) * (ω + 1) = ω * ω - 1 := by rat_ring
      rw [e, h, Q.sub_self]
    rcases Q.mul_eq_zero.1 hz with h1 | h1
    · exact Or.inl (Q.eq_of_sub_eq_zero h1)
    · right
      have e : ω = (ω + 1) + -1 := by rat_ring
      rw [e, h1, Q.zero_add]
  · intro h
    rcases h with rfl | rfl
    · exact Q.one_mul 1
    · rw [Q.neg_mul, Q.mul_neg, Q.neg_neg, Q.one_mul]

/-- The two rational associators of Z2: `ω = 1` and `ω = -1`. -/
theorem z2_pentagon_solutions_q (ω : Q) : Pentagon (z2F ω) ↔ ω = 1 ∨ ω = -1 := by
  rw [z2_pentagon_iff_q, q_mul_self_eq_one]

end QEval

/-! ## Gauge transport over `Q` -/

/-- `a b / (c d)`. -/
def gaugeFactor (a b c d : Q) : Q := a * b * (c * d)⁻¹

theorem q_inv_ne_zero {a : Q} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have := Q.mul_inv_cancel a ha
  rw [h, Q.mul_zero] at this
  exact absurd this (by decide)

theorem gaugeFactor_ne_zero {a b c d : Q} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) : gaugeFactor a b c d ≠ 0 :=
  Q.mul_ne_zero (Q.mul_ne_zero ha hb) (q_inv_ne_zero (Q.mul_ne_zero hc hd))

/-- `x * x⁻¹` cancels inside a product. -/
theorem q_cancel {x : Q} (hx : x ≠ 0) (y : Q) : y * (x * x⁻¹) = y := by
  rw [Q.mul_inv_cancel x hx, Q.mul_one]

theorem gauge_undo {a b c d : Q} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (x : Q) : gaugeFactor c d a b * (gaugeFactor a b c d * x) = x := by
  unfold gaugeFactor
  have e : c * d * (a * b)⁻¹ * (a * b * (c * d)⁻¹ * x) =
      x * ((a * b) * (a * b)⁻¹) * ((c * d) * (c * d)⁻¹) := by rat_ring
  rw [e, Q.mul_inv_cancel _ (Q.mul_ne_zero ha hb), Q.mul_inv_cancel _ (Q.mul_ne_zero hc hd),
    Q.mul_one, Q.mul_one]

/-- Multiplicativity; over `Q` (with `0⁻¹ = 0`) no argument needs to be nonzero. -/
theorem gauge_composition (a b c d e f g h : Q) :
    gaugeFactor (a * e) (b * f) (c * g) (d * h) = gaugeFactor a b c d * gaugeFactor e f g h := by
  unfold gaugeFactor
  simp only [Q.inv_mul_rev]
  rat_ring

/-- The gauge factors of the two sides of a pentagon term agree; only the four legs that
cancel (`u7, u8, u9, u10`) must be nonzero. -/
theorem pentagon_transport (u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 : Q)
    (h7 : u7 ≠ 0) (h8 : u8 ≠ 0) (h9 : u9 ≠ 0) (h10 : u10 ≠ 0) :
    gaugeFactor u2 u3 u4 u10 * gaugeFactor u1 u10 u5 u6 =
      gaugeFactor u1 u2 u7 u9 * gaugeFactor u9 u3 u8 u6 * gaugeFactor u7 u8 u4 u5 := by
  unfold gaugeFactor
  simp only [Q.inv_mul_rev]
  have eL : u2 * u3 * (u10⁻¹ * u4⁻¹) * (u1 * u10 * (u6⁻¹ * u5⁻¹)) =
      u1 * u2 * u3 * u4⁻¹ * u5⁻¹ * u6⁻¹ * (u10 * u10⁻¹) := by rat_ring
  have eR : u1 * u2 * (u9⁻¹ * u7⁻¹) * (u9 * u3 * (u6⁻¹ * u8⁻¹)) * (u7 * u8 * (u5⁻¹ * u4⁻¹)) =
      u1 * u2 * u3 * u4⁻¹ * u5⁻¹ * u6⁻¹ * (u7 * u7⁻¹) * (u8 * u8⁻¹) * (u9 * u9⁻¹) := by
    rat_ring
  rw [eL, eR, q_cancel h10, q_cancel h7, q_cancel h8, q_cancel h9]

/-- The product of two entries sharing a pair of gauge legs is invariant. -/
theorem dimension_product_transport {a b l r : Q} (ha : a ≠ 0) (hb : b ≠ 0) (hl : l ≠ 0)
    (hr : r ≠ 0) (x y : Q) :
    (gaugeFactor a l b l * x) * (gaugeFactor b r a r * y) = x * y := by
  unfold gaugeFactor
  simp only [Q.inv_mul_rev]
  have e : a * l * (l⁻¹ * b⁻¹) * x * (b * r * (r⁻¹ * a⁻¹) * y) =
      x * y * (a * a⁻¹) * (b * b⁻¹) * (l * l⁻¹) * (r * r⁻¹) := by rat_ring
  rw [e, q_cancel hr, q_cancel hl, q_cancel hb, q_cancel ha]

section Gauge

variable {n : Nat}

/-- The gauged F-data `u^{ab}_e u^{ec}_d / (u^{bc}_f u^{af}_d) F`. -/
def gaugeF (u : Fin n → Fin n → Fin n → Q) (F : FData Q n) : FData Q n :=
  fun a b c d e f => gaugeFactor (u a b e) (u e c d) (u b c f) (u a f d) * F a b c d e f

/-- The common factor of the two sides of the pentagon tuple. -/
def pentFactor (u : Fin n → Fin n → Fin n → Q) (a b c d e f g k l : Fin n) : Q :=
  gaugeFactor (u f c g) (u g d e) (u c d l) (u f l e) *
    gaugeFactor (u a b f) (u f l e) (u b l k) (u a k e)

theorem gauge_pentL (u : Fin n → Fin n → Fin n → Q) (F : FData Q n)
    (a b c d e f g k l : Fin n) :
    pentL (gaugeF u F) a b c d e f g k l = pentFactor u a b c d e f g k l * pentL F a b c d e f g k l := by
  simp only [pentL, gaugeF, pentFactor]
  rat_ring

theorem finSum_mul_left (x : Q) : ∀ (m : Nat) (g : Fin m → Q),
    finSum m (fun i => x * g i) = x * finSum m g
  | 0, _ => (Q.mul_zero x).symm
  | m + 1, g => by
    simp only [finSum]
    rw [finSum_mul_left x m (fun i => g i.succ), Q.mul_add]

theorem gauge_pentR (u : Fin n → Fin n → Fin n → Q) (hu : ∀ x y z, u x y z ≠ 0)
    (F : FData Q n) (a b c d e f g k l : Fin n) :
    pentR (gaugeF u F) a b c d e f g k l = pentFactor u a b c d e f g k l * pentR F a b c d e f g k l := by
  unfold pentR
  rw [← finSum_mul_left]
  congr 1
  funext h
  simp only [gaugeF, pentFactor]
  rw [pentagon_transport (u a b f) (u f c g) (u g d e) (u c d l) (u b l k) (u a k e)
    (u b c h) (u h d k) (u a h g) (u f l e) (hu _ _ _) (hu _ _ _) (hu _ _ _) (hu _ _ _)]
  rat_ring

theorem pentFactor_ne_zero (u : Fin n → Fin n → Fin n → Q) (hu : ∀ x y z, u x y z ≠ 0)
    (a b c d e f g k l : Fin n) : pentFactor u a b c d e f g k l ≠ 0 :=
  Q.mul_ne_zero (gaugeFactor_ne_zero (hu _ _ _) (hu _ _ _) (hu _ _ _) (hu _ _ _))
    (gaugeFactor_ne_zero (hu _ _ _) (hu _ _ _) (hu _ _ _) (hu _ _ _))

theorem q_mul_left_cancel {x y z : Q} (hx : x ≠ 0) (h : x * y = x * z) : y = z := by
  have e1 : y = x⁻¹ * (x * y) := by rw [← Q.mul_assoc, Q.inv_mul_cancel x hx, Q.one_mul]
  have e2 : z = x⁻¹ * (x * z) := by rw [← Q.mul_assoc, Q.inv_mul_cancel x hx, Q.one_mul]
  rw [e1, e2, h]

/-- A nowhere-zero gauge preserves and reflects the pentagon, at every rank. -/
theorem pentagon_gauge_iff (u : Fin n → Fin n → Fin n → Q) (hu : ∀ x y z, u x y z ≠ 0)
    (F : FData Q n) : Pentagon (gaugeF u F) ↔ Pentagon F := by
  constructor
  · intro h a b c d e f g k l
    have := h a b c d e f g k l
    unfold PentagonAt at this
    rw [gauge_pentL, gauge_pentR u hu] at this
    exact q_mul_left_cancel (pentFactor_ne_zero u hu a b c d e f g k l) this
  · intro h a b c d e f g k l
    unfold PentagonAt
    rw [gauge_pentL, gauge_pentR u hu, h a b c d e f g k l]

end Gauge

/-- A gauge factor that is not zero has four nonzero arguments. -/
theorem gaugeFactor_args_ne_zero {a b c d : Q} (h : gaugeFactor a b c d ≠ 0) :
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 := by
  unfold gaugeFactor at h
  refine ⟨fun h0 => h ?_, fun h0 => h ?_, fun h0 => h ?_, fun h0 => h ?_⟩ <;> rw [h0]
  · rw [Q.zero_mul, Q.zero_mul]
  · rw [Q.mul_zero, Q.zero_mul]
  · rw [Q.zero_mul, Q.inv_zero, Q.mul_zero]
  · rw [Q.mul_zero, Q.inv_zero, Q.mul_zero]

/-- On Z2 the product `F^{111}_1 F^{101}_0` of the gauged data is `ω` whenever the three
gauge legs it reads are nonzero. -/
theorem z2_gauge_invariant_product (u : Fin 2 → Fin 2 → Fin 2 → Q) (h110 : u 1 1 0 ≠ 0)
    (h011 : u 0 1 1 ≠ 0) (h101 : u 1 0 1 ≠ 0) (ω : Q) :
    gaugeF u (z2F ω) 1 1 1 1 0 0 * gaugeF u (z2F ω) 1 0 1 0 1 1 = ω := by
  have h1 : z2F ω 1 1 1 1 0 0 = ω := by simp [z2F, z2Adm]
  have h2 : z2F ω 1 0 1 0 1 1 = 1 := by simp [z2F, z2Adm]
  simp only [gaugeF, h1, h2]
  unfold gaugeFactor
  simp only [Q.inv_mul_rev]
  have e : u 1 1 0 * u 0 1 1 * ((u 1 0 1)⁻¹ * (u 1 1 0)⁻¹) * ω *
      (u 1 0 1 * u 1 1 0 * ((u 1 1 0)⁻¹ * (u 0 1 1)⁻¹) * 1) =
      ω * (u 1 1 0 * (u 1 1 0)⁻¹) * (u 1 1 0 * (u 1 1 0)⁻¹) * (u 0 1 1 * (u 0 1 1)⁻¹) *
        (u 1 0 1 * (u 1 0 1)⁻¹) := by rat_ring
  rw [e, q_cancel h101, q_cancel h011, q_cancel h110, q_cancel h110]

/-- A gauge that keeps the unit entry `F^{101}_0 = 1` keeps `F^{111}_1 = ω`; no other
condition on the gauge is needed. -/
theorem z2_normalized_gauge_keeps_omega (u : Fin 2 → Fin 2 → Fin 2 → Q) (ω : Q)
    (hnorm : gaugeF u (z2F ω) 1 0 1 0 1 1 = 1) :
    gaugeF u (z2F ω) 1 1 1 1 0 0 = ω := by
  have h2 : z2F ω 1 0 1 0 1 1 = 1 := by simp [z2F, z2Adm]
  have hg : gaugeFactor (u 1 0 1) (u 1 1 0) (u 0 1 1) (u 1 1 0) ≠ 0 := by
    intro h0
    have : gaugeF u (z2F ω) 1 0 1 0 1 1 = 0 := by
      show gaugeFactor (u 1 0 1) (u 1 1 0) (u 0 1 1) (u 1 1 0) * z2F ω 1 0 1 0 1 1 = 0
      rw [h0, Q.zero_mul]
    rw [this] at hnorm
    exact absurd hnorm (by decide)
  obtain ⟨h101, h110, h011, _⟩ := gaugeFactor_args_ne_zero hg
  have := z2_gauge_invariant_product u h110 h011 h101 ω
  rw [hnorm, Q.mul_one] at this
  exact this

/-- The trivial and the semion associators are not related by any gauge. -/
theorem z2_two_associators_distinct (u : Fin 2 → Fin 2 → Fin 2 → Q) :
    gaugeF u (z2F (1 : Q)) ≠ z2F (-1 : Q) := by
  intro h
  have hn : gaugeF u (z2F (1 : Q)) 1 0 1 0 1 1 = 1 := by
    rw [h]; simp [z2F, z2Adm]
  have h1 := z2_normalized_gauge_keeps_omega u 1 hn
  rw [h] at h1
  have h2 : z2F (-1 : Q) 1 1 1 1 0 0 = -1 := by simp [z2F, z2Adm]
  rw [h2] at h1
  exact absurd h1 (by decide)

end WitnessedDifference.FusionPentagon
