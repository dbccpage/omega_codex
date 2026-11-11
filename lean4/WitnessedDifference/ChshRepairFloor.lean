import WitnessedDifference.EmpiricalModel
import WitnessedDifference.EmpiricalRepair

/-!
# CHSH repair floor over the sixteen local assignments (core Int)

Source: CW (cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence) at
revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`, paper
`papers/003_bell_positive_extensions_and_projection_residuals`, files read in full:
`lean4/Bell/CHSH.lean` (`coefficient`, `score`, `K`, `tv`, `deterministic_values`,
`marginal_score`, `mixture_bound`, `positive_extension_chsh`, `signed_chsh_bound`,
`signed_negativity_lower_bound`, `score_lipschitz`, `chsh_repair_lower_bound`,
`uncertain_repair_lower_bound`, `uncertainty_excludes_extension`, `isotropic`,
`isotropic_score`, `isotropic_nonlocal`), `lean4/Bell/Extension.lean` (`PositiveExtension`,
`LocalModel`, `deterministicExtension`, `local_positive_extension`,
`positive_extension_local`, `positive_extension_iff_local`), `lean4/Bell/Averaging.lean`
(`AveragedModel`, `positive_extension_iff_averaged`), `code/bell_certificates.py` (`check`,
`isotropic`) and `code/tests/test_bell_certificates.py`. The legacy is Mathlib, `Real` and
`Classical`; this module is a Lean 4.33 core-only reconstruction, written from the
statements, not a copy.

Layer: structural obstruction (a table whose CHSH score exceeds `2` has no nonnegative
extension over the sixteen deterministic assignments, and its distance to every such table is
bounded below), with formal-distinction fixtures on declared isotropic tables. It is not an
operational specification, not a performed witnessing, and it says nothing about quantum
realisability, experiments or real-valued tables.

Carrier and scale. A table is `Nat -> Int`, read on the cells `j < 16`: setting bits
`x = j/8 % 2`, `y = j/4 % 2`, outcome bits `a = j/2 % 2`, `b = j % 2`. All tables are
rational data with cleared denominators: a table at scale `D` has probabilities `p j / D`.
`coeff j = (-1)^(x y) sgn(a) sgn(b)`, `score p = sum_j coeff j * p j` (so the CHSH value is
`score p / D`), `l1 p q = sum_j |p j - q j|` (so the uniform-setting total variation with
the 1/2 factor is `TV = l1 / (8 D)`). An assignment `Assign` is four Bools (`a0 a1 b0 b1`),
one per party-setting, so there are exactly sixteen. A local table at scale `D`
(`IsLocal D l`) is the marginal of a finite `List (Nat x Assign)` of Nat weights with total
`D` (Nat weights over the common denominator `D`).

Content.
* `score_point`, `score_cons`: the score of a mixture is `sum w * K omega` with
  `K omega = chshInt (toGlobal omega)` of `EmpiricalModel`. `mixture_bound`: every finite list
  mixture satisfies `-2 D <= score <= 2 D` (CHSH in `[-2, 2]`), from
  `EmpiricalModel.chsh_deterministic_le`; `local_score_bound` restates it for `IsLocal`.
* `score_lipschitz`: for every pair of tables, `|score p - score q| <= l1 p q`, that is
  `|S(p) - S(q)| <= 8 TV(p, q)`; no normalisation or sign condition on either table.
* `repair_floor`: for every table `p` and every local `l` at scale `D`,
  `|score p| - 2 D <= l1 p l`, that is `|S(p)| - 2 <= 8 TV(p, l)`.
* `uncertain_floor`, `uncertainty_excludes`: with a supplied enclosure `l1 obs act <= E`
  (`TV(obs, act) <= eps`, `E = 8 D eps`), every local `l` has
  `|score obs| - 2 D - E <= l1 act l`, and `2 D + E < |score obs|` excludes every local
  `act` at scale `D`.
* `local_context_total`: every local table at scale `D` has context sums `D`;
  `prBox_not_local` (PR box at scale 2, score 8) has no local form at any scale.
* `signed_negativity_floor`: for signed Int weights, `|score| - 2 * total <= 4 * negMass`
  (the legacy `signed_negativity_lower_bound`, `(|S| - 2)/4 <= N`).
* Finite stochastic local models (`Hidden`, `Normalized A B`, `stoch`): `fine_forward` states
  that a finite list of hidden values with Nat weights and Nat response tables normalised to
  `A` and `B` gives, after scaling by `A*B`, a local table at scale `A*B*(A*B*W)`;
  this is the general direction, one way only. `local_iff_stochastic` states `IsLocal D l` iff
  `l` is a stochastic model with responses normalised to `1`, that is deterministic 0/1
  responses, and total weight `D`; both of its directions are re-encodings. `stochastic_chsh_bound`
  gives the CHSH bound for every normalised stochastic model at scale `A*B*W`.
* Isotropic family `isoT n i` (visibility `v = i/n`, scale `4n`, entry `n + i coeff j`):
  `iso_score` (score `16 i`, CHSH `4 v`, every `n`); `iso_not_local` (every `n`, `2i > n`, that
  is `v > 1/2`: no local form at any scale); `iso_local_below_half` (every `n`, `2i <= n`: the
  table is local at its own scale `4n`, with weight `i` on each of the eight `K = 2`
  assignments and `n - 2i` on each of the four setting-independent assignments
  `diagAssign`); `iso_matched` (stated for even `n = 2h` only, `v >= 1/2`: the local table `halfLocal h` at visibility 1/2 has
  `l1 = 16 (i - h)`, and for every `k` every local table at scale `k * 8h` is at `l1` at least
  `k * 16 (i - h)` from `k` times the isotropic table; so the minimum TV is `(2v - 1)/4`).
* Fixtures: `isotropic34_matched` (v = 3/4 at scale 16: `l1 = 16`, TV `1/8`, matched by the
  floor), `isotropic34_not_local`, `isotropic34_uncertainty_remainder` (TV enclosure `1/16`
  leaves TV at least `1/16` to every local table), `isotropic34_uncertainty_excludes` (any
  `act` with `l1 < 16`, TV below `1/8`, is not local), `isotropic34_exclusion_sharp`,
  `isotropic27_margin_explained` (v = 27/50 at scale 200: the local table at visibility 1/2 is
  at TV `1/50`, so an enclosure of `1/50` explains the whole margin),
  `isotropic_one_signed_extension` and `isotropic_one_not_local` (v = 1: a signed extension
  with weights 3/16 and -1/16, negative mass 1/2, attaining the signed floor, but no local
  form), `uniform_extension_not_matched` (the uniform local table is at TV `3/8`, not the
  optimum), `isotropic_low_visibility_local` (v = 0, 1/8, 2/8, 3/8, 4/8 at the legacy scale 32,
  and v = 1/3 at scale 12). The v = i/8 checks of the legacy test are the cases `h = 4` of
  `iso_matched` (i >= 4) and `n = 8` of `iso_local_below_half` (i <= 4).

Minimum and lower bounds.
* `repair_floor`, `uncertain_floor`: TASK repair a table `p` (or the unknown `act` within the
  enclosure) to a local table; COMPARISON CLASS every local table at the same scale `D`,
  that is every rational mixture of the sixteen assignments whose weights have denominator
  dividing `D` (every rational local table, after a common rescaling); COST MEASURE the
  uniform-setting total variation `l1 / (8 D)`.
* `iso_matched`, `isotropic34_matched`, `isotropic27_margin_explained`: TASK the same repair of
  the isotropic table; COMPARISON CLASS every local table at scale `k * 8h` for every `k`
  (all rational local tables); COST MEASURE `l1 / (8 D)`. The minimum is attained by an
  explicit local table, so the floor is the exact minimum over rational local tables.
* `signed_negativity_floor`: TASK represent a table as a signed mixture of the sixteen
  assignments; COMPARISON CLASS every finite list of Int weights; COST MEASURE negative mass.
* The bounds `mixture_bound`, `local_score_bound`, `stochastic_chsh_bound` are value ranges,
  not minima.

Admissions, by name: `S0_lean_core_host`; chosen carrier (cells and tables `Nat -> Int` read
below 16 with bit decoding, assignments four Bools, mixtures as lists); cleared denominators
(Nat weights over a common denominator `D`, rational data only, no real-valued statement);
uniform setting weights `1/4` and the 1/2 factor of TV, built into `l1 / (8 D)`; supplied data
(the enclosure `E` in `uncertain_floor` and `uncertainty_excludes`; the declared isotropic and
PR tables); `DecidableEq` on `Assign`, `Nat`, `Int`, Bool; kernel decisions (`decide`) for the
16-cell fixtures.

Differences from the legacy. (1) The legacy is over `Real` with Mathlib, `Classical` and
`Fintype` sums; here every statement is over Int at an explicit scale, so it covers rational
tables only. (2) `PositiveExtension` is carried as `IsLocal` (Nat-weighted lists over the
sixteen assignments); the legacy `positive_extension_iff_local` for arbitrary finite setting
and outcome types is restated for the CHSH scenario only, as `fine_forward` (finite
stochastic models with Nat weights and Nat responses, at the scale `A*B`) and
`local_iff_stochastic`; the `AveragedModel` version (`positive_extension_iff_averaged`, latent
carrier with a linear averaging functional) is not carried. (3) The legacy states the floor as
`max 0 (|S| - 2)/8 <= TV`; here `|score p| - 2 D <= l1 p l` with `0 <= l1` (`l1_nonneg`)
separately. (4) The isotropic check of `bell_certificates.py` (`check` with primal `q`,
dual `c = coeff/8`, beta `= 2/8`) is replaced by the general `iso_matched`: its lower half is
`repair_floor` (the dual certificate with `8 max |c| = 1` is the floor itself), its upper half
is the explicit local table. The forged-witness tests (scaled dual, forged optimum, wrong
feasible extension) become `uniform_extension_not_matched` and the mutation test; the
context-normalisation and inexact-input tests have no counterpart, since the floor needs no
normalisation and all data are Int. (5) For `v <= 1/2` the legacy extension `(1 + v K)/16`
is replaced by an integer one at scale `4n`: the `K = 2` assignments with weight `i` and the
four setting-independent assignments with weight `n - 2i`.

Related: the sibling module `WitnessedDifference.ContextualFractionCertificates` carries an L1
weak duality on the same 16-cell CHSH incidence; `repair_floor` is its instance with dual
`+-coeff` and level `-2`, and its isotropic fixtures are points of `iso_matched`. Cited, not
imported.

Not carried: Fine's theorem for general finite scenarios, the averaged model, the chained and
three-party tables, contextual fraction, quantum realisations.

Countermodels for the hypotheses: `floor_needs_local` (PR box against itself: the floor fails
without `IsLocal`); `exclusion_needs_enclosure` (without `l1 obs act <= E` a local `act`
would be excluded); `exclusion_needs_violation` (without the strict violation a local `act`
would be excluded); `isotropic34_exclusion_sharp`, `isotropic27_margin_explained` (with
equality `2 D + E = |score obs|` a local `act` exists, so the inequality must be strict);
`iso_matched_needs_visibility` (`v < 1/2`: `l1` is not `16 (i - h)`); `iso_half_local`
(`v = 1/2` is local, so `iso_not_local` needs the strict bound);
`below_half_needs_visibility` (`2i <= n + 1` admits `v = 3/5`, not local); `context_total_needs_range`
(context index 4 reads cells outside the table); `fine_needs_normalization` (responses that
sum to 2 while 1 is claimed give score 8 against bound 2).
-/

namespace WitnessedDifference.ChshRepairFloor

open WitnessedDifference.EmpiricalModel (GlobalAssignment chshInt IsBinaryPM1 chsh_deterministic_le)
open WitnessedDifference.EmpiricalRepair (sum sum_add sum_mul sum_congr sum_le sum_zero)

/-- Setting and outcome bits of cell `j < 16`: `x = j/8 % 2`, `y = j/4 % 2`, `a = j/2 % 2`, `b = j % 2`. -/
def xb (j : Nat) : Bool := j / 8 % 2 == 1
def yb (j : Nat) : Bool := j / 4 % 2 == 1
def ab (j : Nat) : Bool := j / 2 % 2 == 1
def bb (j : Nat) : Bool := j % 2 == 1

def sgn (b : Bool) : Int := if b then 1 else -1

def coeffB (x y a b : Bool) : Int := (if x && y then -1 else 1) * sgn a * sgn b

/-- CHSH coefficient of cell `j`: `(-1)^(x y) sgn(a) sgn(b)`. -/
def coeff (j : Nat) : Int := coeffB (xb j) (yb j) (ab j) (bb j)

/-- CHSH score of a table at its own scale: `sum_j coeff j * p j`. -/
def score (p : Nat → Int) : Int := sum 16 (fun j => coeff j * p j)

def absI (z : Int) : Int := if z < 0 then -z else z

/-- L1 distance over the sixteen cells; the uniform-setting TV at scale `D` is `l1 / (8 D)`. -/
def l1 (p q : Nat → Int) : Int := sum 16 (fun j => absI (p j - q j))

/-- A deterministic local assignment: one outcome per party and setting (sixteen in all). -/
structure Assign where
  a0 : Bool
  a1 : Bool
  b0 : Bool
  b1 : Bool
deriving DecidableEq, Repr

def alice (ω : Assign) (x : Bool) : Bool := if x then ω.a1 else ω.a0
def bob (ω : Assign) (y : Bool) : Bool := if y then ω.b1 else ω.b0

def agree (ω : Assign) (j : Nat) : Bool :=
  alice ω (xb j) == ab j && bob ω (yb j) == bb j

def ind (ω : Assign) (j : Nat) : Int := if agree ω j then 1 else 0

def toGlobal (ω : Assign) : GlobalAssignment := ⟨sgn ω.a0, sgn ω.a1, sgn ω.b0, sgn ω.b1⟩

/-- CHSH value of an assignment, through `EmpiricalModel.chshInt` on its `±1` image. -/
def K (ω : Assign) : Int := chshInt (toGlobal ω)

theorem toGlobal_pm1 (ω : Assign) : IsBinaryPM1 (toGlobal ω) := by
  rcases ω with ⟨a0, a1, b0, b1⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [toGlobal, sgn] <;> split <;> simp

theorem score_point (ω : Assign) : score (ind ω) = K ω := by
  rcases ω with ⟨a0, a1, b0, b1⟩
  revert a0 a1 b0 b1
  decide

/-- Marginal table of a Nat-weighted list of assignments. -/
def marg : List (Nat × Assign) → Nat → Int
  | [], _ => 0
  | (w, ω) :: m, j => (if agree ω j then (w : Int) else 0) + marg m j

def total : List (Nat × Assign) → Nat
  | [] => 0
  | (w, _) :: m => w + total m

theorem xb_mod (j : Nat) : xb (j % 16) = xb j := by
  unfold xb; rw [show j % 16 / 8 % 2 = j / 8 % 2 by omega]

theorem yb_mod (j : Nat) : yb (j % 16) = yb j := by
  unfold yb; rw [show j % 16 / 4 % 2 = j / 4 % 2 by omega]

theorem ab_mod (j : Nat) : ab (j % 16) = ab j := by
  unfold ab; rw [show j % 16 / 2 % 2 = j / 2 % 2 by omega]

theorem bb_mod (j : Nat) : bb (j % 16) = bb j := by
  unfold bb; rw [show j % 16 % 2 = j % 2 by omega]

theorem coeff_mod (j : Nat) : coeff (j % 16) = coeff j := by
  simp only [coeff, xb_mod, yb_mod, ab_mod, bb_mod]

theorem agree_mod (ω : Assign) (j : Nat) : agree ω (j % 16) = agree ω j := by
  unfold agree; rw [xb_mod, yb_mod, ab_mod, bb_mod]

theorem marg_mod (m : List (Nat × Assign)) (j : Nat) : marg m (j % 16) = marg m j := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    rcases e with ⟨w, ω⟩
    simp only [marg, agree_mod, ih]

theorem score_cons (w : Nat) (ω : Assign) (m : List (Nat × Assign)) :
    score (marg ((w, ω) :: m)) = (w : Int) * K ω + score (marg m) := by
  have h : score (marg ((w, ω) :: m))
      = sum 16 (fun j => (coeff j * ind ω j) * (w : Int) + coeff j * marg m j) := by
    apply sum_congr
    intro j _
    simp only [marg, ind]
    cases agree ω j <;> simp [Int.mul_add, Int.mul_comm]
  rw [h, sum_add, sum_mul, ← score_point, Int.mul_comm]
  rfl

theorem mixture_bound (m : List (Nat × Assign)) :
    -2 * (total m : Int) ≤ score (marg m) ∧ score (marg m) ≤ 2 * (total m : Int) := by
  induction m with
  | nil => exact ⟨by decide, by decide⟩
  | cons e m ih =>
    rcases e with ⟨w, ω⟩
    have hk := chsh_deterministic_le (toGlobal ω) (toGlobal_pm1 ω)
    have hw : (0 : Int) ≤ w := Int.natCast_nonneg w
    have h1 : (w : Int) * K ω ≤ (w : Int) * 2 := Int.mul_le_mul_of_nonneg_left hk.2 hw
    have h2 : (w : Int) * (-2) ≤ (w : Int) * K ω := Int.mul_le_mul_of_nonneg_left hk.1 hw
    rw [score_cons]
    simp only [total]
    exact ⟨by omega, by omega⟩

theorem coeff_pm1 (j : Nat) : coeff j = 1 ∨ coeff j = -1 := by
  have h : ∀ x y a b : Bool, coeffB x y a b = 1 ∨ coeffB x y a b = -1 := by decide
  exact h _ _ _ _

theorem term_le (c d : Int) (hc : c = 1 ∨ c = -1) : c * d ≤ absI d := by
  unfold absI
  rcases hc with rfl | rfl <;> split <;> omega

theorem score_sub (p q : Nat → Int) :
    score p - score q = sum 16 (fun j => coeff j * (p j - q j)) := by
  have h : sum 16 (fun j => coeff j * (p j - q j))
      = sum 16 (fun j => coeff j * p j + (coeff j * q j) * (-1)) := by
    apply sum_congr
    intro j _
    rw [Int.mul_sub]; omega
  rw [h, sum_add, sum_mul]
  unfold score; omega

theorem score_lipschitz (p q : Nat → Int) :
    score p - score q ≤ l1 p q ∧ score q - score p ≤ l1 p q := by
  have h1 : score p - score q ≤ l1 p q := by
    rw [score_sub]
    exact sum_le _ _ _ (fun j _ => term_le _ _ (coeff_pm1 j))
  have h2 : score q - score p ≤ l1 p q := by
    rw [score_sub]
    have : l1 p q = sum 16 (fun j => absI (q j - p j)) := by
      apply sum_congr
      intro j _
      unfold absI; split <;> split <;> omega
    rw [this]
    exact sum_le _ _ _ (fun j _ => term_le _ _ (coeff_pm1 j))
  exact ⟨h1, h2⟩

theorem l1_nonneg (p q : Nat → Int) : 0 ≤ l1 p q := by
  have h := sum_le 16 (fun _ => (0 : Int)) (fun j => absI (p j - q j))
    (fun j _ => by unfold absI; split <;> omega)
  rw [sum_zero] at h
  exact h

theorem l1_self (p : Nat → Int) : l1 p p = 0 := by
  have h : l1 p p = sum 16 (fun _ => (0 : Int)) := by
    apply sum_congr
    intro j _
    unfold absI; split <;> omega
  rw [h, sum_zero]

/-- `l` is local at scale `D`: on the sixteen cells it is the marginal of a Nat-weighted list
of assignments with total weight `D`. -/
def IsLocal (D : Nat) (l : Nat → Int) : Prop :=
  ∃ m : List (Nat × Assign), total m = D ∧ ∀ j, j < 16 → l j = marg m j

theorem local_score_bound (D : Nat) (l : Nat → Int) (hl : IsLocal D l) :
    -2 * (D : Int) ≤ score l ∧ score l ≤ 2 * (D : Int) := by
  rcases hl with ⟨m, hD, hm⟩
  have h : score l = score (marg m) := sum_congr _ _ _ (fun j hj => by rw [hm j hj])
  rw [h, ← hD]
  exact mixture_bound m

theorem repair_floor (D : Nat) (p l : Nat → Int) (hl : IsLocal D l) :
    absI (score p) - 2 * (D : Int) ≤ l1 p l := by
  have hb := local_score_bound D l hl
  have hs := score_lipschitz p l
  unfold absI; split <;> omega

theorem uncertain_floor (D : Nat) (E : Int) (obs act l : Nat → Int)
    (hE : l1 obs act ≤ E) (hl : IsLocal D l) :
    absI (score obs) - 2 * (D : Int) - E ≤ l1 act l := by
  have hb := local_score_bound D l hl
  have h1 := score_lipschitz obs act
  have h2 := score_lipschitz act l
  unfold absI; split <;> omega

theorem uncertainty_excludes (D : Nat) (E : Int) (obs act : Nat → Int)
    (hE : l1 obs act ≤ E) (hv : 2 * (D : Int) + E < absI (score obs)) :
    ¬ IsLocal D act := by
  intro ha
  have h := uncertain_floor D E obs act act hE ha
  rw [l1_self] at h
  omega

def allAssign : List Assign :=
  [false, true].flatMap fun a0 => [false, true].flatMap fun a1 =>
  [false, true].flatMap fun b0 => [false, true].map fun b1 => ⟨a0, a1, b0, b1⟩

def ctxTotal (l : Nat → Int) (c : Nat) : Int := l (4 * c) + l (4 * c + 1) + l (4 * c + 2) + l (4 * c + 3)

theorem ind_ctx (ω : Assign) (c : Nat) :
    ind ω (4 * c) + ind ω (4 * c + 1) + ind ω (4 * c + 2) + ind ω (4 * c + 3) = 1 := by
  have h : ∀ ω : Assign, ∀ c, c < 4 →
      ind ω (4 * c) + ind ω (4 * c + 1) + ind ω (4 * c + 2) + ind ω (4 * c + 3) = 1 := by
    intro ω; rcases ω with ⟨a0, a1, b0, b1⟩; revert a0 a1 b0 b1; decide
  have hm : ∀ j, ind ω (j % 16) = ind ω j := fun j => by
    simp only [ind, agree_mod]
  have h := h ω (c % 4) (Nat.mod_lt _ (by decide))
  rw [← hm (4 * (c % 4)), ← hm (4 * (c % 4) + 1), ← hm (4 * (c % 4) + 2),
    ← hm (4 * (c % 4) + 3)] at h
  rw [← hm (4 * c), ← hm (4 * c + 1), ← hm (4 * c + 2), ← hm (4 * c + 3)]
  rw [show 4 * c % 16 = 4 * (c % 4) % 16 by omega, show (4 * c + 1) % 16 = (4 * (c % 4) + 1) % 16 by omega,
    show (4 * c + 2) % 16 = (4 * (c % 4) + 2) % 16 by omega,
    show (4 * c + 3) % 16 = (4 * (c % 4) + 3) % 16 by omega]
  exact h

theorem local_context_total (D : Nat) (l : Nat → Int) (hl : IsLocal D l) (c : Nat) (hc : c < 4) :
    ctxTotal l c = D := by
  rcases hl with ⟨m, hD, hm⟩
  subst hD
  unfold ctxTotal
  rw [hm _ (by omega), hm _ (by omega), hm _ (by omega), hm _ (by omega)]
  clear hm
  induction m with
  | nil => rfl
  | cons e m ih =>
    rcases e with ⟨w, ω⟩
    have h := ind_ctx ω c
    simp only [ind] at h
    simp only [marg, total]
    revert h
    cases agree ω (4 * c) <;> cases agree ω (4 * c + 1) <;> cases agree ω (4 * c + 2) <;>
      cases agree ω (4 * c + 3) <;> simp <;> omega

/-- PR box at scale 2: entry 1 when `a xor b = x and y`. -/
def prBox (j : Nat) : Int := if (ab j != bb j) == (xb j && yb j) then 1 else 0

theorem prBox_score : score prBox = 8 := by decide

theorem prBox_not_local (D : Nat) : ¬ IsLocal D prBox := by
  intro h
  have hc := local_context_total D prBox h 0 (by decide)
  have hb := local_score_bound D prBox h
  have h0 : ctxTotal prBox 0 = 2 := by decide
  rw [prBox_score] at hb
  omega

theorem floor_needs_local : ¬ (absI (score prBox) - 2 * (2 : Nat) ≤ l1 prBox prBox) := by decide

def scaleT (k : Nat) (p : Nat → Int) : Nat → Int := fun j => (k : Int) * p j

theorem score_scale (k : Nat) (p : Nat → Int) : score (scaleT k p) = (k : Int) * score p := by
  have h : score (scaleT k p) = sum 16 (fun j => coeff j * p j * (k : Int)) := by
    apply sum_congr
    intro j _
    simp only [scaleT]
    rw [Int.mul_comm (k : Int), Int.mul_assoc]
  rw [h, sum_mul, Int.mul_comm]
  rfl

/-- Isotropic table at visibility `i / n`, at scale `4 * n`: entry `n + i * coeff j`. -/
def isoT (n : Nat) (i : Int) (j : Nat) : Int := (n : Int) + i * coeff j

theorem iso_score (n : Nat) (i : Int) : score (isoT n i) = 16 * i := by
  have h : score (isoT n i) = sum 16 (fun j => coeff j * (n : Int) + (coeff j * coeff j) * i) := by
    apply sum_congr
    intro j _
    simp only [isoT]
    rw [Int.mul_add, Int.mul_comm i, Int.mul_assoc]
  rw [h, sum_add, sum_mul, sum_mul]
  have h1 : sum 16 coeff = 0 := by decide
  have h2 : sum 16 (fun j => coeff j * coeff j) = 16 := by decide
  rw [h1, h2]
  omega

/-- The eight assignments with `K = 2`, each with weight `h`. -/
def halfMix (h : Nat) : List (Nat × Assign) := (allAssign.filter (fun ω => K ω == 2)).map (h, ·)

theorem marg_map_const (h : Nat) (L : List Assign) (j : Nat) :
    marg (L.map (h, ·)) j = (h : Int) * marg (L.map (1, ·)) j := by
  induction L with
  | nil => simp [marg]
  | cons ω L ih =>
    simp only [List.map_cons, marg, ih]
    cases agree ω j <;> simp [Int.mul_add]

theorem total_map_const (h : Nat) (L : List Assign) :
    total (L.map (h, ·)) = h * L.length := by
  induction L with
  | nil => rfl
  | cons ω L ih => simp only [List.map_cons, total, ih, List.length_cons, Nat.mul_succ]; omega

theorem halfMix_total (h : Nat) : total (halfMix h) = 8 * h := by
  unfold halfMix; rw [total_map_const]
  have : (allAssign.filter (fun ω => K ω == 2)).length = 8 := by decide
  rw [this, Nat.mul_comm]

theorem halfMix_marg (h : Nat) (j : Nat) :
    marg (halfMix h) j = (h : Int) * (2 + coeff j) := by
  rw [← marg_mod, ← coeff_mod]
  have hj : j % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize j % 16 = j at hj ⊢
  unfold halfMix; rw [marg_map_const]
  have hc : ∀ j, j < 16 → marg ((allAssign.filter (fun ω => K ω == 2)).map (1, ·)) j = 2 + coeff j := by
    decide
  rw [hc j hj]

/-- The local table at visibility `1/2`, scale `8 * h`. -/
def halfLocal (h : Nat) (j : Nat) : Int := (h : Int) * (2 + coeff j)

theorem halfLocal_local (h : Nat) : IsLocal (8 * h) (halfLocal h) :=
  ⟨halfMix h, halfMix_total h, fun j _ => (halfMix_marg h j).symm⟩

theorem marg_append (m m' : List (Nat × Assign)) (j : Nat) :
    marg (m ++ m') j = marg m j + marg m' j := by
  induction m with
  | nil => simp [marg]
  | cons e m ih => rcases e with ⟨w, ω⟩; simp only [List.cons_append, marg, ih]; omega

theorem total_append (m m' : List (Nat × Assign)) : total (m ++ m') = total m + total m' := by
  induction m with
  | nil => simp [total]
  | cons e m ih => rcases e with ⟨w, ω⟩; simp only [List.cons_append, total, ih]; omega

theorem uniform_marg (w : Nat) (j : Nat) :
    marg (allAssign.map (w, ·)) j = (w : Int) * 4 := by
  rw [← marg_mod]
  have hj : j % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize j % 16 = j at hj ⊢
  rw [marg_map_const]
  have hc : ∀ j, j < 16 → marg (allAssign.map (1, ·)) j = 4 := by decide
  rw [hc j hj]

/-- The four assignments whose outcomes do not depend on the setting (`a0 = a1`, `b0 = b1`). -/
def diagAssign : List Assign :=
  [⟨false, false, false, false⟩, ⟨false, false, true, true⟩, ⟨true, true, false, false⟩,
    ⟨true, true, true, true⟩]

theorem diag_marg (w : Nat) (j : Nat) : marg (diagAssign.map (w, ·)) j = (w : Int) := by
  rw [← marg_mod]
  have hj : j % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize j % 16 = j at hj ⊢
  rw [marg_map_const]
  have hc : ∀ j, j < 16 → marg (diagAssign.map (1, ·)) j = 1 := by decide
  rw [hc j hj, Int.mul_one]

theorem iso_local_below_half (n i : Nat) (hi : 2 * i ≤ n) : IsLocal (4 * n) (isoT n i) := by
  refine ⟨halfMix i ++ diagAssign.map (n - 2 * i, ·), ?_, ?_⟩
  · rw [total_append, halfMix_total, total_map_const]
    have : diagAssign.length = 4 := by decide
    rw [this]; omega
  · intro j _
    rw [marg_append, halfMix_marg _ j, diag_marg _ j]
    simp only [isoT]
    have : ((n - 2 * i : Nat) : Int) = (n : Int) - 2 * (i : Int) := by omega
    rw [this, Int.mul_add]; omega

theorem coeff_ctx0 : coeff 0 + coeff 1 + coeff 2 + coeff 3 = 0 := by decide

theorem iso_not_local (n : Nat) (i : Int) (hi : (n : Int) < 2 * i) (D : Nat) :
    ¬ IsLocal D (isoT n i) := by
  intro hl
  have hc := local_context_total D _ hl 0 (by decide)
  have hb := local_score_bound D _ hl
  rw [iso_score] at hb
  have h0 : ctxTotal (isoT n i) 0 = 4 * (n : Int) := by
    unfold ctxTotal isoT
    have := coeff_ctx0
    have e : ∀ a b c d : Int, i * a + i * b + i * c + i * d = i * (a + b + c + d) := by
      intro a b c d; rw [Int.mul_add, Int.mul_add, Int.mul_add]
    simp only [Nat.mul_zero, Nat.zero_add]
    have e2 := e (coeff 0) (coeff 1) (coeff 2) (coeff 3)
    rw [this, Int.mul_zero] at e2
    omega
  omega

theorem sum_const (t : Int) : sum 16 (fun _ => t) = 16 * t := by
  have h := sum_mul 16 (fun _ => (1 : Int)) t
  simp only [Int.one_mul] at h
  rw [h]
  have : sum 16 (fun _ => (1 : Int)) = 16 := by decide
  rw [this]

theorem iso_matched (h : Nat) (i : Int) (hi : (h : Int) ≤ i) :
    l1 (isoT (2 * h) i) (halfLocal h) = 16 * (i - h) ∧
    ∀ (k : Nat) (l : Nat → Int), IsLocal (k * (8 * h)) l →
      (k : Int) * (16 * (i - h)) ≤ l1 (scaleT k (isoT (2 * h) i)) l := by
  constructor
  · have e : l1 (isoT (2 * h) i) (halfLocal h) = sum 16 (fun _ => i - h) := by
      apply sum_congr
      intro j _
      simp only [isoT, halfLocal]
      rcases coeff_pm1 j with hc | hc <;> rw [hc] <;> unfold absI <;> split <;> omega
    rw [e, sum_const]
  · intro k l hl
    have hf := repair_floor _ (scaleT k (isoT (2 * h) i)) l hl
    rw [score_scale, iso_score] at hf
    have hk : (0 : Int) ≤ k := Int.natCast_nonneg k
    have hpos : (0 : Int) ≤ (k : Int) * (16 * i) := Int.mul_nonneg hk (by omega)
    have ha : absI ((k : Int) * (16 * i)) = (k : Int) * (16 * i) := by
      unfold absI; split <;> omega
    rw [ha] at hf
    have e1 : (((k * (8 * h) : Nat)) : Int) = (k : Int) * (8 * (h : Int)) := by
      rw [Int.natCast_mul, Int.natCast_mul]; rfl
    rw [e1] at hf
    have e2 : (k : Int) * (16 * (i - h)) = (k : Int) * (16 * i) - 2 * ((k : Int) * (8 * (h : Int))) := by
      have a1 : (k : Int) * (16 * i) = 16 * ((k : Int) * i) := Int.mul_left_comm _ _ _
      have a2 : (k : Int) * (16 * (h : Int)) = 16 * ((k : Int) * h) := Int.mul_left_comm _ _ _
      have a3 : (k : Int) * (8 * (h : Int)) = 8 * ((k : Int) * h) := Int.mul_left_comm _ _ _
      rw [Int.mul_sub, Int.mul_sub, a1, a2, a3]
      omega
    rw [e2]; exact hf

/-- Marginal table of a signed (Int-weighted) list of assignments. -/
def margZ : List (Int × Assign) → Nat → Int
  | [], _ => 0
  | (w, ω) :: m, j => (if agree ω j then w else 0) + margZ m j

def totalZ : List (Int × Assign) → Int
  | [] => 0
  | (w, _) :: m => w + totalZ m

def negPart (w : Int) : Int := if w < 0 then -w else 0

def negMass : List (Int × Assign) → Int
  | [] => 0
  | (w, _) :: m => negPart w + negMass m

theorem score_consZ (w : Int) (ω : Assign) (m : List (Int × Assign)) :
    score (margZ ((w, ω) :: m)) = w * K ω + score (margZ m) := by
  have h : score (margZ ((w, ω) :: m))
      = sum 16 (fun j => (coeff j * ind ω j) * w + coeff j * margZ m j) := by
    apply sum_congr
    intro j _
    simp only [margZ, ind]
    cases agree ω j <;> simp [Int.mul_add, Int.mul_comm]
  rw [h, sum_add, sum_mul, ← score_point, Int.mul_comm]
  rfl

theorem signed_negativity_floor (m : List (Int × Assign)) :
    absI (score (margZ m)) - 2 * totalZ m ≤ 4 * negMass m := by
  have key : ∀ m : List (Int × Assign),
      score (margZ m) ≤ 2 * totalZ m + 4 * negMass m ∧
      -(score (margZ m)) ≤ 2 * totalZ m + 4 * negMass m := by
    intro m
    induction m with
    | nil => exact ⟨by decide, by decide⟩
    | cons e m ih =>
      rcases e with ⟨w, ω⟩
      rw [score_consZ]
      simp only [totalZ, negMass, negPart]
      have hK : K ω = 2 ∨ K ω = -2 := by
        rcases ω with ⟨a0, a1, b0, b1⟩; revert a0 a1 b0 b1; decide
      rcases hK with hK | hK <;> rw [hK] <;> split <;> exact ⟨by omega, by omega⟩
  have h := key m
  unfold absI; split <;> omega

/-- One hidden value of a finite stochastic local model: Nat weight and Nat response tables
`ra x a`, `rb y b`. -/
structure Hidden where
  w : Nat
  ra : Bool → Bool → Nat
  rb : Bool → Bool → Nat

/-- Response tables normalised to `A` (Alice) and `B` (Bob) for every setting. -/
def Normalized (A B : Nat) (e : Hidden) : Prop :=
  (∀ x, e.ra x true + e.ra x false = A) ∧ (∀ y, e.rb y true + e.rb y false = B)

/-- Table of a finite stochastic local model: `sum w * ra x a * rb y b`. -/
def stoch : List Hidden → Nat → Int
  | [], _ => 0
  | e :: hs, j => ((e.w * e.ra (xb j) (ab j) * e.rb (yb j) (bb j) : Nat) : Int) + stoch hs j

def hTotal : List Hidden → Nat
  | [] => 0
  | e :: hs => e.w + hTotal hs

/-- Deterministic extension of one hidden value: weight `w * ra 0 a0 * ra 1 a1 * rb 0 b0 * rb 1 b1`. -/
def extOne (e : Hidden) : List (Nat × Assign) :=
  allAssign.map fun ω =>
    (e.w * e.ra false ω.a0 * e.ra true ω.a1 * e.rb false ω.b0 * e.rb true ω.b1, ω)

def ext : List Hidden → List (Nat × Assign)
  | [] => []
  | e :: hs => extOne e ++ ext hs

theorem extOne_marg (A B : Nat) (e : Hidden) (hn : Normalized A B e) (j : Nat) :
    marg (extOne e) j = ((A * B * (e.w * e.ra (xb j) (ab j) * e.rb (yb j) (bb j)) : Nat) : Int) := by
  rw [← marg_mod, ← xb_mod, ← yb_mod, ← ab_mod, ← bb_mod]
  have hj : j % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize j % 16 = j at hj ⊢
  rcases e with ⟨w, ra, rb⟩
  rcases hn with ⟨hA, hB⟩
  simp only at hA hB ⊢
  rw [← hA (!xb j), ← hB (!yb j)]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ =>
    simp [extOne, allAssign, marg, agree, alice, bob, xb, yb, ab, bb, -BEq.rfl]
    simp only [Int.mul_add, Int.add_mul, Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
    omega
  | _ + 16, h => exact absurd h (by omega)

theorem extOne_total (A B : Nat) (e : Hidden) (hn : Normalized A B e) :
    total (extOne e) = A * B * (A * B * e.w) := by
  rcases e with ⟨w, ra, rb⟩
  rcases hn with ⟨hA, hB⟩
  simp only at hA hB ⊢
  have e1 : total (extOne ⟨w, ra, rb⟩) = (ra false true + ra false false) * (ra true true + ra true false) *
      ((rb false true + rb false false) * (rb true true + rb true false)) * w := by
    simp [extOne, allAssign, total]
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
    omega
  rw [e1, hA false, hA true, hB false, hB true]
  simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem fine_forward (A B : Nat) (hs : List Hidden) (hn : ∀ e, e ∈ hs → Normalized A B e) :
    IsLocal (A * B * (A * B * hTotal hs)) (scaleT (A * B) (stoch hs)) := by
  refine ⟨ext hs, ?_, ?_⟩
  · induction hs with
    | nil => simp [ext, total, hTotal]
    | cons e hs ih =>
      simp only [ext, total_append, hTotal]
      rw [extOne_total A B e (hn e (List.mem_cons_self ..)),
        ih (fun e' he' => hn e' (List.mem_cons_of_mem _ he'))]
      simp only [Nat.mul_add]
  · intro j hj
    induction hs with
    | nil => simp [ext, marg, stoch, scaleT]
    | cons e hs ih =>
      simp only [ext, marg_append, stoch]
      rw [extOne_marg A B e (hn e (List.mem_cons_self ..)) j,
        ← ih (fun e' he' => hn e' (List.mem_cons_of_mem _ he'))]
      simp only [scaleT, Int.mul_add, Int.natCast_mul]

/-- A mixture entry as a hidden value with deterministic 0/1 responses. -/
def det (e : Nat × Assign) : Hidden :=
  ⟨e.1, fun x a => if alice e.2 x == a then 1 else 0, fun y b => if bob e.2 y == b then 1 else 0⟩

theorem det_normalized (e : Nat × Assign) : Normalized 1 1 (det e) := by
  rcases e with ⟨w, ⟨a0, a1, b0, b1⟩⟩
  constructor <;> intro x <;> cases x <;> simp [det, alice, bob] <;> split <;> simp_all

theorem det_stoch (m : List (Nat × Assign)) (j : Nat) : stoch (m.map det) j = marg m j := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    rcases e with ⟨w, ω⟩
    simp only [List.map_cons, stoch, marg, ih, det, agree]
    by_cases h1 : (alice ω (xb j) == ab j) = true <;>
      by_cases h2 : (bob ω (yb j) == bb j) = true <;> simp [h1, h2]

theorem det_total (m : List (Nat × Assign)) : hTotal (m.map det) = total m := by
  induction m with
  | nil => rfl
  | cons e m ih => simp only [List.map_cons, hTotal, total, ih, det]

theorem local_iff_stochastic (D : Nat) (l : Nat → Int) :
    IsLocal D l ↔ ∃ hs : List Hidden, (∀ e, e ∈ hs → Normalized 1 1 e) ∧ hTotal hs = D ∧
      ∀ j, j < 16 → l j = stoch hs j := by
  constructor
  · rintro ⟨m, hD, hm⟩
    refine ⟨m.map det, ?_, by rw [det_total, hD], fun j hj => by rw [det_stoch, hm j hj]⟩
    intro e he
    rcases List.mem_map.mp he with ⟨e', _, rfl⟩
    exact det_normalized e'
  · rintro ⟨hs, hn, hD, hl⟩
    rcases fine_forward 1 1 hs hn with ⟨m, hmD, hm⟩
    refine ⟨m, by rw [hmD, ← hD]; simp, fun j hj => ?_⟩
    rw [hl j hj, ← hm j hj]
    simp [scaleT]

theorem stoch_zero_of_zero (A B : Nat) (hs : List Hidden) (hn : ∀ e, e ∈ hs → Normalized A B e)
    (h0 : A * B = 0) (j : Nat) : stoch hs j = 0 := by
  induction hs with
  | nil => rfl
  | cons e hs ih =>
    have he := hn e (List.mem_cons_self ..)
    rcases he with ⟨hA, hB⟩
    have ht : e.w * e.ra (xb j) (ab j) * e.rb (yb j) (bb j) = 0 := by
      rcases Nat.mul_eq_zero.mp h0 with hz | hz
      · have := hA (xb j); cases ab j <;> simp_all
      · have := hB (yb j); cases bb j <;> simp_all
    simp only [stoch, ht, ih (fun e' he' => hn e' (List.mem_cons_of_mem _ he'))]
    rfl

theorem stochastic_chsh_bound (A B : Nat) (hs : List Hidden)
    (hn : ∀ e, e ∈ hs → Normalized A B e) :
    -2 * ((A * B * hTotal hs : Nat) : Int) ≤ score (stoch hs) ∧
      score (stoch hs) ≤ 2 * ((A * B * hTotal hs : Nat) : Int) := by
  rcases Nat.eq_zero_or_pos (A * B) with h0 | hpos
  · have hz : score (stoch hs) = 0 := by
      have e : score (stoch hs) = sum 16 (fun _ => (0 : Int)) := by
        apply sum_congr
        intro j _
        rw [stoch_zero_of_zero A B hs hn h0 j, Int.mul_zero]
      rw [e, sum_zero]
    rw [hz]
    exact ⟨by omega, by omega⟩
  have hb := local_score_bound _ _ (fine_forward A B hs hn)
  rw [score_scale] at hb
  have hp : (0 : Int) < ((A * B : Nat) : Int) := by omega
  have e : (((A * B * (A * B * hTotal hs)) : Nat) : Int)
      = ((A * B : Nat) : Int) * ((A * B * hTotal hs : Nat) : Int) := by
    rw [← Int.natCast_mul, Nat.mul_assoc]
  rw [e] at hb
  constructor
  · apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_left_comm]; exact hb.1
  · apply Int.le_of_mul_le_mul_left _ hp
    rw [Int.mul_left_comm]; exact hb.2

/-! ### Fixtures -/

def p34 : Nat → Int := isoT 4 3
def l34 : Nat → Int := halfLocal 2

theorem isotropic34_not_local (D : Nat) : ¬ IsLocal D p34 :=
  iso_not_local 4 3 (by decide) D

theorem isotropic34_matched :
    IsLocal 16 l34 ∧ l1 p34 l34 = 16 ∧
    ∀ (k : Nat) (l : Nat → Int), IsLocal (k * 16) l → (k : Int) * 16 ≤ l1 (scaleT k p34) l := by
  have hm := iso_matched 2 3 (by decide)
  refine ⟨halfLocal_local 2, hm.1, fun k l hl => ?_⟩
  have := hm.2 k l hl
  exact this

theorem isotropic34_uncertainty_remainder (act l : Nat → Int)
    (hE : l1 p34 act ≤ 8) (hl : IsLocal 16 l) : 8 ≤ l1 act l := by
  have h := uncertain_floor 16 8 p34 act l hE hl
  have hs : absI (score p34) = 48 := by unfold p34; rw [iso_score]; decide
  rw [hs] at h
  omega

theorem isotropic34_uncertainty_excludes (act : Nat → Int) (hE : l1 p34 act ≤ 15) :
    ¬ IsLocal 16 act := by
  apply uncertainty_excludes 16 15 p34 act hE
  unfold p34; rw [iso_score]; decide

theorem isotropic34_exclusion_sharp :
    IsLocal 16 l34 ∧ l1 p34 l34 = 16 ∧ absI (score p34) = 2 * 16 + 16 :=
  ⟨isotropic34_matched.1, isotropic34_matched.2.1, by unfold p34; rw [iso_score]; decide⟩

def p27 : Nat → Int := isoT 50 27
def l27 : Nat → Int := halfLocal 25

theorem isotropic27_margin_explained :
    IsLocal 200 l27 ∧ l1 p27 l27 = 32 ∧ absI (score p27) = 2 * 200 + 32 :=
  ⟨halfLocal_local 25, (iso_matched 25 27 (by decide)).1,
    by unfold p27; rw [iso_score]; decide⟩

def signedOne : List (Int × Assign) := allAssign.map fun ω => (if K ω == 2 then 3 else -1, ω)

theorem isotropic_one_signed_extension :
    (∀ j, j < 16 → margZ signedOne j = isoT 4 4 j) ∧ totalZ signedOne = 16 ∧
    negMass signedOne = 8 ∧ absI (score (margZ signedOne)) - 2 * 16 = 4 * 8 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem isotropic_one_not_local (D : Nat) : ¬ IsLocal D (isoT 4 4) :=
  iso_not_local 4 4 (by decide) D

def uniformT : Nat → Int := fun _ => 4

theorem uniform_extension_not_matched : IsLocal 16 uniformT ∧ l1 p34 uniformT = 48 := by
  refine ⟨⟨allAssign.map (1, ·), by decide, fun j hj => ?_⟩, by decide⟩
  rw [uniform_marg 1 j]; rfl

/-! ### Countermodels for the hypotheses -/

theorem exclusion_needs_enclosure :
    2 * (16 : Nat) + 0 < absI (score p34) ∧ IsLocal 16 l34 ∧ ¬ (l1 p34 l34 ≤ 0) := by
  refine ⟨?_, isotropic34_matched.1, ?_⟩
  · unfold p34; rw [iso_score]; decide
  · rw [isotropic34_matched.2.1]; decide

theorem exclusion_needs_violation : l1 l34 l34 ≤ 0 ∧ IsLocal 16 l34 :=
  ⟨by rw [l1_self]; decide, isotropic34_matched.1⟩

theorem iso_matched_needs_visibility : l1 (isoT (2 * 2) 1) (halfLocal 2) ≠ 16 * (1 - (2 : Nat)) := by
  decide

theorem iso_half_local : IsLocal (4 * 4) (isoT 4 2) := iso_local_below_half 4 2 (by decide)

theorem below_half_needs_visibility : 2 * 3 ≤ 5 + 1 ∧ ¬ IsLocal (4 * 5) (isoT 5 3) :=
  ⟨by decide, iso_not_local 5 3 (by decide) _⟩

/-- The legacy visibilities `i/8`, `i <= 4`, at the legacy scale 32, and one odd `n` (v = 1/3). -/
theorem isotropic_low_visibility_local :
    IsLocal (4 * 8) (isoT 8 0) ∧ IsLocal (4 * 8) (isoT 8 1) ∧ IsLocal (4 * 8) (isoT 8 2) ∧
    IsLocal (4 * 8) (isoT 8 3) ∧ IsLocal (4 * 8) (isoT 8 4) ∧ IsLocal (4 * 3) (isoT 3 1) :=
  ⟨iso_local_below_half 8 0 (by decide), iso_local_below_half 8 1 (by decide),
    iso_local_below_half 8 2 (by decide), iso_local_below_half 8 3 (by decide),
    iso_local_below_half 8 4 (by decide), iso_local_below_half 3 1 (by decide)⟩

def localPadded : Nat → Int := fun j => if j < 16 then l34 j else 0

theorem context_total_needs_range : IsLocal 16 localPadded ∧ ctxTotal localPadded 4 ≠ 16 := by
  refine ⟨?_, by decide⟩
  rcases isotropic34_matched.1 with ⟨m, hm, hl⟩
  exact ⟨m, hm, fun j hj => by simp only [localPadded, hj, if_true]; exact hl j hj⟩

def badHidden : List Hidden := [⟨1, fun _ a => if a then 2 else 0, fun _ b => if b then 2 else 0⟩]

theorem fine_needs_normalization :
    ¬ IsLocal (1 * 1 * (1 * 1 * hTotal badHidden)) (scaleT (1 * 1) (stoch badHidden)) ∧
    ¬ (score (stoch badHidden) ≤ 2 * ((1 * 1 * hTotal badHidden : Nat) : Int)) := by
  have hs : score (stoch badHidden) = 8 := by decide
  refine ⟨fun h => ?_, by rw [hs]; decide⟩
  have hb := local_score_bound _ _ h
  rw [score_scale, hs] at hb
  have : (1 * 1 * (1 * 1 * hTotal badHidden) : Nat) = 1 := by decide
  rw [this] at hb
  omega

end WitnessedDifference.ChshRepairFloor
