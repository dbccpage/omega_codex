/-!
# Tally ladder: exact gluing of repeated isotropic Bell reports (core Int)

Isotropic binary Bell report: correlators `c, c, c, -c` for the contexts
`(A0,B0), (A0,B1), (A1,B0), (A1,B1)`, uniform marginals, `c = p/d`. The single-run rung
(DER-9161, DER-9165) says one positive joint of the four tests exists iff `2p ≤ d`.

This module climbs two rungs of the tally ladder. A reader who records only tallies
`T_X` (the sum of `N` independent single-run outcomes `±1` of test `X`) asks whether one
positive joint of the four tallies reproduces the four observed pair tables exactly, where
each pair table is the `N`-fold convolution of the single-run table `(1 + a b E)/4`.

* `N = 2` (tallies in `{-2,0,2}`): the tallies glue iff `p² + 4pd ≤ 3d²`, i.e.
  `c ≤ √7 - 2 ≈ 0.6458` (`two_run_iff`). Necessity is the integer two-run inequality
  `2·#{contexts with (a,b) ≠ (0,0)} - S_T ≥ 0` on every assignment (`two_run_pointwise`);
  sufficiency is an explicit symmetric joint in two families (`famA`, `famB`).
* `N = 3` (tallies in `{-3,-1,1,3}`): gluing forces `p³ + 3pd² ≤ 2d³`, i.e. `c³ + 3c ≤ 2`,
  `c ≤ 0.5961` (`three_run_cap`): CHSH on majority votes is at most `2`.

Receipts. Independent repetition inside each context (the convolution tables), one positive
joint of the four tallies, integer scaling. No Gaussian, no limit, no reals, no inner
product. `√7 - 2` and the cubic root appear only through the integer inequalities.

Scale. A table entry at scale `s` is the probability times `s`. Two-run tables use atoms
`X = d², Y = p², Z = pd` and scale `256 X`; three-run tables use atoms
`U = d³, V = d²p, W = dp², Q = p³` and scale `64 U`. The tables are stated by their
coefficient vectors (`tab2C`, `tab3C`); `tab2_conv` and `tab3_conv` prove they are the
`N`-fold convolutions of the single-run table `d + s a b p` (scale `4d`).

Not claimed here: the three-run converse (a primal certificate is reported elsewhere),
the general-`N` cap `c_N < 1/√2`, or the limit of the ladder. Sources: the c-cap
tournament and referee reports of 2026-11-17 (project Library `c_cap_tournament/`).
-/

namespace WitnessedDifference.TallyLadder

abbrev Z4 := Int × Int × Int × Int

/-- Coordinates: `0, 1` are Alice's tests `A0, A1`; `2, 3` are Bob's `B0, B1`. -/
def coord : Nat → Z4 → Int
  | 0, (a, _, _, _) => a
  | 1, (_, a, _, _) => a
  | 2, (_, _, a, _) => a
  | _, (_, _, _, a) => a

/-- Contexts `(Alice coordinate, Bob coordinate, sign of the correlator)`. -/
def ctxs : List (Nat × Nat × Int) := [(0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, -1)]

def grid (vs : List Int) : List Z4 :=
  vs.flatMap fun a0 => vs.flatMap fun a1 => vs.flatMap fun b0 => vs.map fun b1 => (a0, a1, b0, b1)

def ind (k : Nat × Nat × Int) (a b : Int) (z : Z4) : Int :=
  if coord k.1 z = a ∧ coord k.2.1 z = b then 1 else 0

/-- The observed pair table of a joint `w` on the list `L`. -/
def cell (L : List Z4) (w : Z4 → Int) (k : Nat × Nat × Int) (a b : Int) : Int :=
  (L.map fun z => w z * ind k a b z).sum

/-- A functional written on the pair tables, evaluated on one assignment. -/
def cellForm (vs : List Int) (K : Nat × Nat × Int → Int → Int → Int) (z : Z4) : Int :=
  (ctxs.map fun k => (vs.map fun a => (vs.map fun b => K k a b * ind k a b z).sum).sum).sum

/-- The same functional evaluated on the pair tables of a joint. -/
def pairing (vs : List Int) (K : Nat × Nat × Int → Int → Int → Int)
    (L : List Z4) (w : Z4 → Int) : Int :=
  (ctxs.map fun k => (vs.map fun a => (vs.map fun b => K k a b * cell L w k a b).sum).sum).sum

/-! ## List sums -/

theorem sum_map_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem sum_map_zero {α : Type} (l : List α) : (l.map fun _ => (0 : Int)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_nonneg {α : Type} (l : List α) (f : α → Int) (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- Pairing a functional with the tables of a joint is the weighted sum of its values. -/
theorem pairing_eq (vs : List Int) (K : Nat × Nat × Int → Int → Int → Int)
    (L : List Z4) (w : Z4 → Int) :
    pairing vs K L w = (L.map fun z => w z * cellForm vs K z).sum := by
  induction L with
  | nil =>
    simp only [pairing, cell, List.map_nil, List.sum_nil, Int.mul_zero, sum_map_zero]
  | cons z L ih =>
    have step : pairing vs K (z :: L) w = w z * cellForm vs K z + pairing vs K L w := by
      simp only [pairing, cell, cellForm, List.map_cons, List.sum_cons, Int.mul_add,
        sum_map_add]
      rw [← sum_map_mul_left]
      congr 1
      · apply congrArg List.sum; apply List.map_congr_left; intro k _
        rw [← sum_map_mul_left]
        apply congrArg List.sum; apply List.map_congr_left; intro a _
        rw [← sum_map_mul_left]
        apply congrArg List.sum; apply List.map_congr_left; intro b _
        rw [Int.mul_left_comm]
    rw [step, ih]
    simp only [List.map_cons, List.sum_cons]

/-- A functional that is nonnegative on every assignment is nonnegative on every
    positive joint. -/
theorem pairing_nonneg (vs : List Int) (K : Nat × Nat × Int → Int → Int → Int)
    (L : List Z4) (w : Z4 → Int) (hw : ∀ z ∈ L, 0 ≤ w z)
    (hK : ∀ z ∈ L, 0 ≤ cellForm vs K z) : 0 ≤ pairing vs K L w := by
  rw [pairing_eq]
  exact sum_nonneg L _ (fun z hz => Int.mul_nonneg (hw z hz) (hK z hz))

/-- If the tables of `w` agree with `T` on `vs`, the pairing is computed from `T`. -/
theorem pairing_tables (vs : List Int) (K : Nat × Nat × Int → Int → Int → Int)
    (L : List Z4) (w : Z4 → Int) (T : Nat × Nat × Int → Int → Int → Int)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vs, ∀ b ∈ vs, cell L w k a b = T k a b) :
    pairing vs K L w =
      (ctxs.map fun k => (vs.map fun a => (vs.map fun b => K k a b * T k a b).sum).sum).sum := by
  unfold pairing
  apply congrArg List.sum; apply List.map_congr_left; intro k hk
  apply congrArg List.sum; apply List.map_congr_left; intro a ha
  apply congrArg List.sum; apply List.map_congr_left; intro b hb
  rw [hc k hk a ha b hb]

/-! ## Two runs -/

def vals2 : List Int := [-2, 0, 2]

def grid2 : List Z4 := grid vals2

theorem grid2_length : grid2.length = 81 := by decide

/-- Coefficients of `X, Y, Z` (`X = d², Y = p², Z = pd`) of the two-run table at scale
    `256 X`, for a context with sign `s`. -/
def tab2C (k : Nat × Nat × Int) (a b : Int) : Int × Int × Int :=
  if a = 0 ∧ b = 0 then (64, 64, 0)
  else if a = 0 ∨ b = 0 then (32, -32, 0)
  else if a * b * k.2.2 > 0 then (16, 16, 32)
  else (16, 16, -32)

def ev3 (X Y Z : Int) (c : Int × Int × Int) : Int := c.1 * X + c.2.1 * Y + c.2.2 * Z

def tab2 (X Y Z : Int) (k : Nat × Nat × Int) (a b : Int) : Int := ev3 X Y Z (tab2C k a b)

/-- The single-run table at scale `4d`: `d + s a b p` for outcomes `a, b ∈ {-1, 1}`. -/
def run1 (d p s a b : Int) : Int := d + s * a * b * p

/-- The two-run convolution at scale `16 d²`. -/
def conv2 (d p : Int) (k : Nat × Nat × Int) (A B : Int) : Int :=
  ([(-1 : Int), 1].map fun a1 => ([(-1 : Int), 1].map fun a2 =>
    ([(-1 : Int), 1].map fun b1 => ([(-1 : Int), 1].map fun b2 =>
      if a1 + a2 = A ∧ b1 + b2 = B then run1 d p k.2.2 a1 b1 * run1 d p k.2.2 a2 b2 else 0).sum).sum).sum).sum

theorem mul_lin2 (d p u v : Int) :
    (d + u * p) * (d + v * p) = ev3 (d*d) (p*p) (p*d) (1, u * v, u + v) := by
  simp only [ev3, Int.add_mul, Int.mul_add, Int.one_mul]
  simp only [Int.mul_comm, Int.mul_left_comm]
  omega

theorem tab2_conv (d p : Int) :
    ∀ k ∈ ctxs, ∀ A ∈ vals2, ∀ B ∈ vals2,
      tab2 (d*d) (p*p) (p*d) k A B = 16 * conv2 d p k A B := by
  intro k hk A hA B hB
  simp only [conv2, run1, mul_lin2]
  simp only [ctxs, vals2, List.mem_cons, List.not_mem_nil, or_false] at hk hA hB
  rcases hk with rfl | rfl | rfl | rfl <;> rcases hA with rfl | rfl | rfl <;>
    rcases hB with rfl | rfl | rfl <;>
    simp [tab2, tab2C, ev3] <;> omega

/-- The two-run certificate, written on the pair tables:
    `2·[(a,b) ≠ (0,0)] - s a b`. -/
def K2 (k : Nat × Nat × Int) (a b : Int) : Int :=
  (if a = 0 ∧ b = 0 then 0 else 2) - k.2.2 * a * b

/-- On every assignment of two-run tallies the certificate equals
    `2·#{contexts with (a,b) ≠ (0,0)} - S_T` and is nonnegative. -/
def F2 (z : Z4) : Int :=
  let nz : Int → Int → Int := fun a b => if a = 0 ∧ b = 0 then 0 else 2
  let (a0, a1, b0, b1) := z
  nz a0 b0 + nz a0 b1 + nz a1 b0 + nz a1 b1 - (a0*b0 + a0*b1 + a1*b0 - a1*b1)

theorem two_run_form : ∀ z ∈ grid2, cellForm vals2 K2 z = F2 z := by decide +kernel

theorem two_run_pointwise : ∀ z ∈ grid2, 0 ≤ F2 z := by decide +kernel

/-- Necessity: the two-run tallies of an isotropic report glue only if `Y + 4Z ≤ 3X`. -/
theorem two_run_cap (X Y Z : Int) (w : Z4 → Int) (hw : ∀ z ∈ grid2, 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vals2, ∀ b ∈ vals2, cell grid2 w k a b = tab2 X Y Z k a b) :
    Y + 4 * Z ≤ 3 * X := by
  have h0 := pairing_nonneg vals2 K2 grid2 w hw
    (fun z hz => (two_run_form z hz) ▸ two_run_pointwise z hz)
  rw [pairing_tables vals2 K2 grid2 w (tab2 X Y Z) hc] at h0
  simp [ctxs, vals2, K2, tab2, tab2C, ev3] at h0
  omega

/-! ### Two-run joints

Weights are coefficient triples on `X, Y, Z`, constant on the orbits of the sixteen
relabelings that keep the CHSH sum (sign flips and permutations, party exchange
included). -/

def orbFull : List Z4 := [(-2, -2, -2, -2), (-2, -2, -2, 2), (-2, 2, -2, -2), (-2, 2, 2, -2),
  (2, -2, -2, 2), (2, -2, 2, 2), (2, 2, 2, -2), (2, 2, 2, 2)]
def orbThree : List Z4 := [(-2, -2, -2, 0), (-2, 0, -2, -2), (-2, 2, 0, -2), (0, -2, -2, 2),
  (0, 2, 2, -2), (2, -2, 0, 2), (2, 0, 2, 2), (2, 2, 2, 0)]
def orbMixed : List Z4 := [(-2, -2, 0, -2), (-2, -2, 0, 2), (-2, 0, -2, 2), (-2, 0, 2, -2),
  (-2, 2, -2, 0), (-2, 2, 2, 0), (0, -2, -2, -2), (0, -2, 2, 2), (0, 2, -2, -2), (0, 2, 2, 2),
  (2, -2, -2, 0), (2, -2, 2, 0), (2, 0, -2, 2), (2, 0, 2, -2), (2, 2, 0, -2), (2, 2, 0, 2)]
def orbPair : List Z4 := [(-2, -2, 0, 0), (-2, 2, 0, 0), (0, 0, -2, -2), (0, 0, -2, 2),
  (0, 0, 2, -2), (0, 0, 2, 2), (2, -2, 0, 0), (2, 2, 0, 0)]

/-- Family A, for `X ≥ 3Y` (`c ≤ 1/√3`). -/
def famA (z : Z4) : Int × Int × Int :=
  if z = (0, 0, 0, 0) then (64, 64, 0)
  else if z ∈ orbThree then (0, 0, 32)
  else if z ∈ orbMixed then (8, 8, -16)
  else if z ∈ orbPair then (8, -24, 0)
  else (0, 0, 0)

/-- Family B, for `X ≤ 3Y` (`c ≥ 1/√3`). -/
def famB (z : Z4) : Int × Int × Int :=
  if z = (0, 0, 0, 0) then (64, 64, 0)
  else if z ∈ orbFull then (-8, 24, 0)
  else if z ∈ orbThree then (8, -24, 32)
  else if z ∈ orbMixed then (12, -4, -16)
  else (0, 0, 0)

def cellC (L : List Z4) (wc : Z4 → Int × Int × Int) (k : Nat × Nat × Int) (a b : Int) :
    Int × Int × Int :=
  ((L.map fun z => (wc z).1 * ind k a b z).sum, (L.map fun z => (wc z).2.1 * ind k a b z).sum,
    (L.map fun z => (wc z).2.2 * ind k a b z).sum)

theorem cell_lin (X Y Z : Int) (L : List Z4) (wc : Z4 → Int × Int × Int)
    (k : Nat × Nat × Int) (a b : Int) :
    cell L (fun z => ev3 X Y Z (wc z)) k a b = ev3 X Y Z (cellC L wc k a b) := by
  induction L with
  | nil => simp [cell, cellC, ev3]
  | cons z L ih =>
    simp only [cell, cellC, ev3, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    unfold ind
    split <;> simp only [Int.mul_one, Int.mul_zero, Int.add_mul] <;> omega

theorem famA_tables : ∀ k ∈ ctxs, ∀ a ∈ vals2, ∀ b ∈ vals2,
    cellC grid2 famA k a b = tab2C k a b := by decide +kernel

theorem famB_tables : ∀ k ∈ ctxs, ∀ a ∈ vals2, ∀ b ∈ vals2,
    cellC grid2 famB k a b = tab2C k a b := by decide +kernel

theorem famA_values : ∀ z ∈ grid2,
    famA z ∈ [(64, 64, 0), (0, 0, 32), (8, 8, -16), (8, -24, 0), (0, 0, 0)] := by
  decide +kernel

theorem famB_values : ∀ z ∈ grid2,
    famB z ∈ [(64, 64, 0), (-8, 24, 0), (8, -24, 32), (12, -4, -16), (0, 0, 0)] := by
  decide +kernel

/-- Sufficiency in atom form. -/
theorem two_run_joint (X Y Z : Int) (hXY : 0 ≤ X + Y) (hZ : 0 ≤ Z) (hsq : 2 * Z ≤ X + Y)
    (hlow : X ≤ 3 * Y → 3 * Y ≤ X + 4 * Z) (hcap : Y + 4 * Z ≤ 3 * X) :
    ∃ w : Z4 → Int, (∀ z ∈ grid2, 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vals2, ∀ b ∈ vals2, cell grid2 w k a b = tab2 X Y Z k a b := by
  by_cases h : 3 * Y ≤ X
  · refine ⟨fun z => ev3 X Y Z (famA z), ?_, ?_⟩
    · intro z hz
      have hv := famA_values z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      show 0 ≤ ev3 X Y Z _; rcases hv with hv | hv | hv | hv | hv <;> rw [hv] <;> simp [ev3] <;> omega
    · intro k hk a ha b hb
      rw [cell_lin, famA_tables k hk a ha b hb]; rfl
  · have hl := hlow (by omega)
    refine ⟨fun z => ev3 X Y Z (famB z), ?_, ?_⟩
    · intro z hz
      have hv := famB_values z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      show 0 ≤ ev3 X Y Z _; rcases hv with hv | hv | hv | hv | hv <;> rw [hv] <;> simp [ev3] <;> omega
    · intro k hk a ha b hb
      rw [cell_lin, famB_tables k hk a ha b hb]; rfl

/-! ### The two-run rung in `p, d` -/

theorem sq_self_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg.mpr h) (Int.neg_nonneg.mpr h)
    simpa [Int.neg_mul_neg] using this

theorem sq_expand (d p : Int) : (d - p) * (d - p) = d*d - 2*(p*d) + p*p := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm p d]; omega

theorem lowfac_expand (d p : Int) : (d - p) * (d + 3*p) = d*d + 2*(p*d) - 3*(p*p) := by
  simp only [Int.sub_mul, Int.mul_add, Int.mul_comm p d, Int.mul_left_comm p 3,
    Int.mul_left_comm d 3]; omega

/-- The two-run rung: for `0 ≤ p`, `0 < d`, the two-run tallies of the isotropic report at
    `c = p/d` glue iff `p² + 4pd ≤ 3d²` (that is, `c ≤ √7 - 2`). -/
theorem two_run_iff (d p : Int) (hd : 0 < d) (hp : 0 ≤ p) :
    (∃ w : Z4 → Int, (∀ z ∈ grid2, 0 ≤ w z) ∧
      ∀ k ∈ ctxs, ∀ a ∈ vals2, ∀ b ∈ vals2, cell grid2 w k a b = tab2 (d*d) (p*p) (p*d) k a b)
      ↔ p*p + 4*(p*d) ≤ 3*(d*d) := by
  constructor
  · rintro ⟨w, hw, hc⟩
    exact two_run_cap _ _ _ w hw hc
  · intro hcap
    have hdd : 0 ≤ d*d := Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd)
    have hpp : 0 ≤ p*p := Int.mul_nonneg hp hp
    have hpd : 0 ≤ p*d := Int.mul_nonneg hp (Int.le_of_lt hd)
    have hsq : 0 ≤ (d - p) * (d - p) := sq_self_nonneg (d - p)
    rw [sq_expand] at hsq
    have hpled : p ≤ d := by
      refine Int.not_lt.mp ?_
      intro hlt
      have h1 : d*d < p*d := Int.mul_lt_mul_of_pos_right hlt hd
      have h2 : p*d < p*p := Int.mul_lt_mul_of_pos_left hlt (by omega)
      omega
    have hlowf : 0 ≤ (d - p) * (d + 3*p) :=
      Int.mul_nonneg (by omega) (by omega)
    rw [lowfac_expand] at hlowf
    exact two_run_joint _ _ _ (by omega) hpd (by omega) (fun _ => by omega) hcap

/-- Fixtures: `c = 1/2` and `c = 3/5` glue at two runs; `c = 13/20` does not
    (`169 + 1040 > 1200`), although `13/20 < 1/√2`. -/
theorem fixture_half : (1:Int)*1 + 4*(1*2) ≤ 3*(2*2) := by decide
theorem fixture_three_fifths : (3:Int)*3 + 4*(3*5) ≤ 3*(5*5) := by decide
theorem fixture_thirteen_twentieths : ¬ ((13:Int)*13 + 4*(13*20) ≤ 3*(20*20)) := by decide
theorem fixture_below_cap : (2:Int) * (13*13) < 20*20 := by decide

/-! ## Three runs -/

def vals3 : List Int := [-3, -1, 1, 3]

def grid3 : List Z4 := grid vals3

theorem grid3_length : grid3.length = 256 := by decide +kernel

def sgn (a : Int) : Int := if 0 < a then 1 else -1

/-- Coefficients of `U = d³, V = d²p, W = dp², Q = p³` of the three-run table at scale
    `64 U`, for a context with sign `s` (`s = -1` flips the odd powers of `p`). -/
def tab3C (k : Nat × Nat × Int) (a b : Int) : Int × Int × Int × Int :=
  let s := k.2.2
  let base : Int × Int × Int × Int :=
    if (a = 3 ∧ b = 3) ∨ (a = -3 ∧ b = -3) then (1, 3, 3, 1)
    else if (a = 3 ∧ b = -3) ∨ (a = -3 ∧ b = 3) then (1, -3, 3, -1)
    else if (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) then (9, 3, 3, 9)
    else if (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) then (9, -3, 3, -9)
    else if (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = -3 ∧ b = -1) ∨ (a = -1 ∧ b = -3)
      then (3, 3, -3, -3)
    else (3, -3, -3, 3)
  (base.1, s * base.2.1, base.2.2.1, s * base.2.2.2)

def ev4 (U V W Q : Int) (c : Int × Int × Int × Int) : Int :=
  c.1 * U + c.2.1 * V + c.2.2.1 * W + c.2.2.2 * Q

def tab3 (U V W Q : Int) (k : Nat × Nat × Int) (a b : Int) : Int := ev4 U V W Q (tab3C k a b)

/-- The three-run convolution at scale `64 d³`. -/
def conv3 (d p : Int) (k : Nat × Nat × Int) (A B : Int) : Int :=
  let pm : List Int := [-1, 1]
  (pm.map fun a1 => (pm.map fun a2 => (pm.map fun a3 =>
    (pm.map fun b1 => (pm.map fun b2 => (pm.map fun b3 =>
      if a1 + a2 + a3 = A ∧ b1 + b2 + b3 = B then
        run1 d p k.2.2 a1 b1 * run1 d p k.2.2 a2 b2 * run1 d p k.2.2 a3 b3 else 0).sum).sum).sum).sum).sum).sum

theorem mul_lin3 (d p u v x : Int) :
    (d + u * p) * (d + v * p) * (d + x * p) =
      ev4 (d*d*d) (d*d*p) (d*p*p) (p*p*p) (1, u + v + x, u * v + u * x + v * x, u * v * x) := by
  simp only [ev4, Int.add_mul, Int.mul_add, Int.one_mul]
  simp only [Int.mul_comm, Int.mul_left_comm]
  omega

theorem tab3_conv (d p : Int) :
    ∀ k ∈ ctxs, ∀ A ∈ vals3, ∀ B ∈ vals3,
      tab3 (d*d*d) (d*d*p) (d*p*p) (p*p*p) k A B = conv3 d p k A B := by
  intro k hk A hA B hB
  simp only [conv3, run1, mul_lin3]
  simp only [ctxs, vals3, List.mem_cons, List.not_mem_nil, or_false] at hk hA hB
  rcases hk with rfl | rfl | rfl | rfl <;> rcases hA with rfl | rfl | rfl | rfl <;>
    rcases hB with rfl | rfl | rfl | rfl <;>
    simp [tab3, tab3C, ev4] <;> omega

/-- CHSH on majority votes, written on the pair tables: `1 - 2 s sgn(a) sgn(b)`. -/
def K3 (k : Nat × Nat × Int) (a b : Int) : Int := 1 - 2 * k.2.2 * sgn a * sgn b

/-- On every assignment of three-run tallies the certificate equals `4 - 2 S(sgn)`, and
    `S(sgn) ≤ 2` because the signs are four values `±1`. -/
def F3 (z : Z4) : Int :=
  let (a0, a1, b0, b1) := z
  4 - 2 * (sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0 - sgn a1 * sgn b1)

theorem three_run_form : ∀ z ∈ grid3, cellForm vals3 K3 z = F3 z := by decide +kernel

theorem three_run_pointwise : ∀ z ∈ grid3, 0 ≤ F3 z := by decide +kernel

/-- Necessity in atom form: `3V + Q ≤ 2U`. -/
theorem three_run_cap_atoms (U V W Q : Int) (w : Z4 → Int) (hw : ∀ z ∈ grid3, 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vals3, ∀ b ∈ vals3, cell grid3 w k a b = tab3 U V W Q k a b) :
    3 * V + Q ≤ 2 * U := by
  have h0 := pairing_nonneg vals3 K3 grid3 w hw
    (fun z hz => (three_run_form z hz) ▸ three_run_pointwise z hz)
  rw [pairing_tables vals3 K3 grid3 w (tab3 U V W Q) hc] at h0
  simp [ctxs, vals3, K3, sgn, tab3, tab3C, ev4] at h0
  omega

/-- The three-run cap: gluing at `c = p/d` forces `p³ + 3pd² ≤ 2d³` (`c³ + 3c ≤ 2`). -/
theorem three_run_cap (d p : Int) (w : Z4 → Int) (hw : ∀ z ∈ grid3, 0 ≤ w z)
    (hc : ∀ k ∈ ctxs, ∀ a ∈ vals3, ∀ b ∈ vals3,
      cell grid3 w k a b = tab3 (d*d*d) (d*d*p) (d*p*p) (p*p*p) k a b) :
    p*p*p + 3*(d*d*p) ≤ 2*(d*d*d) := by
  have := three_run_cap_atoms _ _ _ _ w hw hc
  omega

/-- Fixtures: `c = 3/5` glues at two runs but is refused at three (`27 + 225 > 250`);
    `c = 59/100` passes the three-run cap. -/
theorem fixture_three_fifths_refused_at_three : ¬ ((3:Int)*3*3 + 3*(5*5*3) ≤ 2*(5*5*5)) := by
  decide
theorem fixture_59_passes_at_three : (59:Int)*59*59 + 3*(100*100*59) ≤ 2*(100*100*100) := by
  decide

end WitnessedDifference.TallyLadder
