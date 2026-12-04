import WitnessedDifference.GaugeCostDistance

/-!
# The least shift sum and `Phi_1`: the carrier translation (OWE-37)

`GaugeCostDistance.shiftSum G g` sums `|e(x, y) + g x − g y|` with unit weight over all `n²`
ordered pairs of present terms, loops included, for the integer table `e = excess G`.
`Phi_1` is an L1 distance of a 1-cochain `H` from the image of the coboundary `d_0`:
`Σ_links |H(x, y) − (T y − T x)|`, least over potentials `T`. The carrier caveat in
`GaugeCostDistance` left the translation between the two open. This module carries it.

## Results

* `gridSum_split`: the `n²` grid splits into the diagonal, the pairs `x < y`, and the pairs
  `x > y` read as `x < y` with the arguments exchanged.
* `shiftSum_doubled` (every table): the shift sum at `g` is the loop sum plus the unit-weight
  objective `phi1` on the complete graph `K_n` with links `x → y` (`x < y`) counted twice, once
  with the cochain `e(x, y)` and once with the cochain `−e(y, x)`, both against the same
  potential `g`. Each ordered pair is one row `K = e` of the linear system with
  `(M γ)(x, y) = γ y − γ x`; the loop rows have `(M γ)(x, x) = 0` and no shift moves them.
  The identity holds at each `g`; it does not pass to the least values (`swapState_least_gap`).
* `shiftSum_antisymmetric`: for a table antisymmetric on the present terms (loops then vanish),
  the shift sum at `g` is exactly `2 * phi1 n e g`. The factor two is the two orders of each
  unordered pair.
* `cost3_antisymmetric_iff`: for such a well-formed state the change cost is
  `n + 2 · min_T phi1 n e T` (a cost exists by `GaugeCostDistance.cost3_exists`); `Phi_1` on `K_n`
  and the shift sum have the same minimisers (`minimisers_agree`).
* `shiftSum_ge_twoWay` (every table): whatever `g`, the shift sum is at least the loop sum plus
  `Σ_{x<y} |e(x, y) + e(y, x)|`. The loop sum is an exact additive constant of `shiftSum_doubled`
  that no shift moves; the two-way sum is a lower bound only, attained pair by pair
  (`pair_floor_attained`) but in general not by one potential for all pairs at once. Neither has
  a 1-cochain counterpart (`Same3.loop`, `Same3.twoWay` of `GaugeCostDistance`).
* `path_vs_complete`, `tri_cost`: the translation is to `K_n`; it differs from `Phi_1` on the
  path `0 − 1 − 2` already on three terms. The antisymmetric table with `e(0,1) = 1` is repaired
  at zero cost on the path but `Phi_1` on `K_3` is `1`; the state `triState` with one `r(0,1)` and
  one `s(1,0)` has this table and change cost `3 + 2 · 1` (`tri_cost`). The shift sum counts the
  pairs off a declared complex as links with cochain zero.
* `swapState_least_gap`: for the table `e(0,1) = e(1,0) = 1` on two terms the least shift sum is
  `2`, while the loop sum is `0` and the least `phi1` with `e(x, y)` and with `−e(y, x)` are
  both `0`. For tables that are not antisymmetric the least shift sum is not the loop sum plus
  the two least `phi1` values.

## The minima: task, comparison class, cost

* `cost3_antisymmetric_iff`: task, class and cost of `GaugeCostDistance.Cost3` (reach a state of
  the result of `G` from the empty state by `PairExcessCost.Step` changes, counted); value
  `n + 2 · min_T phi1 n (excess G) T`, `T` ranging over all `Nat → Int`.
* `phi1_K3_least`, `path_vs_complete`: task make `phi1` least; class all potentials
  `T : Nat → Int`; cost the unit-weight sum over the declared oriented pairs.

Layer: operational specification. A carrier translation between two declared L1 objectives;
no physical reading.

## Receipts

* `S0_lean_core_host`: Lean 4.33 core; axioms `propext` and `Quot.sound` only.
* The receipts of `GaugeCostDistance` for every statement that goes through `Cost3`.
* The presentation of ordered pairs as oriented links `x → y` with `x < y` on the complete
  graph, unit weight, the reverse pair read with the cochain negated, is a definition here
  (`phi1`, `shiftSum_doubled`): it is the presentation OWE-37 asked to have stated.
-/

namespace WitnessedDifference.ShiftSumPhiOne

open WitnessedDifference.PairExcessCost
open WitnessedDifference.GaugeCostDistance

/-! ## Sums over the pairs `x < y` -/

/-- Sum of `F x y` over the pairs `x < y < n`. -/
def upper : Nat → (Nat → Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, F => upper k F + rowSum k (fun x => F x k)

theorem rowSum_mono {n : Nat} {g h : Nat → Nat} (e : ∀ x, x < n → g x ≤ h x) :
    rowSum n g ≤ rowSum n h := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [rowSum]
    exact Nat.add_le_add (ih fun x hx => e x (by omega)) (e k (by omega))

theorem upper_congr {n : Nat} {F F' : Nat → Nat → Nat}
    (e : ∀ x y, x < y → y < n → F x y = F' x y) : upper n F = upper n F' := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [upper]
    rw [ih (fun x y hxy hy => e x y hxy (by omega)),
      rowSum_congr (fun x hx => e x k hx (by omega))]

theorem upper_mono {n : Nat} {F F' : Nat → Nat → Nat}
    (e : ∀ x y, x < y → y < n → F x y ≤ F' x y) : upper n F ≤ upper n F' := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [upper]
    exact Nat.add_le_add (ih fun x y hxy hy => e x y hxy (by omega))
      (rowSum_mono fun x hx => e x k hx (by omega))

theorem upper_add (n : Nat) (F F' : Nat → Nat → Nat) :
    upper n (fun x y => F x y + F' x y) = upper n F + upper n F' := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [upper, ih, rowSum_add]
    omega

theorem gridSum_succ (k : Nat) (F : Nat → Nat → Nat) :
    gridSum (k + 1) F =
      gridSum k F + rowSum k (fun x => F x k) + rowSum k (fun y => F k y) + F k k := by
  unfold gridSum
  simp only [rowSum, rowSum_add]
  omega

/-- The grid splits into the diagonal, the pairs above it, and the pairs below it. -/
theorem gridSum_split (n : Nat) (F : Nat → Nat → Nat) :
    gridSum n F = rowSum n (fun x => F x x) + upper n F + upper n (fun x y => F y x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [gridSum_succ, ih]
    simp only [upper, rowSum]
    omega

/-! ## The objectives -/

/-- Unit-weight L1 objective of the 1-cochain `H` against the potential `T` on the complete
graph `K_n`, links oriented `x → y` for `x < y`, coboundary `(d_0 T)(x, y) = T y − T x`. -/
def phi1 (n : Nat) (H : Nat → Nat → Int) (T : Nat → Int) : Nat :=
  upper n (fun x y => (H x y - (T y - T x)).natAbs)

/-- The loop part of the table: no shift moves it. -/
def loopSum (G : St) : Nat := rowSum G.n (fun x => (excess G x x).natAbs)

/-- The two-way part of the table: `Σ_{x<y} |e(x, y) + e(y, x)|`; no shift moves it. -/
def twoWaySum (G : St) : Nat := upper G.n (fun x y => (excess G x y + excess G y x).natAbs)

/-! ## The translation -/

/-- Every table: the shift sum is the loop sum plus `phi1` on `K_n` doubled, once with the
cochain `e(x, y)` and once with `−e(y, x)`, against the same potential. -/
theorem shiftSum_doubled (G : St) (g : Nat → Int) :
    shiftSum G g = loopSum G + phi1 G.n (excess G) g +
      phi1 G.n (fun x y => -excess G y x) g := by
  unfold shiftSum loopSum phi1
  rw [gridSum_split]
  have hd : rowSum G.n (fun x => (excess G x x + (g x - g x)).natAbs) =
      rowSum G.n (fun x => (excess G x x).natAbs) :=
    rowSum_congr fun x _ => by rw [Int.sub_self, Int.add_zero]
  have hu : upper G.n (fun x y => (excess G x y + (g x - g y)).natAbs) =
      upper G.n (fun x y => (excess G x y - (g y - g x)).natAbs) :=
    upper_congr fun x y _ _ => by congr 1; omega
  have hl : upper G.n (fun x y => (excess G y x + (g y - g x)).natAbs) =
      upper G.n (fun x y => (-excess G y x - (g y - g x)).natAbs) :=
    upper_congr fun x y _ _ => by
      rw [← Int.natAbs_neg (-excess G y x - (g y - g x))]
      congr 1; omega
  rw [hd, hu, hl]

/-- Antisymmetry on the present terms forces the loops to vanish. -/
theorem loopSum_antisymmetric {G : St}
    (hA : ∀ x y, x < G.n → y < G.n → excess G y x = -excess G x y) : loopSum G = 0 := by
  unfold loopSum
  rw [rowSum_congr (h := fun _ => 0) (fun x hx => by
      have := hA x x hx hx
      have h0 : excess G x x = 0 := by omega
      rw [h0]; rfl), rowSum_zero]

/-- Antisymmetric tables: the shift sum at `g` is exactly twice `phi1` on `K_n` at `g`. -/
theorem shiftSum_antisymmetric {G : St}
    (hA : ∀ x y, x < G.n → y < G.n → excess G y x = -excess G x y) (g : Nat → Int) :
    shiftSum G g = 2 * phi1 G.n (excess G) g := by
  rw [shiftSum_doubled, loopSum_antisymmetric hA]
  have : phi1 G.n (fun x y => -excess G y x) g = phi1 G.n (excess G) g :=
    upper_congr fun x y hxy hy => by
      dsimp only
      rw [hA x y (by omega) hy, Int.neg_neg]
  rw [this]
  omega

/-- The change cost of a well-formed antisymmetric state is `n` plus twice the least `Phi_1`
on `K_n`. -/
theorem cost3_antisymmetric_iff {G : St} (hG : G.WF)
    (hA : ∀ x y, x < G.n → y < G.n → excess G y x = -excess G x y) {c : Nat} :
    Cost3 G c ↔ (∃ T, c = G.n + 2 * phi1 G.n (excess G) T) ∧
      ∀ T, c ≤ G.n + 2 * phi1 G.n (excess G) T := by
  rw [cost3_iff_min hG]
  simp only [shiftSum_antisymmetric hA]

/-- Antisymmetric tables: a potential is least for the shift sum iff it is least for `Phi_1`. -/
theorem minimisers_agree {G : St}
    (hA : ∀ x y, x < G.n → y < G.n → excess G y x = -excess G x y) (T : Nat → Int) :
    (∀ g, shiftSum G T ≤ shiftSum G g) ↔
      ∀ g, phi1 G.n (excess G) T ≤ phi1 G.n (excess G) g := by
  simp only [shiftSum_antisymmetric hA]
  constructor
  · intro h g; have := h g; omega
  · intro h g; have := h g; omega

/-! ## The residual no shift moves -/

/-- Every table and every shift: the shift sum is at least the loop sum plus the two-way sum. -/
theorem shiftSum_ge_twoWay (G : St) (g : Nat → Int) :
    loopSum G + twoWaySum G ≤ shiftSum G g := by
  rw [shiftSum_doubled]
  unfold twoWaySum phi1
  dsimp only
  have : upper G.n (fun x y => (excess G x y + excess G y x).natAbs) ≤
      upper G.n (fun x y => (excess G x y - (g y - g x)).natAbs +
        (-excess G y x - (g y - g x)).natAbs) :=
    upper_mono fun x y _ _ => by
      have h := Int.natAbs_add_le (excess G x y - (g y - g x)) (-(-excess G y x - (g y - g x)))
      rw [Int.natAbs_neg] at h
      have e : excess G x y - (g y - g x) + -(-excess G y x - (g y - g x)) =
          excess G x y + excess G y x := by omega
      rw [e] at h
      exact h
  rw [upper_add] at this
  omega

/-- One pair: its two rows cost at least `|a + b|` whatever the shift `d`, and `d = a` attains it. -/
theorem pair_floor_attained (a b : Int) :
    (∀ d : Int, (a + b).natAbs ≤ (a - d).natAbs + (b + d).natAbs) ∧
      (a - a).natAbs + (b + a).natAbs = (a + b).natAbs := by
  refine ⟨fun d => ?_, ?_⟩
  · have h := Int.natAbs_add_le (a - d) (b + d)
    have e : a - d + (b + d) = a + b := by omega
    rw [e] at h; exact h
  · rw [Int.sub_self, Int.add_comm b a, Int.natAbs_zero, Nat.zero_add]

/-! ## Fixture: `K_n` and no sparser complex -/

/-- The antisymmetric table on three terms with `e(0,1) = 1`, `e(1,0) = −1`, zero elsewhere. -/
def tri (x y : Nat) : Int :=
  if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 0 then -1 else 0

/-- `Phi_1` on the path `0 → 1 → 2` (links `01`, `12` only). -/
def phiPath (T : Nat → Int) : Nat :=
  (tri 0 1 - (T 1 - T 0)).natAbs + (tri 1 2 - (T 2 - T 1)).natAbs

theorem phi1_K3_unfold (T : Nat → Int) :
    phi1 3 tri T = (tri 0 1 - (T 1 - T 0)).natAbs + (tri 0 2 - (T 2 - T 0)).natAbs +
      (tri 1 2 - (T 2 - T 1)).natAbs := by
  simp only [phi1, upper, rowSum]
  omega

/-- On `K_3`, `Phi_1` of `tri` is at least one for every potential, and equals one at `T = 0`. -/
theorem phi1_K3_least : (∀ T, 1 ≤ phi1 3 tri T) ∧ phi1 3 tri (fun _ => 0) = 1 := by
  refine ⟨fun T => ?_, by decide⟩
  rw [phi1_K3_unfold]
  have t01 : tri 0 1 = 1 := rfl
  have t02 : tri 0 2 = 0 := rfl
  have t12 : tri 1 2 = 0 := rfl
  rw [t01, t02, t12]
  have h := Int.natAbs_add_le (1 - (T 1 - T 0)) (0 - (T 2 - T 1))
  have h2 := Int.natAbs_add_le ((1 - (T 1 - T 0)) + (0 - (T 2 - T 1))) (-(0 - (T 2 - T 0)))
  rw [Int.natAbs_neg] at h2
  have e : (1 - (T 1 - T 0)) + (0 - (T 2 - T 1)) + -(0 - (T 2 - T 0)) = 1 := by omega
  rw [e] at h2
  omega

/-- The path repairs `tri` at cost zero; the complete graph cannot go below one. -/
theorem path_vs_complete :
    phiPath (fun x => if x = 0 then 0 else 1) = 0 ∧ ∀ T, 1 ≤ phi1 3 tri T := by
  exact ⟨by decide, phi1_K3_least.1⟩

/-- The state with one `r(0,1)` and one `s(1,0)` on three terms. -/
def triState : St := ⟨3, [⟨.r, 0, 1⟩, ⟨.s, 1, 0⟩]⟩

theorem triState_table_fin : ∀ x y : Fin 3, excess triState x y = tri x y := by decide

theorem triState_table (x y : Nat) (hx : x < 3) (hy : y < 3) : excess triState x y = tri x y :=
  triState_table_fin ⟨x, hx⟩ ⟨y, hy⟩

theorem triState_antisymmetric_fin :
    ∀ x y : Fin 3, excess triState y x = -excess triState x y := by decide

/-- `triState` has the table `tri`, and its change cost is `3 + 2 · 1`. -/
theorem tri_cost : Cost3 triState (3 + 2 * 1) := by
  have hn : triState.n = 3 := rfl
  have hwf : triState.WF := by
    intro a ha; simp [triState] at ha; rcases ha with rfl | rfl <;> decide
  have hA : ∀ x y, x < triState.n → y < triState.n → excess triState y x = -excess triState x y :=
    fun x y hx hy => triState_antisymmetric_fin ⟨x, hn ▸ hx⟩ ⟨y, hn ▸ hy⟩
  have hphi : ∀ T, phi1 3 (excess triState) T = phi1 3 tri T := fun T => by
    exact upper_congr fun x y hxy hy => by
      show ((excess triState x y) - _).natAbs = (tri x y - _).natAbs
      rw [triState_table x y (by omega) hy]
  rw [cost3_antisymmetric_iff hwf hA, hn]
  simp only [hphi]
  refine ⟨⟨fun _ => 0, ?_⟩, fun T => ?_⟩
  · rw [phi1_K3_least.2]
  · have := phi1_K3_least.1 T; omega

/-! ## Fixture: the least shift sum is not a sum of least `Phi_1` values -/

/-- The state with one `r(0,1)` and one `r(1,0)` on two terms: `e(0,1) = e(1,0) = 1`. -/
def swapState : St := ⟨2, [⟨.r, 0, 1⟩, ⟨.r, 1, 0⟩]⟩

/-- For the table `e(0,1) = e(1,0) = 1` the least shift sum is `2`, while the loop sum is `0`
and `phi1` with the cochain `e(x, y)` and with `−e(y, x)` each reach `0` at some potential:
`shiftSum_doubled` holds at each `g`, but the least shift sum is not the loop sum plus the two
least `phi1` values. -/
theorem swapState_least_gap :
    (∀ g, 2 ≤ shiftSum swapState g) ∧ shiftSum swapState (fun _ => 0) = 2 ∧
      loopSum swapState = 0 ∧ phi1 2 (excess swapState) (fun x => (x : Int)) = 0 ∧
      phi1 2 (fun x y => -excess swapState y x) (fun x => -(x : Int)) = 0 := by
  have h2 : twoWaySum swapState = 2 := by decide
  have h0 : loopSum swapState = 0 := by decide
  refine ⟨fun g => ?_, by decide, h0, by decide, by decide⟩
  have := shiftSum_ge_twoWay swapState g
  omega

end WitnessedDifference.ShiftSumPhiOne
