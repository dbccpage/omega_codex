import WitnessedDifference.Obstruction

/-!
# Weighted L1 minimum on a k-cycle: w_min * |h|, ties, and the C4 fixture

Source: PFP (proposal_fidelity_protocol_pfp) at revision
8050c66900899771766f33e8f5fdd200b7dd9120, paths
`papers/pfp/004_pfp_native_verification_and_evidence_custody/lean4/SparseLanding.lean`,
`.../lean4/SparseLandingGeneral.lean` (`margin_le_dirDeriv`, `dirDeriv_pos`),
`.../docs/completion_supplement.md`,
`papers/pfp/publication/author_review_2026_10_23/027/paper.md` (Theorem 2),
`education/004_oepfp/math/10_finite_qm_certificate_scope.md` (worked example),
`education/004_oepfp/curriculum/scenes/scene1_symbol_game_state_machine.py` (the
"nearest coboundary" repair), `wiki/Rewriting-PFP-Graph-Prompts.md` (Prompts 3 and 4).
This module is a Lean 4.33 core-only reconstruction, not a copy: carrier, cost,
proofs and fixtures are written from the statements.

Layer: structural obstruction over the comparison class of all `Int` potentials on a
`k`-cycle. It is a finite-sum identity and inequality over `Int`. It is not an
operational specification, not a performed witnessing, and not a statement about any
physical system or institution.

Content. The cycle has `k` edges; edge `e < k` runs from vertex `e` to vertex
`(e + 1) % k`. `cobd_sum_zero` carries that the coboundary of any potential sums to
zero around the cycle. `cycle_lower_bound` states `wmin * |h| <= cost` for every
potential, where `h` is the holonomy (the sum of the claims) and `wmin` is a
nonnegative lower bound of the weights; it is obtained from
`Obstruction.dual_certificate_lower_bound` with the constant dual `+-wmin`.
`cycle_attained` states that a potential exists whose cost is `w j * |h|` for any edge
`j`, and `cycle_minimum` combines both: with `w j = wmin` on a lightest edge the
minimum is `wmin * |h|`. `cycle_unit_minimum` is the unit-weight case `Phi1 = |h|` (no `k >= 1` hypothesis is
needed: for `k = 0` both sides are zero).
`cycle_unique_residual` states that if edge `j` is strictly lightest and its weight is
nonnegative, every potential whose cost equals `w j * |h|` (the minimum, by
`cycle_minimum` with `wmin = w j`) leaves residual `h` on `j` and zero elsewhere
(potentials themselves are unique only up to an additive constant, so uniqueness is
stated for the residual). The hypothesis `h != 0` of the spec is not used and is
dropped. `tie_two_minimisers` is the unit-triangle tie. `margin_le_dirDeriv` is a
null-space-margin inequality for weighted coordinates with supplied sign and support
bits. The fixtures are the C4 cycle (`c4_*`) and the CUT versus projection triangle
on weights (1, 2, 2) (`cut_*`, `proj_*`).
The k = 4 case with nonnegative residuals and the identity
`weightedL1 m r - m.e0 * S = sum (m.ei - m.e0) * r.ei` is
`WitnessedDifference.WdpBatch9.weighted_l1_unique_minimal_mass_concentration`
(lean4/WitnessedDifference/WdpBatch9.lean); it is cited, not imported, and is the
`k = 4` shadow of `cycle_unique_residual` restricted to nonnegative residuals.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `S5_additive_cost_target`: the cost measure is the additive weighted sum
  `sum w_e * |c_e - (d0 u)_e|` over the edge list.
* Chosen carrier: claims, weights and potentials are functions `Nat -> Int` read only at
  indices below `k`; edge `e` is the pair of vertices `e` and `(e + 1) % k`.
* Integer arithmetic only, no division: rational claims or weights follow by clearing
  denominators (multiply through by a common denominator). This is stated here, not
  formalised.
* The sign bit and support bit in the margin lemma are supplied data, not computed from
  an optimal residual; the inequality holds for every choice of those bits.
* `Int` literals and `decide` on `List.range 3` and `List.range 4` fixtures.

Restated. The legacy `land_cycle_witness` "nearest coboundary" is not unique under
equal weights: `tie_two_minimisers` carries two distinct minimisers on the unit
triangle. On the fixture here (claims (1, 3, 0), holonomy 4) the CUT, which puts all
residual on the last edge as the scene's repair does, attains the unit-weight
minimum 4 (`cut_unit_weights_cost` gives its cost, `tie_two_minimisers` the lower
bound) but costs strictly more than the minimum under weights (1, 2, 2) (`cut_cost`,
`cut_not_minimal`, `cut_minimum_value`). The legacy scene declares no weights and calls
its repair a projection; that the CUT is not a weighted L1 minimiser is a finding of
the integration audit, true only relative to the weights (1, 2, 2), and is stated that
way. The legacy data are claims (1, 1, 1) with holonomy 3, where the CUT costs 3 under
unit weights (the minimum there) and 6 under weights (1, 2, 2) against the minimum 3;
the fixture uses claims (1, 3, 0) so that the spread residual (2, 1, 1) is integral,
and its costs under weights (1, 2, 2) are 4 for the residual (4, 0, 0) (`l1_cost`,
`cut_minimum_value`), 8 for the CUT (`cut_cost`) and 6 for the spread residual
(`proj_cost`). The spec's hypothesis `h != 0` for uniqueness is unused by the
argument and is dropped. The legacy margin lemma carried `Bool` sign data read as a
real sign of an optimal residual; here the inequality is shown to hold for any bits.
Weights are `Int` with `0 <= wmin <= w e` rather than `Nat` with `w e > 0`; the
positive case is a special case.

Left out: Q-valued statements (transfer by clearing denominators is not formalised);
arbitrary real-valued statements require a separate argument;
convexity closure of the legacy Theorem 5.3 prose (a minimiser has nonnegative
directional derivative); the claim that the least-squares projection is the weighted
least-squares minimiser (only its stationarity data `w_e * r_e` constant is decided,
`proj_stationary`); graphs other than the cycle.

Negative fixtures. `tie_two_minimisers` (two minimisers, so no uniqueness without a
strictly lightest edge); `c4_dual_conservation_fails` (the vector (-1, -1, -1, 0)
fails conservation at vertex 0); `cut_not_minimal` and `proj_not_minimal` (CUT and
projection residuals are not minimisers under weights (1, 2, 2));
`margin_needs_nonneg_weight` (a negative weight breaks the margin inequality).

Task: zero the circulation `h` (make the claims a coboundary). Comparison class: all
`Int` potentials `u`. Cost measure: `sum_e w_e * |c_e - (u_(e+1) - u_e)|`. The minimum
`wmin * |h|` is claimed only for that task, class and measure.
-/

namespace WitnessedDifference.CycleL1Minimum

open WitnessedDifference.Obstruction

/-! ## Sum lemmas -/

theorem sumOver_append {E : Type} (xs ys : List E) (g : E → Int) :
    sumOver (xs ++ ys) g = sumOver xs g + sumOver ys g := by
  induction xs with
  | nil => simp only [List.nil_append, sumOver_nil]; omega
  | cons x xs ih => simp only [List.cons_append, sumOver_cons, ih]; omega

theorem sumOver_range_succ (n : Nat) (g : Nat → Int) :
    sumOver (List.range (n + 1)) g = sumOver (List.range n) g + g n := by
  rw [List.range_succ, sumOver_append]
  simp only [sumOver_cons, sumOver_nil]
  omega

theorem sumOver_const_mul {E : Type} (es : List E) (a : Int) (g : E → Int) :
    sumOver es (fun e => a * g e) = a * sumOver es g := by
  induction es with
  | nil => simp only [sumOver_nil]; omega
  | cons e es ih => simp only [sumOver_cons, ih, Int.mul_add]

theorem sumOver_sub {E : Type} (es : List E) (g k : E → Int) :
    sumOver es (fun e => g e - k e) = sumOver es g - sumOver es k := by
  induction es with
  | nil => simp only [sumOver_nil]; omega
  | cons e es ih => simp only [sumOver_cons, ih]; omega

theorem sumOver_congr {E : Type} (es : List E) (g k : E → Int)
    (h : ∀ e ∈ es, g e = k e) : sumOver es g = sumOver es k := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [sumOver_cons]
      have h1 := h e List.mem_cons_self
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      omega

theorem sumOver_indicator (j : Nat) (a : Int) (n : Nat) (hj : j < n) :
    sumOver (List.range n) (fun i => if i = j then a else 0) = a := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [sumOver_range_succ]
      by_cases hjn : j < n
      · have := ih hjn
        have hne : ¬ (n = j) := by omega
        simp only [hne, ite_false]
        omega
      · have hnj : n = j := by omega
        have h0 : sumOver (List.range n) (fun i => if i = j then a else 0) = 0 := by
          have : ∀ e ∈ List.range n, (fun i => if i = j then a else 0) e = (fun _ => (0 : Int)) e := by
            intro e he
            have := List.mem_range.mp he
            have hne : ¬ (e = j) := by omega
            simp only [hne, ite_false]
          rw [sumOver_congr _ _ _ this]
          clear this
          generalize List.range n = l
          induction l with
          | nil => rfl
          | cons x xs ihl => simp only [sumOver_cons]; omega
        rw [if_pos hnj]
        omega

theorem sumOver_nonneg_zero {E : Type} (es : List E) (g : E → Int)
    (hnn : ∀ e ∈ es, 0 ≤ g e) (hz : sumOver es g = 0) : ∀ e ∈ es, g e = 0 := by
  induction es with
  | nil => intro e he; cases he
  | cons x xs ih =>
      simp only [sumOver_cons] at hz
      have hx := hnn x List.mem_cons_self
      have hrest : ∀ e ∈ xs, 0 ≤ g e := fun e he => hnn e (List.mem_cons_of_mem _ he)
      have hs : 0 ≤ sumOver xs g := by
        have := sumOver_le xs (fun _ => (0 : Int)) g hrest
        have h0 : sumOver xs (fun _ => (0 : Int)) = 0 := by
          generalize xs = l
          induction l with
          | nil => rfl
          | cons y ys ihl => simp only [sumOver_cons]; omega
        omega
      have hgx : g x = 0 := by omega
      have hxs : sumOver xs g = 0 := by omega
      intro e he
      cases List.mem_cons.mp he with
      | inl h => rw [h]; exact hgx
      | inr h => exact ih hrest hxs e h

/-! ## Absolute value facts (reusing `Obstruction.qabs`) -/

theorem qabs_nonneg (x : Int) : 0 ≤ qabs x := by
  unfold qabs; split <;> omega

theorem qabs_add_le (a b : Int) : qabs (a + b) ≤ qabs a + qabs b := by
  unfold qabs; split <;> split <;> split <;> omega

theorem qabs_eq_zero (x : Int) (h : qabs x = 0) : x = 0 := by
  unfold qabs at h; split at h <;> omega

theorem qabs_sum_le {E : Type} (es : List E) (g : E → Int) :
    qabs (sumOver es g) ≤ sumOver es (fun e => qabs (g e)) := by
  induction es with
  | nil => simp only [sumOver_nil]; unfold qabs; omega
  | cons e es ih =>
      simp only [sumOver_cons]
      have := qabs_add_le (g e) (sumOver es g)
      omega

/-! ## The cycle -/

/-- Coboundary of a potential on edge `e` of the `k`-cycle. -/
def cobd (k : Nat) (u : Nat → Int) (e : Nat) : Int := u ((e + 1) % k) - u (e % k)

/-- Holonomy: the sum of the claims around the cycle. -/
def hol (k : Nat) (c : Nat → Int) : Int := sumOver (List.range k) c

/-- Weighted L1 cost of repairing claims `c` by potential `u`. -/
def cost (k : Nat) (w c : Nat → Int) (u : Nat → Int) : Int :=
  sumOver (List.range k) (fun e => w e * qabs (c e - cobd k u e))

theorem tele_sum (v : Nat → Int) (n : Nat) :
    sumOver (List.range n) (fun e => v (e + 1) - v e) = v n - v 0 := by
  induction n with
  | zero => simp only [List.range_zero, sumOver_nil]; omega
  | succ n ih => rw [sumOver_range_succ, ih]; omega

theorem cobd_sum_zero (k : Nat) (u : Nat → Int) :
    sumOver (List.range k) (cobd k u) = 0 := by
  have h := tele_sum (fun e => u (e % k)) k
  have e1 : k % k = 0 := Nat.mod_self k
  have e2 : 0 % k = 0 := Nat.zero_mod k
  simp only [e1, e2] at h
  unfold cobd
  rw [h]; omega

/-- Lower bound for every potential, via the constant dual of weak duality. -/
theorem cycle_lower_bound (k : Nat) (w c : Nat → Int) (wmin : Int)
    (hmin0 : 0 ≤ wmin) (hmin : ∀ e, e < k → wmin ≤ w e) (u : Nat → Int) :
    wmin * qabs (hol k c) ≤ cost k w c u := by
  let s : Int := if 0 ≤ hol k c then wmin else -wmin
  have hann : ∀ f : Nat → Int,
      sumOver (List.range k) (fun e => (fun _ : Nat => s) e * cobd k f e) = 0 := by
    intro f
    show sumOver (List.range k) (fun e => s * cobd k f e) = 0
    rw [sumOver_const_mul, cobd_sum_zero]; omega
  have hbd : ∀ e ∈ List.range k, -w e ≤ (fun _ : Nat => s) e ∧ (fun _ : Nat => s) e ≤ w e := by
    intro e he
    have := hmin e (List.mem_range.mp he)
    show -w e ≤ s ∧ s ≤ w e
    rcases Int.lt_or_le (hol k c) 0 with hh | hh
    · have hn : ¬ 0 ≤ hol k c := by omega
      simp only [s, hn, ite_false]; exact ⟨by omega, by omega⟩
    · simp only [s, hh, ite_true]; exact ⟨by omega, by omega⟩
  have key := dual_certificate_lower_bound (List.range k) (fun _ => s) w c
    (fun f e => cobd k f e) hann hbd u
  have hp : sumOver (List.range k) (fun e => (fun _ : Nat => s) e * c e) = s * hol k c := by
    show sumOver (List.range k) (fun e => s * c e) = s * hol k c
    rw [sumOver_const_mul]; rfl
  have hq : s * hol k c = wmin * qabs (hol k c) := by
    rcases Int.lt_or_le (hol k c) 0 with hh | hh
    · have hn : ¬ 0 ≤ hol k c := by omega
      have hq1 : qabs (hol k c) = -hol k c := by unfold qabs; split <;> omega
      simp only [s, hn, ite_false, hq1]
      rw [Int.neg_mul, Int.mul_neg]
    · have hq1 : qabs (hol k c) = hol k c := by unfold qabs; split <;> omega
      simp only [s, hh, ite_true, hq1]
  rw [hp, hq] at key
  exact key

/-- A potential whose residual is `h` on edge `j` and zero elsewhere. -/
def concPot (k : Nat) (c : Nat → Int) (j : Nat) : Nat → Int :=
  fun e => sumOver (List.range e) (fun i => c i - (if i = j then hol k c else 0))

theorem concPot_end (k : Nat) (c : Nat → Int) (j : Nat) (hj : j < k) :
    concPot k c j k = 0 := by
  unfold concPot
  rw [sumOver_sub, sumOver_indicator j _ k hj]
  unfold hol; omega

theorem concPot_cobd (k : Nat) (c : Nat → Int) (j e : Nat) (hj : j < k) (he : e < k) :
    cobd k (concPot k c j) e = c e - (if e = j then hol k c else 0) := by
  unfold cobd
  have h1 : e % k = e := Nat.mod_eq_of_lt he
  have h0 : concPot k c j 0 = 0 := rfl
  have h2 : concPot k c j ((e + 1) % k) = concPot k c j (e + 1) := by
    by_cases hlt : e + 1 < k
    · rw [Nat.mod_eq_of_lt hlt]
    · have hk : e + 1 = k := by omega
      have hm : (e + 1) % k = 0 := by rw [hk]; exact Nat.mod_self k
      rw [hm, hk, h0, concPot_end k c j hj]
  rw [h1, h2]
  show sumOver (List.range (e + 1)) _ - sumOver (List.range e) _ = _
  rw [sumOver_range_succ]; omega

theorem cycle_attained (k : Nat) (w c : Nat → Int) (j : Nat) (hj : j < k) :
    cost k w c (concPot k c j) = w j * qabs (hol k c) := by
  unfold cost
  have hpt : ∀ e ∈ List.range k,
      w e * qabs (c e - cobd k (concPot k c j) e) =
        (fun i => if i = j then w j * qabs (hol k c) else 0) e := by
    intro e he
    rw [concPot_cobd k c j e hj (List.mem_range.mp he)]
    by_cases hej : e = j
    · subst hej; simp only [ite_true]; congr 1; congr 1; omega
    · simp only [hej, ite_false]
      have : c e - (c e - 0) = 0 := by omega
      rw [this]; unfold qabs; simp
  rw [sumOver_congr _ _ _ hpt, sumOver_indicator j _ k hj]

/-- The minimum: bounded below by `wmin * |h|` for every potential and attained
when some edge `j` has weight `wmin`. -/
theorem cycle_minimum (k : Nat) (w c : Nat → Int) (wmin : Int) (j : Nat)
    (hmin0 : 0 ≤ wmin) (hmin : ∀ e, e < k → wmin ≤ w e) (hj : j < k) (hwj : w j = wmin) :
    (∀ u, wmin * qabs (hol k c) ≤ cost k w c u) ∧
      ∃ u, cost k w c u = wmin * qabs (hol k c) := by
  refine ⟨cycle_lower_bound k w c wmin hmin0 hmin, concPot k c j, ?_⟩
  rw [cycle_attained k w c j hj, hwj]

/-- Unit weights: the minimum is `|h|` (for `k = 0` both sides are zero). -/
theorem cycle_unit_minimum (k : Nat) (c : Nat → Int) :
    (∀ u, qabs (hol k c) ≤ cost k (fun _ => 1) c u) ∧
      ∃ u, cost k (fun _ => 1) c u = qabs (hol k c) := by
  cases k with
  | zero =>
      refine ⟨fun _ => ?_, fun _ => 0, ?_⟩
      · show qabs 0 ≤ 0
        decide
      · show (0 : Int) = qabs 0
        decide
  | succ k =>
      have := cycle_minimum (k + 1) (fun _ => 1) c 1 0 (by omega)
        (fun _ _ => Int.le_refl 1) (by omega) rfl
      simpa only [Int.one_mul] using this

/-- Uniqueness of the minimising residual when edge `j` is strictly lightest. -/
theorem cycle_unique_residual (k : Nat) (w c : Nat → Int) (j : Nat)
    (hj : j < k) (hw0 : 0 ≤ w j) (hlight : ∀ e, e < k → e ≠ j → w j < w e)
    (u : Nat → Int) (hcost : cost k w c u = w j * qabs (hol k c)) :
    (∀ e, e < k → e ≠ j → c e - cobd k u e = 0) ∧ c j - cobd k u j = hol k c := by
  let r : Nat → Int := fun e => c e - cobd k u e
  have hsum : sumOver (List.range k) r = hol k c := by
    show sumOver (List.range k) (fun e => c e - cobd k u e) = hol k c
    rw [sumOver_sub, cobd_sum_zero]; unfold hol; omega
  have htri : qabs (hol k c) ≤ sumOver (List.range k) (fun e => qabs (r e)) := by
    rw [← hsum]; exact qabs_sum_le _ _
  have hwq : w j * qabs (hol k c) ≤ w j * sumOver (List.range k) (fun e => qabs (r e)) :=
    Int.mul_le_mul_of_nonneg_left htri hw0
  have hdiff : sumOver (List.range k) (fun e => (w e - w j) * qabs (r e)) =
      cost k w c u - w j * sumOver (List.range k) (fun e => qabs (r e)) := by
    rw [← sumOver_const_mul]
    unfold cost
    rw [← sumOver_sub]
    apply sumOver_congr
    intro e _
    show (w e - w j) * qabs (r e) = w e * qabs (c e - cobd k u e) - w j * qabs (r e)
    rw [Int.sub_mul]
  have hnn : ∀ e ∈ List.range k, 0 ≤ (fun e => (w e - w j) * qabs (r e)) e := by
    intro e he
    have hek := List.mem_range.mp he
    show 0 ≤ (w e - w j) * qabs (r e)
    by_cases hej : e = j
    · subst hej; rw [Int.sub_self, Int.zero_mul]; exact Int.le_refl 0
    · have := hlight e hek hej
      exact Int.mul_nonneg (by omega) (qabs_nonneg _)
  have hz : sumOver (List.range k) (fun e => (w e - w j) * qabs (r e)) = 0 := by
    have hle : sumOver (List.range k) (fun e => (w e - w j) * qabs (r e)) ≤ 0 := by omega
    have hge : 0 ≤ sumOver (List.range k) (fun e => (w e - w j) * qabs (r e)) := by
      have := sumOver_le (List.range k) (fun _ => (0 : Int)) _ hnn
      have h0 : sumOver (List.range k) (fun _ => (0 : Int)) = 0 := by
        generalize List.range k = l
        induction l with
        | nil => rfl
        | cons y ys ihl => simp only [sumOver_cons]; omega
      omega
    omega
  have hall := sumOver_nonneg_zero _ _ hnn hz
  have hoff : ∀ e, e < k → e ≠ j → r e = 0 := by
    intro e hek hej
    have h0 := hall e (List.mem_range.mpr hek)
    have hpos : 0 < w e - w j := by have := hlight e hek hej; omega
    have hq : qabs (r e) = 0 := by
      have h1 : (w e - w j) * qabs (r e) = 0 := h0
      cases Int.mul_eq_zero.mp h1 with
      | inl h => omega
      | inr h => exact h
    exact qabs_eq_zero _ hq
  refine ⟨hoff, ?_⟩
  have hconc : sumOver (List.range k) r = sumOver (List.range k) (fun i => if i = j then r j else 0) := by
    apply sumOver_congr
    intro e he
    by_cases hej : e = j
    · subst hej; simp only [ite_true]
    · simp only [hej, ite_false]; exact hoff e (List.mem_range.mp he) hej
  rw [sumOver_indicator j _ k hj] at hconc
  show r j = hol k c
  omega

/-! ## Tie countermodel on the unit triangle -/

/-- A potential from a list of values (zero beyond its end). -/
def pot (l : List Int) (i : Nat) : Int := l.getD i 0

/-- Unit triangle claims (1, 3, 0), holonomy 4. -/
def triC : Nat → Int := pot [1, 3, 0]

theorem tri_hol : hol 3 triC = 4 := by decide

theorem tie_two_minimisers :
    cost 3 (fun _ => 1) triC (pot [0, -3, 0]) = 4 ∧
    cost 3 (fun _ => 1) triC (pot [0, 1, 0]) = 4 ∧
    (∀ u, 4 ≤ cost 3 (fun _ => 1) triC u) ∧
    (triC 0 - cobd 3 (pot [0, -3, 0]) 0 ≠ triC 0 - cobd 3 (pot [0, 1, 0]) 0) := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro u
  have := cycle_lower_bound 3 (fun _ => 1) triC 1 (by omega) (fun _ _ => Int.le_refl 1) u
  rw [tri_hol] at this
  have h4 : qabs 4 = 4 := by decide
  rw [h4] at this
  omega

/-! ## CUT versus projection on weights (1, 2, 2) -/

/-- Weights (1, 2, 2) on the triangle. -/
def wCut : Nat → Int := pot [1, 2, 2]

/-- Potential realising the whole residual on the lightest edge 0. -/
def l1Pot : Nat → Int := pot [0, -3, 0]
/-- CUT: the whole residual on the last edge 2 (claim 0 becomes -4). -/
def cutPot : Nat → Int := pot [0, 1, 4]
/-- Spread residual (2, 1, 1), proportional to 1/w. -/
def projPot : Nat → Int := pot [0, -1, 1]

theorem l1_cost : cost 3 wCut triC l1Pot = 4 := by decide
theorem cut_cost : cost 3 wCut triC cutPot = 8 := by decide
theorem proj_cost : cost 3 wCut triC projPot = 6 := by decide

/-- Stationarity data of the weighted least-squares spread: `w_e * r_e` is constant. -/
theorem proj_stationary :
    (∀ e, e < 3 → wCut e * (triC e - cobd 3 projPot e) = 2) ∧
    (triC 0 - cobd 3 projPot 0, triC 1 - cobd 3 projPot 1, triC 2 - cobd 3 projPot 2) = (2, 1, 1) := by
  decide

theorem cut_unit_weights_cost : cost 3 (fun _ => 1) triC cutPot = 4 := by decide

theorem cut_not_minimal : cost 3 wCut triC l1Pot < cost 3 wCut triC cutPot := by decide
theorem proj_not_minimal : cost 3 wCut triC l1Pot < cost 3 wCut triC projPot := by decide

theorem cut_minimum_value :
    (∀ u, 4 ≤ cost 3 wCut triC u) ∧ cost 3 wCut triC l1Pot = 4 := by
  refine ⟨?_, l1_cost⟩
  intro u
  have := cycle_lower_bound 3 wCut triC 1 (by omega)
    (fun e he => by
      show 1 ≤ pot [1, 2, 2] e
      have : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      rcases this with h | h | h <;> subst h <;> decide) u
  rw [tri_hol] at this
  have h4 : qabs 4 = 4 := by decide
  rw [h4] at this
  omega

theorem cut_unique_residual (u : Nat → Int) (h : cost 3 wCut triC u = 4) :
    triC 1 - cobd 3 u 1 = 0 ∧ triC 2 - cobd 3 u 2 = 0 ∧ triC 0 - cobd 3 u 0 = 4 := by
  have := cycle_unique_residual 3 wCut triC 0 (by omega) (by decide)
    (fun e he hne => by
      show (1 : Int) < pot [1, 2, 2] e
      have : e = 1 ∨ e = 2 := by omega
      rcases this with h | h <;> subst h <;> decide) u
    (by rw [h, tri_hol]; decide)
  rw [tri_hol] at this
  exact ⟨this.1 1 (by omega) (by omega), this.1 2 (by omega) (by omega), this.2⟩

/-! ## The C4 fixture -/

/-- Claims on the edges 01, 12, 23, 03 of the 4-cycle, as declared. Edge 03 is oriented
from vertex 0 to vertex 3, that is AGAINST the cycle direction (the cycle edge 3 runs
from vertex 3 to vertex 0). -/
def c4Declared : Nat → Int := pot [2, -3, 5, 7]

/-- Along-cycle claims: edge 3 runs 3 to 0 and carries the negated declared claim -7. -/
def c4Along : Nat → Int := fun e => if e = 3 then -(c4Declared e) else c4Declared e

/-- Source and target vertex of each declared edge. -/
def c4Src : List Nat := [0, 1, 2, 0]
def c4Dst : List Nat := [1, 2, 3, 3]

/-- Declared coboundary of a potential: target minus source. -/
def c4Cobd (u : Nat → Int) (e : Nat) : Int := u (c4Dst.getD e 0) - u (c4Src.getD e 0)

/-- Net flow of a vector `y` at vertex `v`: incoming minus outgoing. -/
def c4Div (y : Nat → Int) (v : Nat) : Int :=
  sumOver (List.range 4) (fun e =>
    y e * ((if c4Dst.getD e 0 = v then 1 else 0) - (if c4Src.getD e 0 = v then 1 else 0)))

theorem c4_along_edge3 : c4Along 3 = -7 ∧ hol 4 c4Along = -3 := by decide

theorem c4_potential_residual :
    (c4Declared 0 - c4Cobd (pot [0, 2, -1, 4]) 0,
     c4Declared 1 - c4Cobd (pot [0, 2, -1, 4]) 1,
     c4Declared 2 - c4Cobd (pot [0, 2, -1, 4]) 2,
     c4Declared 3 - c4Cobd (pot [0, 2, -1, 4]) 3) = (0, 0, 0, 3) := by decide

/-- Along-cycle view of the same potential: residual 0, 0, 0, -3, cost 3 = |h|. -/
theorem c4_cost_three : cost 4 (fun _ => 1) c4Along (pot [0, 2, -1, 4]) = 3 := by decide

theorem c4_along_residual_negates_declared :
    c4Along 3 - cobd 4 (pot [0, 2, -1, 4]) 3 = -(c4Declared 3 - c4Cobd (pot [0, 2, -1, 4]) 3) := by
  decide

theorem c4_minimum :
    (∀ u, 3 ≤ cost 4 (fun _ => 1) c4Along u) ∧ cost 4 (fun _ => 1) c4Along (pot [0, 2, -1, 4]) = 3 := by
  refine ⟨?_, c4_cost_three⟩
  intro u
  have := (cycle_unit_minimum 4 c4Along).1 u
  have hh : hol 4 c4Along = -3 := c4_along_edge3.2
  rw [hh] at this
  have h3 : qabs (-3) = 3 := by decide
  rw [h3] at this
  exact this

theorem c4_dual_feasible :
    (∀ v, v < 4 → c4Div (pot [-1, -1, -1, 1]) v = 0) ∧
    (∀ e, e < 4 → -1 ≤ pot [-1, -1, -1, 1] e ∧ pot [-1, -1, -1, 1] e ≤ 1) ∧
    sumOver (List.range 4) (fun e => pot [-1, -1, -1, 1] e * c4Declared e) = 3 := by
  refine ⟨?_, ?_, by decide⟩
  · intro v hv
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases this with h | h | h | h <;> subst h <;> decide
  · intro e he
    have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases this with h | h | h | h <;> subst h <;> decide

theorem c4_dual_conservation_fails : c4Div (pot [-1, -1, -1, 0]) 0 ≠ 0 := by decide

/-- The constant dual of the general theorem, on the along-cycle claims. -/
theorem c4_constant_dual : sumOver (List.range 4) (fun e => (-1 : Int) * c4Along e) = 3 := by
  decide

/-! ## Null-space margin with supplied sign and support data -/

/-- A coordinate: weight, value, a supplied sign bit and a support bit. -/
structure Coord where
  wt : Int
  val : Int
  sgn : Bool
  supp : Bool

/-- Directional-derivative term: signed on the support, absolute off it. -/
def termD (c : Coord) : Int :=
  if c.supp then (if c.sgn then c.wt * c.val else -(c.wt * c.val)) else c.wt * qabs c.val

/-- Margin term: off-support mass minus on-support mass. -/
def termM (c : Coord) : Int :=
  if c.supp then -(c.wt * qabs c.val) else c.wt * qabs c.val

theorem term_le (c : Coord) (hw : 0 ≤ c.wt) : termM c ≤ termD c := by
  have h3 : c.wt * c.val ≤ c.wt * qabs c.val ∧ -(c.wt * c.val) ≤ c.wt * qabs c.val := by
    rcases Int.lt_or_le c.val 0 with hv | hv
    · have hq : qabs c.val = -c.val := by unfold qabs; simp only [hv, ite_true]
      rw [hq, Int.mul_neg]
      have : c.wt * c.val ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos hw (by omega)
      exact ⟨by omega, by omega⟩
    · have hv' : ¬ c.val < 0 := by omega
      have hq : qabs c.val = c.val := by unfold qabs; simp only [hv', ite_false]
      rw [hq]
      have : 0 ≤ c.wt * c.val := Int.mul_nonneg hw hv
      exact ⟨by omega, by omega⟩
  unfold termM termD
  split <;> (try split) <;> omega

theorem margin_le_dirDeriv (L : List Coord) (hw : ∀ c ∈ L, 0 ≤ c.wt) :
    sumOver L termM ≤ sumOver L termD :=
  sumOver_le L termM termD (fun c hc => term_le c (hw c hc))

theorem dirDeriv_pos (L : List Coord) (hw : ∀ c ∈ L, 0 ≤ c.wt)
    (hm : 0 < sumOver L termM) : 0 < sumOver L termD := by
  have := margin_le_dirDeriv L hw
  omega

theorem margin_needs_nonneg_weight :
    ∃ c : Coord, termD c < termM c := ⟨⟨-1, 1, true, true⟩, by decide⟩

end WitnessedDifference.CycleL1Minimum
