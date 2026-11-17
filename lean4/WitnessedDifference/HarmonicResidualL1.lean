/-
Harmonic residual against the least L1 residual (DER-11020; discharges OWE-3464).

Core only, no imports. Source of the claim: the legacy file `phi1_d_sel.rs`, read through
`dag/derivations/integration/rust_source_review_2026-11-12/pass2/slice_03_tfqm_wdp_g3.md`,
row `phi1_d_sel.rs`. Nothing is copied; the two fixtures are restated with a scale `c`.

An edge claim `ω` on a directed graph is repaired by a vertex potential `u`; the residual on
an edge `a → b` is `ω - (u b - u a)`. A residual is balanced when at every vertex the residual
flowing in equals the residual flowing out. The cost of a residual is the sum of the absolute
values of its entries.

* On the 3-cycle with claim `(3c, 0, 0)` the balanced residual is `(c, c, c)`, and its cost
  `3·|c|` is the least cost over all potentials.
* On two triangles that share an edge, with claim `4c` on the shared edge, the balanced residual
  is `(2c, c, c, c, c)` with cost `6·|c|`, while the least cost over all potentials is `4·|c|`.

Minimum: task, repair the claim by a vertex potential; comparison class, every `Int` potential;
cost measure, the sum of absolute residuals with unit weights.

Not stated here: that the balanced residual is the least-squares one. That reading is the
energy identity of DER-199 (`split_energy`) and is not restated.
-/

namespace WitnessedDifference.HarmonicResidualL1

/-! ## The 3-cycle `0 → 1 → 2 → 0` -/

/-- Residual of the claim `(w, 0, 0)` under the potential `(a, b, c)`. -/
def triResidual (w a b c : Int) : Int × Int × Int :=
  (w - (b - a), 0 - (c - b), 0 - (a - c))

/-- Balanced at the three vertices: residual in equals residual out. -/
def TriBalanced (r : Int × Int × Int) : Prop :=
  r.2.2 = r.1 ∧ r.1 = r.2.1 ∧ r.2.1 = r.2.2

def triCost (r : Int × Int × Int) : Nat :=
  r.1.natAbs + r.2.1.natAbs + r.2.2.natAbs

/-- The potential `(0, 2c, c)` leaves the residual `(c, c, c)`. -/
theorem tri_harmonic_residual (c : Int) :
    triResidual (3 * c) 0 (2 * c) c = (c, c, c) := by
  have e1 : 3 * c - (2 * c - 0) = c := by omega
  have e2 : 0 - (c - 2 * c) = c := by omega
  have e3 : 0 - (0 - c) = c := by omega
  unfold triResidual
  rw [e1, e2, e3]

theorem tri_harmonic_balanced (c : Int) : TriBalanced (c, c, c) :=
  ⟨rfl, rfl, rfl⟩

/-- A balanced residual of the claim `(3c, 0, 0)` is `(c, c, c)`, whatever the potential. -/
theorem tri_balanced_unique (c a b d : Int)
    (h : TriBalanced (triResidual (3 * c) a b d)) :
    triResidual (3 * c) a b d = (c, c, c) := by
  dsimp only [TriBalanced, triResidual] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : 3 * c - (b - a) = c := by omega
  have e2 : 0 - (d - b) = c := by omega
  have e3 : 0 - (a - d) = c := by omega
  unfold triResidual
  rw [e1, e2, e3]

theorem tri_harmonic_cost (c : Int) : triCost (c, c, c) = 3 * c.natAbs := by
  simp only [triCost]
  omega

/-- Every potential costs at least `3·|c|` on the claim `(3c, 0, 0)`. -/
theorem tri_lower_bound (c a b d : Int) :
    3 * c.natAbs ≤ triCost (triResidual (3 * c) a b d) := by
  simp only [triCost, triResidual]
  omega

/-- On the 3-cycle the balanced residual attains the least cost. -/
theorem tri_harmonic_is_l1_minimal (c a b d : Int) :
    triCost (c, c, c) ≤ triCost (triResidual (3 * c) a b d) := by
  rw [tri_harmonic_cost]
  exact tri_lower_bound c a b d

/-! ## Two triangles on a shared edge

Vertices `0, 1, 2, 3`. Edges in order: `0 → 1` (shared), `1 → 2`, `2 → 0`, `1 → 3`, `3 → 0`.
The claim is `w` on the shared edge and `0` elsewhere. -/

abbrev R5 := Int × Int × Int × Int × Int

/-- Residual under the potential `(u0, u1, u2, u3)`. -/
def twoResidual (w u0 u1 u2 u3 : Int) : R5 :=
  (w - (u1 - u0), 0 - (u2 - u1), 0 - (u0 - u2), 0 - (u3 - u1), 0 - (u0 - u3))

/-- Balanced at the four vertices: residual in equals residual out. -/
def TwoBalanced (r : R5) : Prop :=
  r.2.2.1 + r.2.2.2.2 = r.1 ∧          -- vertex 0
  r.1 = r.2.1 + r.2.2.2.1 ∧            -- vertex 1
  r.2.1 = r.2.2.1 ∧                    -- vertex 2
  r.2.2.2.1 = r.2.2.2.2                -- vertex 3

def twoCost (r : R5) : Nat :=
  r.1.natAbs + r.2.1.natAbs + r.2.2.1.natAbs + r.2.2.2.1.natAbs + r.2.2.2.2.natAbs

/-- The potential `(0, 2c, c, c)` leaves the residual `(2c, c, c, c, c)`. -/
theorem two_harmonic_residual (c : Int) :
    twoResidual (4 * c) 0 (2 * c) c c = (2 * c, c, c, c, c) := by
  have e1 : 4 * c - (2 * c - 0) = 2 * c := by omega
  have e2 : 0 - (c - 2 * c) = c := by omega
  have e3 : 0 - (0 - c) = c := by omega
  unfold twoResidual
  rw [e1, e2, e3]

theorem two_harmonic_balanced (c : Int) : TwoBalanced (2 * c, c, c, c, c) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · show c + c = 2 * c
    omega
  · show 2 * c = c + c
    omega

/-- A balanced residual of the claim `4c` on the shared edge is `(2c, c, c, c, c)`. -/
theorem two_balanced_unique (c u0 u1 u2 u3 : Int)
    (h : TwoBalanced (twoResidual (4 * c) u0 u1 u2 u3)) :
    twoResidual (4 * c) u0 u1 u2 u3 = (2 * c, c, c, c, c) := by
  dsimp only [TwoBalanced, twoResidual] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e1 : 4 * c - (u1 - u0) = 2 * c := by omega
  have e2 : 0 - (u2 - u1) = c := by omega
  have e3 : 0 - (u0 - u2) = c := by omega
  have e4 : 0 - (u3 - u1) = c := by omega
  have e5 : 0 - (u0 - u3) = c := by omega
  unfold twoResidual
  rw [e1, e2, e3, e4, e5]

theorem two_harmonic_cost (c : Int) : twoCost (2 * c, c, c, c, c) = 6 * c.natAbs := by
  simp only [twoCost]
  omega

/-- Every potential costs at least `4·|c|`. -/
theorem two_lower_bound (c u0 u1 u2 u3 : Int) :
    4 * c.natAbs ≤ twoCost (twoResidual (4 * c) u0 u1 u2 u3) := by
  simp only [twoCost, twoResidual]
  omega

/-- The zero potential costs exactly `4·|c|`: the whole claim stays on the shared edge. -/
theorem two_attained (c : Int) : twoCost (twoResidual (4 * c) 0 0 0 0) = 4 * c.natAbs := by
  simp only [twoCost, twoResidual]
  omega

/-- For a nonzero claim the balanced residual costs strictly more than the least cost. -/
theorem two_harmonic_not_l1_minimal (c : Int) (hc : c ≠ 0) :
    twoCost (twoResidual (4 * c) 0 0 0 0) < twoCost (2 * c, c, c, c, c) := by
  rw [two_attained, two_harmonic_cost]
  omega

/-- Every balanced residual of a nonzero claim misses the least cost. -/
theorem two_no_balanced_minimiser (c u0 u1 u2 u3 : Int) (hc : c ≠ 0)
    (h : TwoBalanced (twoResidual (4 * c) u0 u1 u2 u3)) :
    twoCost (twoResidual (4 * c) 0 0 0 0) < twoCost (twoResidual (4 * c) u0 u1 u2 u3) := by
  rw [two_balanced_unique c u0 u1 u2 u3 h]
  exact two_harmonic_not_l1_minimal c hc

/-- The legacy fixture values: claim 3 on the 3-cycle, cost 3; claim 4 on the shared edge,
balanced cost 6 against least cost 4. -/
theorem legacy_fixture_values :
    triCost (1, 1, 1) = 3 ∧ twoCost (2, 1, 1, 1, 1) = 6 ∧ twoCost (twoResidual 4 0 0 0 0) = 4 := by
  decide

end WitnessedDifference.HarmonicResidualL1
