import WitnessedDifference.InnerBookkeeping

/-!
# Operational Inner-Slot Splitting Without Complex Multiplication (`DER-12308`)

Lean 4.33.0 core formalization (`zero placeholders`, `zero Classical.choice`, axioms strictly
within `propext` and `Quot.sound`) testing on `OWE-10300` and the L1-to-L2 bridge nodes (`DER-11040`,
`OWE-14`, `OWE-15`, `DER-262`, `IMG-03`) whether any independent operational record term supplies
the inner splitting equality `q(1, 1) = q(1, 0) + q(0, 1)` without assuming complex multiplication:

1. **Disjoint-support additivity (`DER-11040` without `AxisHomogeneous`) equals `IntrinsicSplit`:**
   - `inner_disjoint_additive_iff_split`: for any `q : G → Rat` (no quadraticity assumed),
     slot-disjoint additivity `InnerDisjointAdditive q` holds iff `q (0, 0) = 0 ∧ IntrinsicSplit q`.
   - `der11040_full_incompatible_with_outer_mixing`: importing full `DER-11040` (`InnerDisjointAdditive`
     together with degree-1 `InnerAxisHomogeneous`) onto the inner pair kills every nonzero readout
     under `OWE-10300` outer mixing weight keeping at any positive scale `c > 0`.
2. **Five-way equivalence of non-complex operational record terms on outer-kept quadratic forms:**
   - `par1_unit_split_polar_identity`: under inner parallelogram alone (`Par1`),
     `2 * (q(1, 1) - (q(1, 0) + q(0, 1))) = PolarPair q (1, 0) (0, 1)`.
   - `five_way_operational_equivalence`: for any rational PSD binary quadratic form `qForm A B C`
     (`psd2 A B C`, already forced on `R(a, b) = q(a) + q(b)` by outer `Mix + Swap + Par`), five
     purely additive/sign operational conditions — none mentioning `(a + b i)(c + d i)` or `J_op` —
     are mutually equivalent to `B = 0`:
     (i) unit-atom inner splitting `q(1, 1) = q(1, 0) + q(0, 1)`,
     (ii) full `InnerDisjointAdditive q`,
     (iii) single-slot sign-reversal `SlotSignFlip q` (`q(m, -n) = q(m, n)`, or at `(1, 1)`),
     (iv) `TwoMoves` polar orthogonality `PolarPair q (1, 0) (0, 1) = 0`,
     (v) `TwoMoves` one-sided operational probe independence `ProbeIndep q (1, 0) (0, 1)`.
3. **Upstream non-derivation (`OWE-10300`, `OWE-14`, `OWE-15` do not force inner splitting):**
   - `qForm_reciprocal`: every rational PSD binary quadratic form satisfies `TwoMoves`-style
     presentation-observation reciprocity `Reciprocal (qForm A B C)` (`OWE-14`).
   - `qStar_upstream_countermodel`: `RStar(a, b) = qStar(a) + qStar(b)` (`qStar(m, n) = 3m^2 + 2mn + n^2`)
     satisfies `OK`, outer `Mix` at `c = 2` (`OWE-10300`), outer `Swap`, outer and inner `Par`
     (`OWE-15`), outer `AddAxes`, inner `M`-covariance, and inner `Reciprocal` (`OWE-14`), while
     both `ProbeIndep qStar (1, 0) (0, 1)` and `ProbeIndep qStar (0, 1) (1, 0)` fail and
     `qStar(1, 1) = 6 ≠ 4 = qStar(1, 0) + qStar(0, 1)`.
4. **Non-complex isotropic norm selection vs phase-coupled mixing (`M_J` vs `M_{-J}`):**
   - `inner_disjoint_and_inner_swap_selects_isotropic`: `InnerDisjointAdditive` plus `InnerSwap`
     (`q(0, 1) = q(1, 0)`) selects `w (m^2 + n^2)` without complex multiplication or inner `M`-mixing,
     whereas `InnerSwap` alone leaves `(m + n)^2` (`inner_swap_alone_allows_nonsquare`).
   - `phase_mix_selects_isotropic` & `phase_mix_distinguishes_orientation`: phase-coupled two-sector
     mixing `M_J(a, b) = (a + J b, a - J b)` forces `A = C ∧ B = 0` on separable quadratic readouts
     and separates `+J` from `-J` and from real `M` at `((1, 0), (0, 1))` via output norms `(0, 4)`,
     `(4, 0)`, and `(2, 2)`.

Scope fence: conditional algebraic equivalences and countermodels; no physical probability claim.
AuthorityEffect: None.
-/

namespace WitnessedDifference.OperationalInnerSplitting

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConstructiveRationalHost
open WitnessedDifference.GaussianReadout
open WitnessedDifference.InnerBookkeeping

set_option linter.unusedSimpArgs false

abbrev G := Int × Int

/-! ## 1. Inner Disjoint-Support Additivity (`DER-11040` Without `AxisHomogeneous`) vs `IntrinsicSplit` -/

def SlotDisjoint (x y : G) : Prop :=
  (x.1 = 0 ∨ y.1 = 0) ∧ (x.2 = 0 ∨ y.2 = 0)

def InnerDisjointAdditive (q : G → Rat) : Prop :=
  ∀ x y : G, SlotDisjoint x y → q (ga x y) = q x + q y

def InnerAxisHomogeneous (q : G → Rat) : Prop :=
  (∀ m0 : Int, q (m0, 0) = Q.ofInt (m0.natAbs : Int) * q (1, 0)) ∧
  (∀ n0 : Int, q (0, n0) = Q.ofInt (n0.natAbs : Int) * q (0, 1))

theorem innerDisjoint_zero {q : G → Rat} (hd : InnerDisjointAdditive q) : q zg = 0 := by
  have h := hd zg zg ⟨Or.inl rfl, Or.inl rfl⟩
  have hga : ga zg zg = zg := rfl
  rw [hga] at h
  apply Q.eq_of_sub_eq_zero
  have hlin : q zg - 0 = (q zg + q zg) - q zg := by rat_ring
  rw [hlin, ← h, Q.sub_self]

theorem innerDisjoint_implies_split {q : G → Rat} (hd : InnerDisjointAdditive q) :
    IntrinsicSplit q := by
  intro m0 n0
  have h := hd (m0, 0) (0, n0) ⟨Or.inr rfl, Or.inl rfl⟩
  have hga : ga (m0, 0) (0, n0) = (m0, n0) := by
    dsimp [ga]
    ext <;> dsimp <;> omega
  rw [hga] at h
  exact h

theorem split_implies_innerDisjoint {q : G → Rat}
    (h0 : q zg = 0) (hs : IntrinsicSplit q) :
    InnerDisjointAdditive q := by
  rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨hd1, hd2⟩
  dsimp [ga]
  rw [hs (x1 + y1) (x2 + y2), hs x1 x2, hs y1 y2]
  have h1 : q (x1 + y1, 0) = q (x1, 0) + q (y1, 0) := by
    rcases hd1 with rfl | rfl
    · simp only [Int.zero_add]
      change q (y1, 0) = q zg + q (y1, 0)
      rw [h0, Q.zero_add]
    · simp only [Int.add_zero]
      change q (x1, 0) = q (x1, 0) + q zg
      rw [h0, Q.add_zero]
  have h2 : q (0, x2 + y2) = q (0, x2) + q (0, y2) := by
    rcases hd2 with rfl | rfl
    · simp only [Int.zero_add]
      change q (0, y2) = q zg + q (0, y2)
      rw [h0, Q.zero_add]
    · simp only [Int.add_zero]
      change q (0, x2) = q (0, x2) + q zg
      rw [h0, Q.add_zero]
  rw [h1, h2]
  rat_ring

theorem inner_disjoint_additive_iff_split (q : G → Rat) :
    InnerDisjointAdditive q ↔ (q zg = 0 ∧ IntrinsicSplit q) :=
  ⟨fun hd => ⟨innerDisjoint_zero hd, innerDisjoint_implies_split hd⟩,
   fun ⟨h0, hs⟩ => split_implies_innerDisjoint h0 hs⟩

/-- Full `DER-11040` (`InnerDisjointAdditive` + `InnerAxisHomogeneous`) on the inner pair is
incompatible with outer `OWE-10300` mixing weight keeping at any positive rational scale `c > 0`:
only the zero readout survives. -/
theorem der11040_full_incompatible_with_outer_mixing
    (q : G → Rat) (c : Rat) (_hc : 0 < c)
    (hd : InnerDisjointAdditive q) (hh : InnerAxisHomogeneous q)
    (hm : Mix (fun s : L => q s.1 + q s.2) (some c)) :
    ∀ z : G, q z = 0 := by
  have h0 : q zg = 0 := innerDisjoint_zero hd
  have hs : IntrinsicSplit q := innerDisjoint_implies_split hd
  have h10_a : (fun s : L => q s.1 + q s.2) (m ((1, 0), zg)) =
      c * (fun s : L => q s.1 + q s.2) ((1, 0), zg) := hm ((1, 0), zg)
  have hm10 : m ((1, 0), zg) = ((1, 0), (1, 0)) := rfl
  rw [hm10] at h10_a
  dsimp only at h10_a
  rw [h0, Q.add_zero] at h10_a
  have h10_b : (fun s : L => q s.1 + q s.2) (m ((1, 0), (1, 0))) =
      c * (fun s : L => q s.1 + q s.2) ((1, 0), (1, 0)) := hm ((1, 0), (1, 0))
  have hm11 : m ((1, 0), (1, 0)) = ((2, 0), zg) := rfl
  rw [hm11] at h10_b
  dsimp only at h10_b
  have h20 : q (2, 0) = 2 * q (1, 0) := by
    have hh2 := hh.1 2
    change q (2, 0) = 2 * q (1, 0) at hh2
    exact hh2
  rw [h20, h0, Q.add_zero, h10_a] at h10_b
  have hq10 : q (1, 0) = 0 := by
    have htwo : 2 * q (1, 0) = q (1, 0) + q (1, 0) := by rat_ring
    rw [← htwo] at h10_a
    rw [h10_a] at h10_b
    rcases ConstructiveRationalHost.le_total (q (1, 0)) 0 with hle | hge
    · by_cases hz : q (1, 0) = 0
      · exact hz
      · exfalso
        have hneg : 0 < - q (1, 0) := by
          have hnn : 0 ≤ - q (1, 0) := by
            rw [Q.le_iff_sub_nonneg] at hle
            have hs0 : 0 - q (1, 0) = - q (1, 0) := by rat_ring
            rw [hs0] at hle; exact hle
          exact Q.pos_of_nonneg_of_ne_zero hnn (fun hmz => hz (by
            apply Q.eq_of_sub_eq_zero
            have : q (1, 0) - 0 = - (- q (1, 0)) := by rat_ring
            rw [this, hmz]; rfl))
        have hc2 : c = 2 := by
          have hmul : 2 * (- q (1, 0)) = c * (- q (1, 0)) := by
            apply Q.eq_of_sub_eq_zero
            have hl : 2 * (- q (1, 0)) - c * (- q (1, 0)) = - (2 * q (1, 0) - c * q (1, 0)) := by
              rat_ring
            rw [hl, h10_a, Q.sub_self]; rfl
          have hcr : (- q (1, 0)) * 2 = (- q (1, 0)) * c := by
            have l1 : (- q (1, 0)) * 2 = 2 * (- q (1, 0)) := Q.mul_comm _ _
            have l2 : (- q (1, 0)) * c = c * (- q (1, 0)) := Q.mul_comm _ _
            rw [l1, l2]; exact hmul
          exact (rat_mul_left_cancel hneg hcr).symm
        rw [hc2] at h10_b
        have hdiff : 2 * q (1, 0) = 0 := by
          apply Q.eq_of_sub_eq_zero
          have hl : 2 * q (1, 0) - 0 = 2 * (2 * q (1, 0)) - 2 * q (1, 0) := by rat_ring
          rw [hl, ← h10_b, Q.sub_self]
        exact hz (rat_mul_left_cancel two_pos_rat (hdiff.trans (Q.mul_zero 2).symm))
    · by_cases hz : q (1, 0) = 0
      · exact hz
      · exfalso
        have hpos : 0 < q (1, 0) := Q.pos_of_nonneg_of_ne_zero hge hz
        have hc2 : c = 2 := by
          have hcr : q (1, 0) * 2 = q (1, 0) * c := by
            have l1 : q (1, 0) * 2 = 2 * q (1, 0) := Q.mul_comm _ _
            have l2 : q (1, 0) * c = c * q (1, 0) := Q.mul_comm _ _
            rw [l1, l2]; exact h10_a
          exact (rat_mul_left_cancel hpos hcr).symm
        rw [hc2] at h10_b
        have hdiff : 2 * q (1, 0) = 0 := by
          apply Q.eq_of_sub_eq_zero
          have hl : 2 * q (1, 0) - 0 = 2 * (2 * q (1, 0)) - 2 * q (1, 0) := by rat_ring
          rw [hl, ← h10_b, Q.sub_self]
        exact hz (rat_mul_left_cancel two_pos_rat (hdiff.trans (Q.mul_zero 2).symm))
  have h01_a : (fun s : L => q s.1 + q s.2) (m ((0, 1), zg)) =
      c * (fun s : L => q s.1 + q s.2) ((0, 1), zg) := hm ((0, 1), zg)
  have hm01 : m ((0, 1), zg) = ((0, 1), (0, 1)) := rfl
  rw [hm01] at h01_a
  dsimp only at h01_a
  rw [h0, Q.add_zero] at h01_a
  have h01_b : (fun s : L => q s.1 + q s.2) (m ((0, 1), (0, 1))) =
      c * (fun s : L => q s.1 + q s.2) ((0, 1), (0, 1)) := hm ((0, 1), (0, 1))
  have hm02 : m ((0, 1), (0, 1)) = ((0, 2), zg) := rfl
  rw [hm02] at h01_b
  dsimp only at h01_b
  have h02 : q (0, 2) = 2 * q (0, 1) := by
    have hh2 := hh.2 2
    change q (0, 2) = 2 * q (0, 1) at hh2
    exact hh2
  rw [h02, h0, Q.add_zero, h01_a] at h01_b
  have hq01 : q (0, 1) = 0 := by
    have hprod : (c * c - 2) * q (0, 1) = 0 := by
      apply Q.eq_of_sub_eq_zero
      have hl : (c * c - 2) * q (0, 1) - 0 = c * (c * q (0, 1)) - 2 * q (0, 1) := by rat_ring
      rw [hl, ← h01_b, Q.sub_self]
    rcases Q.mul_eq_zero.mp hprod with hcc | hz
    · exfalso
      have hcc_eq : c * c = 2 * (1 * 1) := by
        have h1 : c * c = 2 := Q.eq_of_sub_eq_zero hcc
        rw [h1]; decide
      exact ConstructiveRationalHost.zero_ne_one (rat_sq_ne_two_sq hcc_eq).2.symm
    · exact hz
  rintro ⟨m0, n0⟩
  rw [hs m0 n0, hh.1 m0, hh.2 n0, hq10, hq01, Q.mul_zero, Q.mul_zero, Q.add_zero]

/-! ## 2. Five-Way Equivalence of Non-Complex Operational Record Terms -/

def Par1 (q : G → Rat) : Prop :=
  ∀ u v : G, q (ga u v) + q (gs u v) = 2 * q u + 2 * q v

def SlotSignFlip (q : G → Rat) : Prop :=
  ∀ z : G, q (D_op z) = q z

def PolarPair (q : G → Rat) (u v : G) : Rat :=
  q (ga u v) - q (gs u v)

def smulG (r : Int) (u : G) : G := (r * u.1, r * u.2)

/-- `TwoMoves` (`DER-78` / `OWE-14`) operational probe independence on `G`:
adding multiples of `v` cannot decrease the readout below `r^2 q(u)` for `r > 0`. -/
def ProbeIndep (q : G → Rat) (u v : G) : Prop :=
  ∀ p r : Int, 0 < r →
    Q.ofInt r * Q.ofInt r * q u ≤ q (ga (smulG r u) (smulG p v))

/-- `TwoMoves` (`OWE-14`) presentation-observation reciprocity on `G`. -/
def Reciprocal (q : G → Rat) : Prop :=
  ∀ u v : G, ProbeIndep q u v → ProbeIndep q v u

/-- Under inner `Par1` alone (no quadraticity or complex structure assumed), the unit-atom inner
splitting defect `q(1, 1) - (q(1, 0) + q(0, 1))` is half the `TwoMoves` polar pairing of `(1, 0)`
and `(0, 1)`. -/
theorem par1_unit_split_polar_identity {q : G → Rat} (hp : Par1 q) :
    2 * (q (1, 1) - (q (1, 0) + q (0, 1))) = PolarPair q (1, 0) (0, 1) := by
  have h := hp (1, 0) (0, 1)
  have hadd : ga (1, 0) (0, 1) = (1, 1) := rfl
  have hsub : gs (1, 0) (0, 1) = (1, -1) := rfl
  dsimp [PolarPair]
  rw [hadd, hsub] at h ⊢
  apply Q.eq_of_sub_eq_zero
  have hl :
      2 * (q (1, 1) - (q (1, 0) + q (0, 1))) - (q (1, 1) - q (1, -1)) =
      (q (1, 1) + q (1, -1)) - (2 * q (1, 0) + 2 * q (0, 1)) := by rat_ring
  rw [hl, h, Q.sub_self]

def qBilin (A B C : Rat) (u v : G) : Rat :=
  A * Q.ofInt (u.1 * v.1) +
  B * Q.ofInt (u.1 * v.2 + u.2 * v.1) +
  C * Q.ofInt (u.2 * v.2)

theorem qBilin_symm (A B C : Rat) (u v : G) :
    qBilin A B C u v = qBilin A B C v u := by
  dsimp [qBilin]
  have h1 : u.1 * v.1 = v.1 * u.1 := Int.mul_comm _ _
  have h2 : u.1 * v.2 + u.2 * v.1 = v.1 * u.2 + v.2 * u.1 := by int_ring
  have h3 : u.2 * v.2 = v.2 * u.2 := Int.mul_comm _ _
  rw [h1, h2, h3]

theorem qForm_lin_comb_poly (cVal rr rp t1 t2 t3 : Rat) :
    cVal * (rr * rr * t1 + 2 * rr * rp * t2 + rp * rp * t3) =
    rr * rr * (cVal * t1) + 2 * rr * rp * (cVal * t2) + rp * rp * (cVal * t3) := by
  have p1 : cVal * (rr * rr * t1) = rr * rr * (cVal * t1) := by
    generalize rr * rr = s1; rat_ring
  have p2 : cVal * (2 * rr * rp * t2) = 2 * rr * rp * (cVal * t2) := by
    generalize 2 * rr * rp = s2; rat_ring
  have p3 : cVal * (rp * rp * t3) = rp * rp * (cVal * t3) := by
    generalize rp * rp = s3; rat_ring
  calc cVal * (rr * rr * t1 + 2 * rr * rp * t2 + rp * rp * t3)
    _ = cVal * (rr * rr * t1) + cVal * (2 * rr * rp * t2) + cVal * (rp * rp * t3) := by
          generalize rr * rr * t1 = x1
          generalize 2 * rr * rp * t2 = x2
          generalize rp * rp * t3 = x3
          rat_ring
    _ = rr * rr * (cVal * t1) + 2 * rr * rp * (cVal * t2) + rp * rp * (cVal * t3) := by
          rw [p1, p2, p3]

theorem qForm_lin_comb (A B C : Rat) (u v : G) (r p : Int) :
    qForm A B C (ga (smulG r u) (smulG p v)) =
    Q.ofInt r * Q.ofInt r * qForm A B C u +
    2 * Q.ofInt r * Q.ofInt p * qBilin A B C u v +
    Q.ofInt p * Q.ofInt p * qForm A B C v := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  dsimp [qForm, qBilin, ga, smulG]
  have c2i : (2 : Int) = 1 + 1 := rfl
  have i1 : (r * u1 + p * v1) * (r * u1 + p * v1) =
      r * r * (u1 * u1) + 2 * r * p * (u1 * v1) + p * p * (v1 * v1) := by rw [c2i]; int_ring
  have i2 : (r * u1 + p * v1) * (r * u2 + p * v2) =
      r * r * (u1 * u2) + r * p * (u1 * v2 + u2 * v1) + p * p * (v1 * v2) := by int_ring
  have i3 : (r * u2 + p * v2) * (r * u2 + p * v2) =
      r * r * (u2 * u2) + 2 * r * p * (u2 * v2) + p * p * (v2 * v2) := by rw [c2i]; int_ring
  rw [i1, i2, i3]
  simp only [ConstructiveRationalHost.ofInt_add, ofInt_mul]
  have eA := qForm_lin_comb_poly A (Q.ofInt r) (Q.ofInt p)
    (Q.ofInt u1 * Q.ofInt u1) (Q.ofInt u1 * Q.ofInt v1) (Q.ofInt v1 * Q.ofInt v1)
  have eC := qForm_lin_comb_poly C (Q.ofInt r) (Q.ofInt p)
    (Q.ofInt u2 * Q.ofInt u2) (Q.ofInt u2 * Q.ofInt v2) (Q.ofInt v2 * Q.ofInt v2)
  have c2 : Q.ofInt 2 = (2 : Rat) := rfl
  rw [c2]
  rw [eA, eC]
  have eB :
      2 * B * (Q.ofInt r * Q.ofInt r * (Q.ofInt u1 * Q.ofInt u2) +
        Q.ofInt r * Q.ofInt p * (Q.ofInt u1 * Q.ofInt v2 + Q.ofInt u2 * Q.ofInt v1) +
        Q.ofInt p * Q.ofInt p * (Q.ofInt v1 * Q.ofInt v2)) =
      Q.ofInt r * Q.ofInt r * (2 * B * (Q.ofInt u1 * Q.ofInt u2)) +
        2 * Q.ofInt r * Q.ofInt p * (B * (Q.ofInt u1 * Q.ofInt v2 + Q.ofInt u2 * Q.ofInt v1)) +
        Q.ofInt p * Q.ofInt p * (2 * B * (Q.ofInt v1 * Q.ofInt v2)) := by
    rw [Q.mul_assoc 2 (Q.ofInt r) (Q.ofInt p)]
    generalize Q.ofInt r * Q.ofInt r = s1
    generalize Q.ofInt r * Q.ofInt p = s2
    generalize Q.ofInt p * Q.ofInt p = s3
    generalize Q.ofInt u1 * Q.ofInt u2 = m1
    generalize Q.ofInt u1 * Q.ofInt v2 + Q.ofInt u2 * Q.ofInt v1 = m2
    generalize Q.ofInt v1 * Q.ofInt v2 = m3
    have h1 : 2 * B * (s1 * m1 + s2 * m2 + s3 * m3) =
        2 * B * (s1 * m1) + 2 * B * (s2 * m2) + 2 * B * (s3 * m3) := by
      generalize s1 * m1 = z1; generalize s2 * m2 = z2; generalize s3 * m3 = z3; rat_ring
    have h2 : 2 * B * (s1 * m1) = s1 * (2 * B * m1) := by generalize 2 * B = tb; rat_ring
    have h3 : 2 * B * (s2 * m2) = 2 * s2 * (B * m2) := by rat_ring
    have h4 : 2 * B * (s3 * m3) = s3 * (2 * B * m3) := by generalize 2 * B = tb; rat_ring
    rw [h1, h2, h3, h4]
  rw [eB]
  generalize Q.ofInt r * Q.ofInt r = s1
  generalize 2 * Q.ofInt r * Q.ofInt p = s2
  generalize Q.ofInt p * Q.ofInt p = s3
  generalize Q.ofInt u1 * Q.ofInt u1 = uu1
  generalize Q.ofInt u1 * Q.ofInt u2 = uu2
  generalize Q.ofInt u2 * Q.ofInt u2 = uu3
  generalize Q.ofInt u1 * Q.ofInt v1 = uv1
  generalize Q.ofInt u1 * Q.ofInt v2 + Q.ofInt u2 * Q.ofInt v1 = uv2
  generalize Q.ofInt u2 * Q.ofInt v2 = uv3
  generalize Q.ofInt v1 * Q.ofInt v1 = vv1
  generalize Q.ofInt v1 * Q.ofInt v2 = vv2
  generalize Q.ofInt v2 * Q.ofInt v2 = vv3
  have a1 : s1 * (A * uu1) + s1 * (2 * B * uu2) + s1 * (C * uu3) =
      s1 * (A * uu1 + 2 * B * uu2 + C * uu3) := by
    generalize A * uu1 = x1; generalize 2 * B * uu2 = x2; generalize C * uu3 = x3; rat_ring
  have a2 : s2 * (A * uv1) + s2 * (B * uv2) + s2 * (C * uv3) =
      s2 * (A * uv1 + B * uv2 + C * uv3) := by
    generalize A * uv1 = x1; generalize B * uv2 = x2; generalize C * uv3 = x3; rat_ring
  have a3 : s3 * (A * vv1) + s3 * (2 * B * vv2) + s3 * (C * vv3) =
      s3 * (A * vv1 + 2 * B * vv2 + C * vv3) := by
    generalize A * vv1 = x1; generalize 2 * B * vv2 = x2; generalize C * vv3 = x3; rat_ring
  rw [← a1, ← a2, ← a3]
  generalize s1 * (A * uu1) = p11
  generalize s1 * (2 * B * uu2) = p12
  generalize s1 * (C * uu3) = p13
  generalize s2 * (A * uv1) = p21
  generalize s2 * (B * uv2) = p22
  generalize s2 * (C * uv3) = p23
  generalize s3 * (A * vv1) = p31
  generalize s3 * (2 * B * vv2) = p32
  generalize s3 * (C * vv3) = p33
  apply Q.eq_of_sub_eq_zero
  have g1 : (p11 + p21 + p31) + (p12 + p22 + p32) =
      (p11 + p12) + (p21 + p22) + (p31 + p32) := by
    generalize p11 = a; generalize p21 = b; generalize p31 = c
    generalize p12 = d; generalize p22 = e; generalize p32 = f
    calc (a + b + c) + (d + e + f)
      _ = a + (b + c) + (d + (e + f)) := by simp only [Q.add_assoc]
      _ = (a + d) + ((b + c) + (e + f)) := by
            generalize b + c = bc; generalize e + f = ef; rat_ring
      _ = (a + d) + ((b + e) + (c + f)) := by
            have inner : (b + c) + (e + f) = (b + e) + (c + f) := by rat_ring
            rw [inner]
      _ = (a + d) + (b + e) + (c + f) := by simp only [Q.add_assoc]
  rw [g1]
  generalize p11 + p12 = q1
  generalize p21 + p22 = q2
  generalize p31 + p32 = q3
  calc ((q1 + q2 + q3) + (p13 + p23 + p33)) - ((q1 + p13) + (q2 + p23) + (q3 + p33))
    _ = ((q1 + p13) + ((q2 + q3) + (p23 + p33))) - ((q1 + p13) + ((q2 + p23) + (q3 + p33))) := by
          have l1 : (q1 + q2 + q3) + (p13 + p23 + p33) =
              (q1 + p13) + ((q2 + q3) + (p23 + p33)) := by
            have sA : q1 + q2 + q3 = q1 + (q2 + q3) := by simp only [Q.add_assoc]
            have sB : p13 + p23 + p33 = p13 + (p23 + p33) := by simp only [Q.add_assoc]
            rw [sA, sB]
            generalize q2 + q3 = x; generalize p23 + p33 = y; rat_ring
          have l2 : (q1 + p13) + (q2 + p23) + (q3 + p33) =
              (q1 + p13) + ((q2 + p23) + (q3 + p33)) := by simp only [Q.add_assoc]
          rw [l1, l2]
    _ = 0 := by
          have inner : (q2 + q3) + (p23 + p33) = (q2 + p23) + (q3 + p33) := by rat_ring
          rw [inner, Q.sub_self]

/-- Constructive Archimedean escape for rationals: if `beta ≠ 0`, there exist `p ∈ {-1, 1}` and
`r > 0` in `Int` making `2 r p beta + p^2 gamma < 0`. -/
theorem rat_archimedean_linear_escape {beta gamma : Rat} (hbeta : beta ≠ 0) :
    ∃ p r : Int, 0 < r ∧
      2 * Q.ofInt r * Q.ofInt p * beta + Q.ofInt p * Q.ofInt p * gamma < 0 := by
  induction beta using Quotient.ind with
  | _ rb =>
    induction gamma using Quotient.ind with
    | _ rg =>
      have hnum : rb.num ≠ 0 := fun hz => hbeta ((Q.mk_eq_zero_iff rb).mpr hz)
      have hbden_pos : 0 < rb.den := rb.den_pos
      have hgden_pos : 0 < rg.den := rg.den_pos
      let r : Int := ((rg.num.natAbs : Int) + 1) * rb.den
      have hr_pos : 0 < r := by
        dsimp [r]
        exact Int.mul_pos (by omega) hbden_pos
      have hden_cancel : Q.ofInt rb.den * Quotient.mk _ rb = Q.ofInt rb.num := by
        apply Quotient.sound
        change (rb.den * rb.num) * 1 = rb.num * (1 * rb.den)
        int_ring
      have hupper : Quotient.mk _ rg < Q.ofInt ((rg.num.natAbs : Int) + 1) := by
        change rg.num * 1 < ((rg.num.natAbs : Int) + 1) * rg.den
        have h1 : rg.num ≤ (rg.num.natAbs : Int) := by omega
        have h2 : (rg.num.natAbs : Int) + 1 ≤ ((rg.num.natAbs : Int) + 1) * rg.den := by
          have hpos1 : 0 < (rg.num.natAbs : Int) + 1 := by omega
          have hge1 : 1 ≤ rg.den := by omega
          have hm := Int.mul_le_mul_of_nonneg_left hge1 (Int.le_of_lt hpos1)
          rw [Int.mul_one] at hm
          exact hm
        omega
      by_cases hbpos : 0 < rb.num
      · refine ⟨-1, r, hr_pos, ?_⟩
        have hp1 : Q.ofInt (-1) = (-1 : Rat) := rfl
        have hsimp :
            2 * Q.ofInt r * (-1 : Rat) * Quotient.mk _ rb +
              (-1 : Rat) * (-1 : Rat) * Quotient.mk _ rg =
            Quotient.mk _ rg - 2 * (Q.ofInt r * Quotient.mk _ rb) := by
          generalize Q.ofInt r = qr
          generalize Quotient.mk _ rb = qb
          generalize Quotient.mk _ rg = qg
          rat_ring
        rw [hp1, hsimp]
        have hr_prod : Q.ofInt r * Quotient.mk _ rb =
            Q.ofInt ((rg.num.natAbs : Int) + 1) * Q.ofInt rb.num := by
          dsimp [r]
          rw [ofInt_mul, Q.mul_assoc, hden_cancel]
        rw [hr_prod]
        have hge_base : Q.ofInt ((rg.num.natAbs : Int) + 1) ≤
            2 * (Q.ofInt ((rg.num.natAbs : Int) + 1) * Q.ofInt rb.num) := by
          have c2 : (2 : Rat) = Q.ofInt 2 := rfl
          rw [c2, ← ofInt_mul, ← ofInt_mul (2 : Int)]
          change ((rg.num.natAbs : Int) + 1) * 1 ≤
            (2 * (((rg.num.natAbs : Int) + 1) * rb.num)) * 1
          have hposA : 0 < (rg.num.natAbs : Int) + 1 := by omega
          have hgeB : 1 ≤ rb.num := by omega
          have hm := Int.mul_le_mul_of_nonneg_left hgeB (Int.le_of_lt hposA)
          omega
        have hlt_tot : Quotient.mk _ rg <
            2 * (Q.ofInt ((rg.num.natAbs : Int) + 1) * Q.ofInt rb.num) := by
          rcases (ConstructiveRationalHost.lawfulLT.lt_iff _ _).mp hupper with ⟨hle1, hnge1⟩
          exact (ConstructiveRationalHost.lawfulLT.lt_iff _ _).mpr
            ⟨ConstructiveRationalHost.le_trans hle1 hge_base,
             fun hcontra => hnge1 (ConstructiveRationalHost.le_trans hge_base hcontra)⟩
        have hpos_diff := (ConstructiveRationalHost.lt_iff_sub_pos _ _).mp hlt_tot
        apply (ConstructiveRationalHost.lt_iff_sub_pos _ 0).mpr
        have h0sub :
            0 - (Quotient.mk _ rg - 2 * (Q.ofInt ((rg.num.natAbs : Int) + 1) * Q.ofInt rb.num)) =
            2 * (Q.ofInt ((rg.num.natAbs : Int) + 1) * Q.ofInt rb.num) - Quotient.mk _ rg := by
          generalize Quotient.mk _ rg = qg
          generalize 2 * (Q.ofInt ((rg.num.natAbs : Int) + 1) * Q.ofInt rb.num) = qbd
          rat_ring
        rw [h0sub]
        exact hpos_diff
      · have hbneg : rb.num < 0 := by omega
        refine ⟨1, r, hr_pos, ?_⟩
        have hp1 : Q.ofInt 1 = (1 : Rat) := rfl
        have hsimp :
            2 * Q.ofInt r * (1 : Rat) * Quotient.mk _ rb +
              (1 : Rat) * (1 : Rat) * Quotient.mk _ rg =
            Quotient.mk _ rg - 2 * (Q.ofInt r * (- Quotient.mk _ rb)) := by
          generalize Q.ofInt r = qr
          generalize Quotient.mk _ rb = qb
          generalize Quotient.mk _ rg = qg
          rat_ring
        rw [hp1, hsimp]
        have hden_neg : Q.ofInt rb.den * (- Quotient.mk _ rb) = Q.ofInt (- rb.num) := by
          have hl : Q.ofInt rb.den * (- Quotient.mk _ rb) = - (Q.ofInt rb.den * Quotient.mk _ rb) := by
            generalize Quotient.mk _ rb = qb; rat_ring
          rw [hl, hden_cancel, ← ConstructiveRationalHost.ofInt_neg]
        have hr_prod : Q.ofInt r * (- Quotient.mk _ rb) =
            Q.ofInt ((rg.num.natAbs : Int) + 1) * Q.ofInt (- rb.num) := by
          dsimp [r]
          rw [ofInt_mul, Q.mul_assoc, hden_neg]
        rw [hr_prod]
        have hge_base : Q.ofInt ((rg.num.natAbs : Int) + 1) ≤
            2 * (Q.ofInt ((rg.num.natAbs : Int) + 1) * Q.ofInt (- rb.num)) := by
          have c2 : (2 : Rat) = Q.ofInt 2 := rfl
          rw [c2, ← ofInt_mul, ← ofInt_mul (2 : Int)]
          change ((rg.num.natAbs : Int) + 1) * 1 ≤
            (2 * (((rg.num.natAbs : Int) + 1) * (- rb.num))) * 1
          have hposA : 0 < (rg.num.natAbs : Int) + 1 := by omega
          have hgeB : 1 ≤ - rb.num := by omega
          have hm := Int.mul_le_mul_of_nonneg_left hgeB (Int.le_of_lt hposA)
          omega
        have hlt_tot : Quotient.mk _ rg <
            2 * (Q.ofInt ((rg.num.natAbs : Int) + 1) * Q.ofInt (- rb.num)) := by
          rcases (ConstructiveRationalHost.lawfulLT.lt_iff _ _).mp hupper with ⟨hle1, hnge1⟩
          exact (ConstructiveRationalHost.lawfulLT.lt_iff _ _).mpr
            ⟨ConstructiveRationalHost.le_trans hle1 hge_base,
             fun hcontra => hnge1 (ConstructiveRationalHost.le_trans hge_base hcontra)⟩
        have hpos_diff := (ConstructiveRationalHost.lt_iff_sub_pos _ _).mp hlt_tot
        apply (ConstructiveRationalHost.lt_iff_sub_pos _ 0).mpr
        have h0sub :
            0 - (Quotient.mk _ rg - 2 * (Q.ofInt ((rg.num.natAbs : Int) + 1) * Q.ofInt (- rb.num))) =
            2 * (Q.ofInt ((rg.num.natAbs : Int) + 1) * Q.ofInt (- rb.num)) - Quotient.mk _ rg := by
          generalize Quotient.mk _ rg = qg
          generalize 2 * (Q.ofInt ((rg.num.natAbs : Int) + 1) * Q.ofInt (- rb.num)) = qbd
          rat_ring
        rw [h0sub]
        exact hpos_diff

/-- For any rational PSD binary quadratic form, `ProbeIndep` between `u` and `v` holds iff their
symmetric bilinear cross-term vanishes. -/
theorem qForm_probeIndep_iff_bilin_zero {A B C : Rat} (hpsd : psd2 A B C) (u v : G) :
    ProbeIndep (qForm A B C) u v ↔ qBilin A B C u v = 0 := by
  constructor
  · intro hind
    by_cases hb : qBilin A B C u v = 0
    · exact hb
    · exfalso
      rcases rat_archimedean_linear_escape (gamma := qForm A B C v) hb with ⟨p, r, hr, hlt⟩
      have hle := hind p r hr
      rw [qForm_lin_comb] at hle
      have hnn : 0 ≤ 2 * Q.ofInt r * Q.ofInt p * qBilin A B C u v +
          Q.ofInt p * Q.ofInt p * qForm A B C v := by
        rw [Q.le_iff_sub_nonneg] at hle
        have hsub :
            (Q.ofInt r * Q.ofInt r * qForm A B C u +
              2 * Q.ofInt r * Q.ofInt p * qBilin A B C u v +
              Q.ofInt p * Q.ofInt p * qForm A B C v) -
            Q.ofInt r * Q.ofInt r * qForm A B C u =
            2 * Q.ofInt r * Q.ofInt p * qBilin A B C u v +
              Q.ofInt p * Q.ofInt p * qForm A B C v := by
          generalize Q.ofInt r * Q.ofInt r * qForm A B C u = x1
          generalize 2 * Q.ofInt r * Q.ofInt p * qBilin A B C u v = x2
          generalize Q.ofInt p * Q.ofInt p * qForm A B C v = x3
          rat_ring
        rw [hsub] at hle
        exact hle
      rcases (ConstructiveRationalHost.lawfulLT.lt_iff _ 0).mp hlt with ⟨_, hnge⟩
      exact hnge hnn
  · intro hb0 p r _hr
    rw [qForm_lin_comb, hb0, Q.mul_zero, Q.add_zero]
    rw [Q.le_iff_sub_nonneg]
    have hsub :
        (Q.ofInt r * Q.ofInt r * qForm A B C u + Q.ofInt p * Q.ofInt p * qForm A B C v) -
        Q.ofInt r * Q.ofInt r * qForm A B C u =
        Q.ofInt p * Q.ofInt p * qForm A B C v := by
      generalize Q.ofInt r * Q.ofInt r * qForm A B C u = x1
      generalize Q.ofInt p * Q.ofInt p * qForm A B C v = x3
      rat_ring
    rw [hsub]
    have hqv : 0 ≤ qForm A B C v := by
      rw [qForm_eq_binQ]
      exact binQ_nonneg hpsd v
    exact Q.mul_nonneg (sq_nonneg_rat (Q.ofInt p)) hqv

/-- Every rational PSD binary quadratic form satisfies `TwoMoves` presentation-observation
reciprocity (`OWE-14`), including anisotropic forms with `B ≠ 0`. -/
theorem qForm_reciprocal {A B C : Rat} (hpsd : psd2 A B C) :
    Reciprocal (qForm A B C) := by
  intro u v huv
  rw [qForm_probeIndep_iff_bilin_zero hpsd] at huv ⊢
  rw [qBilin_symm]
  exact huv

theorem qBilin_units (A B C : Rat) : qBilin A B C (1, 0) (0, 1) = B := by
  dsimp [qBilin]
  change A * 0 + B * 1 + C * 0 = B
  rat_ring

theorem unit_split_iff_B_zero (A B C : Rat) :
    qForm A B C (1, 1) = qForm A B C (1, 0) + qForm A B C (0, 1) ↔ B = 0 := by
  rw [qForm_one_one, qForm_one_zero, qForm_zero_one]
  constructor
  · intro h
    apply rat_mul_left_cancel two_pos_rat
    apply Q.eq_of_sub_eq_zero
    have hl : 2 * B - 2 * 0 = (A + 2 * B + C) - (A + C) := by rat_ring
    rw [hl, h, Q.sub_self]
  · intro hB
    rw [hB]
    rat_ring

theorem inner_disjoint_iff_B_zero (A B C : Rat) :
    InnerDisjointAdditive (qForm A B C) ↔ B = 0 := by
  rw [inner_disjoint_additive_iff_split]
  constructor
  · rintro ⟨_, hs⟩
    exact (unit_split_iff_B_zero A B C).mp (hs 1 1)
  · intro hB
    rw [hB]
    refine ⟨?_, ?_⟩
    · dsimp [qForm, zg]
      change A * 0 + 2 * 0 * 0 + C * 0 = 0
      rat_ring
    · intro m0 n0
      dsimp [qForm]
      simp only [Int.zero_mul, Int.mul_zero]
      change A * Q.ofInt (m0 * m0) + 2 * 0 * Q.ofInt (m0 * n0) + C * Q.ofInt (n0 * n0) =
        (A * Q.ofInt (m0 * m0) + 2 * 0 * 0 + C * 0) +
        (A * 0 + 2 * 0 * 0 + C * Q.ofInt (n0 * n0))
      rat_ring

theorem slot_sign_flip_iff_B_zero (A B C : Rat) :
    SlotSignFlip (qForm A B C) ↔ B = 0 := by
  constructor
  · intro h
    have h11 := h (1, 1)
    change qForm A B C (1, -1) = qForm A B C (1, 1) at h11
    rw [qForm_one_neg_one, qForm_one_one] at h11
    apply rat_mul_left_cancel four_pos_rat
    apply Q.eq_of_sub_eq_zero
    have c4 : (4 : Rat) = 2 * 2 := rfl
    have hl : 4 * B - 4 * 0 = (A + 2 * B + C) - (A - 2 * B + C) := by rw [c4]; rat_ring
    rw [hl, ← h11, Q.sub_self]
  · rintro rfl ⟨m0, n0⟩
    dsimp [qForm, D_op]
    simp only [ofInt_mul, ConstructiveRationalHost.ofInt_neg]
    rat_ring

theorem polar_units_zero_iff_B_zero (A B C : Rat) :
    PolarPair (qForm A B C) (1, 0) (0, 1) = 0 ↔ B = 0 := by
  dsimp [PolarPair]
  have ha : ga (1, 0) (0, 1) = (1, 1) := rfl
  have hs : gs (1, 0) (0, 1) = (1, -1) := rfl
  rw [ha, hs, qForm_one_one, qForm_one_neg_one]
  constructor
  · intro h
    apply rat_mul_left_cancel four_pos_rat
    apply Q.eq_of_sub_eq_zero
    have c4 : (4 : Rat) = 2 * 2 := rfl
    have hl : 4 * B - 4 * 0 = (A + 2 * B + C) - (A - 2 * B + C) := by rw [c4]; rat_ring
    rw [hl, h]
  · rintro rfl
    rat_ring

/-- Five-way equivalence of non-complex operational record terms supplying `q(1, 1) = q(1, 0) + q(0, 1)`
within the rational PSD binary quadratic family. -/
theorem five_way_operational_equivalence {A B C : Rat} (hpsd : psd2 A B C) :
    (qForm A B C (1, 1) = qForm A B C (1, 0) + qForm A B C (0, 1) ↔ B = 0) ∧
    (InnerDisjointAdditive (qForm A B C) ↔ B = 0) ∧
    (SlotSignFlip (qForm A B C) ↔ B = 0) ∧
    (PolarPair (qForm A B C) (1, 0) (0, 1) = 0 ↔ B = 0) ∧
    (ProbeIndep (qForm A B C) (1, 0) (0, 1) ↔ B = 0) := by
  refine ⟨unit_split_iff_B_zero A B C,
          inner_disjoint_iff_B_zero A B C,
          slot_sign_flip_iff_B_zero A B C,
          polar_units_zero_iff_B_zero A B C,
          ?_⟩
  rw [qForm_probeIndep_iff_bilin_zero hpsd, qBilin_units]

/-! ## 3. Upstream Non-Derivation (`OWE-10300`, `OWE-14`, `OWE-15`) & Non-Complex Isotropic Routes -/

def RStar : Readout := axisSum 3 1 1

theorem qStar_par1 : Par1 qStar := by
  intro u v
  dsimp [qStar]
  rw [qForm_eq_binQ, qForm_eq_binQ, qForm_eq_binQ, qForm_eq_binQ]
  exact binQ_par 3 1 1 u v

/-- Upstream countermodel: `RStar(a, b) = qStar(a) + qStar(b)` (`qStar(m, n) = 3m^2 + 2mn + n^2`)
satisfies `OK`, outer `Mix` at `c = 2` (`OWE-10300`), outer `Swap`, outer and inner `Par` (`OWE-15`),
outer `AddAxes`, inner `M`-covariance, and inner `Reciprocal` (`OWE-14`), yet violates unit inner
splitting and both directions of unit probe independence. -/
theorem qStar_upstream_countermodel :
    OK RStar ∧
    Mix RStar (some 2) ∧
    Swap RStar ∧
    Par RStar ∧
    AddAxes RStar ∧
    CovariantTwo qStar M ∧
    Par1 qStar ∧
    Reciprocal qStar ∧
    ¬ ProbeIndep qStar (1, 0) (0, 1) ∧
    ¬ ProbeIndep qStar (0, 1) (1, 0) ∧
    qStar (1, 1) ≠ qStar (1, 0) + qStar (0, 1) := by
  have hpsd : psd2 3 1 1 := ⟨by decide, by decide, by decide⟩
  rcases axisSum_laws hpsd with ⟨hok, hm, hsw, hP, ha⟩
  have hcov : CovariantTwo qStar M := (single_M_classification 3 1 1).mpr (by decide)
  have hrec : Reciprocal qStar := qForm_reciprocal hpsd
  have hni1 : ¬ ProbeIndep qStar (1, 0) (0, 1) := by
    intro hi
    have hb := (qForm_probeIndep_iff_bilin_zero hpsd (1, 0) (0, 1)).mp hi
    rw [qBilin_units] at hb
    exact ConstructiveRationalHost.zero_ne_one hb.symm
  have hni2 : ¬ ProbeIndep qStar (0, 1) (1, 0) := by
    intro hi
    exact hni1 (hrec (0, 1) (1, 0) hi)
  have hnsplit : qStar (1, 1) ≠ qStar (1, 0) + qStar (0, 1) := by
    intro hs
    have hb := (unit_split_iff_B_zero 3 1 1).mp hs
    exact ConstructiveRationalHost.zero_ne_one hb.symm
  exact ⟨hok, hm, hsw, hP, ha, hcov, qStar_par1, hrec, hni1, hni2, hnsplit⟩

def InnerSwap (q : G → Rat) : Prop :=
  ∀ z : G, q (K_op z) = q z

/-- Combining `InnerDisjointAdditive` with `InnerSwap` (`q(0, 1) = q(1, 0)`) selects the isotropic
square `w (m^2 + n^2)` on rational PSD quadratic forms without complex multiplication or inner `M`. -/
theorem inner_disjoint_and_inner_swap_selects_isotropic
    {A B C : Rat} (_hpsd : psd2 A B C) :
    (InnerDisjointAdditive (qForm A B C) ∧ qForm A B C (0, 1) = qForm A B C (1, 0)) ↔
    Isotropic A B C := by
  rw [inner_disjoint_iff_B_zero A B C, qForm_zero_one A B C, qForm_one_zero A B C]
  exact ⟨fun ⟨hB, hCA⟩ => ⟨hCA.symm, hB⟩, fun ⟨hAC, hB⟩ => ⟨hB, hAC.symm⟩⟩

/-- `InnerSwap` alone without inner disjointness permits the nonsquare PSD form `(m + n)^2`. -/
theorem inner_swap_alone_allows_nonsquare :
    let qPlus := qForm 1 1 1
    psd2 1 1 1 ∧
    InnerSwap qPlus ∧
    qPlus (0, 1) = qPlus (1, 0) ∧
    qPlus (1, 1) ≠ qPlus (1, 0) + qPlus (0, 1) ∧
    ¬ Isotropic 1 1 1 := by
  dsimp only
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, by decide, ?_, ?_⟩
  · rintro ⟨m0, n0⟩
    dsimp [qForm, K_op]
    simp only [ofInt_mul]
    rat_ring
  · intro hs
    have hb := (unit_split_iff_B_zero 1 1 1).mp hs
    exact ConstructiveRationalHost.zero_ne_one hb.symm
  · rintro ⟨_, hb⟩
    exact ConstructiveRationalHost.zero_ne_one hb.symm

/-! ## 4. Phase-Coupled Two-Sector Mixing (`M_J` vs `M_{-J}` vs Real `M`) -/

def mixPhasePos (s : L) : L := (ga s.1 (J_op s.2), gs s.1 (J_op s.2))
def mixPhaseNeg (s : L) : L := (gs s.1 (J_op s.2), ga s.1 (J_op s.2))

theorem qForm_mixPhasePos_iso (A : Rat) (s : L) :
    qForm A 0 A (mixPhasePos s).1 + qForm A 0 A (mixPhasePos s).2 =
    2 * (qForm A 0 A s.1 + qForm A 0 A s.2) := by
  rw [qForm_eq_binQ, qForm_eq_binQ, qForm_eq_binQ, qForm_eq_binQ]
  dsimp [mixPhasePos]
  rw [binQ_par A 0 A s.1 (J_op s.2)]
  have hj : binQ A 0 A (J_op s.2) = binQ A 0 A s.2 := by
    rw [← qForm_eq_binQ, ← qForm_eq_binQ]
    exact (quarter_turn_on_qForm A 0 A).mpr ⟨rfl, rfl⟩ s.2
  rw [hj]
  rat_ring

/-- Phase-coupled two-sector mixing `mixPhasePos(a, b) = (a + J b, a - J b)` at scale `2` singles
out `Isotropic A B C` among separable quadratic readouts `qForm A B C s.1 + qForm A B C s.2`. -/
theorem phase_mix_selects_isotropic (A B C : Rat) :
    (∀ s : L,
      qForm A B C (mixPhasePos s).1 + qForm A B C (mixPhasePos s).2 =
      2 * (qForm A B C s.1 + qForm A B C s.2)) ↔
    Isotropic A B C := by
  constructor
  · intro hm
    apply (quarter_turn_on_qForm A B C).mp
    intro z
    have hz := hm (zg, z)
    have hp1 : (mixPhasePos (zg, z)).1 = J_op z := by
      rcases z with ⟨x, y⟩; dsimp [mixPhasePos, ga, zg, J_op]; ext <;> dsimp <;> omega
    have hp2 : (mixPhasePos (zg, z)).2 = (- (J_op z).1, - (J_op z).2) := by
      rcases z with ⟨x, y⟩; dsimp [mixPhasePos, gs, zg, J_op]; ext <;> dsimp <;> omega
    have hneg : qForm A B C (- (J_op z).1, - (J_op z).2) = qForm A B C (J_op z) := by
      dsimp [qForm]
      simp only [ofInt_mul, ConstructiveRationalHost.ofInt_neg]
      rat_ring
    have hzg : qForm A B C zg = 0 := by
      dsimp [qForm, zg]; change A * 0 + 2 * B * 0 + C * 0 = 0; rat_ring
    rw [hp1, hp2, hneg, hzg, Q.zero_add] at hz
    apply rat_mul_left_cancel two_pos_rat
    have hl : 2 * qForm A B C (J_op z) = qForm A B C (J_op z) + qForm A B C (J_op z) := by
      rat_ring
    rw [hl]
    exact hz
  · rintro ⟨rfl, rfl⟩ s
    exact qForm_mixPhasePos_iso A s

def normSqG (z : G) : Int := z.1 * z.1 + z.2 * z.2

/-- While real Hadamard `m`, `mixPhasePos`, and `mixPhaseNeg` all double total squared norm, at
`((1, 0), (0, 1))` real `m` yields equal sector norms `(2, 2)` whereas `+J` and `-J` yield opposite
interference patterns `(0, 4)` and `(4, 0)`. -/
theorem phase_mix_distinguishes_orientation :
    let s0 : L := ((1, 0), (0, 1))
    (normSqG (m s0).1, normSqG (m s0).2) = (2, 2) ∧
    (normSqG (mixPhasePos s0).1, normSqG (mixPhasePos s0).2) = (0, 4) ∧
    (normSqG (mixPhaseNeg s0).1, normSqG (mixPhaseNeg s0).2) = (4, 0) := by
  decide

end WitnessedDifference.OperationalInnerSplitting
