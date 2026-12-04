namespace Reasoning.FiniteGaugeIdentities

def diagExpectation3 (o0 o1 o2 w0 w1 w2 : Nat) : Nat :=
  o0 * w0 + o1 * w1 + o2 * w2

def purityDiag3 (w0 w1 w2 : Nat) : Nat :=
  w0 * w0 + w1 * w1 + w2 * w2

def purityRankOneExpanded3 (w0 w1 w2 : Nat) : Nat :=
  purityDiag3 w0 w1 w2 + 2 * (w0 * w1 + w1 * w2 + w2 * w0)

def plusMinusExpectation (d0 d1 c : Int) (sign : Int) : Int :=
  d0 + d1 + 2 * sign * c

structure Mat2Int where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
  deriving DecidableEq, Repr

def Mat2Int.mul (A B : Mat2Int) : Mat2Int :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10,
   A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10,
   A.m10 * B.m01 + A.m11 * B.m11⟩

def diagMat2 (d0 d1 : Int) : Mat2Int := ⟨d0, 0, 0, d1⟩

def traceZeroDetNeg (a b : Int) : Int := a * a + b * b

theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n => exact Int.natCast_nonneg (Nat.succ n * Nat.succ n)

-- OWE-3349

theorem gs003_coordinate_l1_weighted_sum_and_orbit_collapse
    (nu : Nat → Nat → Nat → Nat)
    (x0 x1 x2 w : Nat)
    (h_disj012 : ∀ a b c : Nat, nu a b c = nu a 0 0 + nu 0 b c)
    (h_disj12 : ∀ b c : Nat, nu 0 b c = nu 0 b 0 + nu 0 0 c)
    (h_hom0 : ∀ a : Nat, nu a 0 0 = a * nu 1 0 0)
    (h_hom1 : ∀ b : Nat, nu 0 b 0 = b * nu 0 1 0)
    (h_hom2 : ∀ c : Nat, nu 0 0 c = c * nu 0 0 1) :
    (nu x0 x1 x2 = x0 * nu 1 0 0 + x1 * nu 0 1 0 + x2 * nu 0 0 1) ∧
    ((nu 1 0 0 = w ∧ nu 0 1 0 = w ∧ nu 0 0 1 = w) →
      nu x0 x1 x2 = w * (x0 + x1 + x2)) ∧
    (((1 + 1) * (1 + 1) = 4 ∧ 1 * 1 + 1 * 1 = 2 ∧ (4 : Nat) ≠ 2) ∧
     (1 * 1 + 2 * 0 + 1 * 0 = 1 ∧ 1 * 0 + 2 * 1 + 1 * 0 = 2 ∧ (1 : Nat) ≠ 2) ∧
     (Nat.max 1 1 = 1 ∧ 1 + 1 = 2 ∧ (1 : Nat) ≠ 2)) := by
  have h1 : nu x0 x1 x2 = x0 * nu 1 0 0 + x1 * nu 0 1 0 + x2 * nu 0 0 1 := by
    rw [h_disj012 x0 x1 x2, h_disj12 x1 x2, h_hom0 x0, h_hom1 x1, h_hom2 x2, Nat.add_assoc]
  refine ⟨h1, ?_, by decide⟩
  rintro ⟨hw0, hw1, hw2⟩
  rw [h1, hw0, hw1, hw2, Nat.mul_comm x0 w, Nat.mul_comm x1 w, Nat.mul_comm x2 w,
      ← Nat.mul_add, ← Nat.mul_add]

-- OWE-3350

theorem gs001_maximal_symmetry_direction_independence_and_gauge_proportionality
    {V Endo Edge : Type}
    (norm j : V → Nat)
    (apply : Endo → V → V)
    (opNorm : Endo → Nat)
    (scale : Nat → V → V)
    (SameOrbit : Edge → Edge → Prop)
    (w : Edge → Nat)
    (e0 : Edge)
    (h_compat : ∀ (T : Endo) (x : V), j (apply T x) ≤ opNorm T * j x)
    (h_norming : ∀ u v : V, norm u = 1 → norm v = 1 →
      ∃ T : Endo, opNorm T ≤ 1 ∧ apply T u = v)
    (h_homog : ∀ (a : Nat) (u : V), j (scale a u) = a * j u)
    (h_orbit : ∀ e1 e2 : Edge, SameOrbit e1 e2)
    (h_inv : ∀ e1 e2 : Edge, SameOrbit e1 e2 → w e1 = w e2) :
    (∀ u v : V, norm u = 1 → norm v = 1 → j u = j v) ∧
    (∀ u0 x ux : V, norm u0 = 1 → norm ux = 1 → x = scale (norm x) ux →
      j x = j u0 * norm x) ∧
    (∀ e : Edge, w e = w e0) ∧
    ((Nat.max 1 1 = 1 ∧ 1 + 1 = 2 ∧ (1 : Nat) ≠ 2) ∧
     (1 * 1 + 2 * 0 = 1 ∧ 1 * 0 + 2 * 1 = 2 ∧ (1 : Nat) ≠ 2) ∧
     (¬ ∃ alpha : Nat, 1 = alpha * 1 ∧ 2 = alpha * 1)) := by
  have h_dir : ∀ u v : V, norm u = 1 → norm v = 1 → j u = j v := by
    intro u v hu hv
    rcases h_norming u v hu hv with ⟨T1, hT1_norm, hT1_uv⟩
    rcases h_norming v u hv hu with ⟨T2, hT2_norm, hT2_vu⟩
    have h_v_le_u : j v ≤ j u := by
      have hc1 := h_compat T1 u
      rw [hT1_uv] at hc1
      have h_mul1 : opNorm T1 * j u ≤ 1 * j u := Nat.mul_le_mul_right (j u) hT1_norm
      omega
    have h_u_le_v : j u ≤ j v := by
      have hc2 := h_compat T2 v
      rw [hT2_vu] at hc2
      have h_mul2 : opNorm T2 * j v ≤ 1 * j v := Nat.mul_le_mul_right (j v) hT2_norm
      omega
    omega
  refine ⟨h_dir, ?_, ?_, ?_⟩
  · intro u0 x ux hu0 hux hx_eq
    have h_ux_u0 : j ux = j u0 := h_dir ux u0 hux hu0
    calc
      j x = j (scale (norm x) ux) := congrArg j hx_eq
      _ = norm x * j ux := h_homog (norm x) ux
      _ = norm x * j u0 := by rw [h_ux_u0]
      _ = j u0 * norm x := Nat.mul_comm (norm x) (j u0)
  · intro e
    exact h_inv e e0 (h_orbit e e0)
  · refine ⟨by decide, by decide, ?_⟩
    rintro ⟨alpha, h1, h2⟩
    omega

/-- A weighted two-axis carrier has a single unit. Both readings are
homogeneous, and identity is a compatible contraction transporting any unit
to any other. The second axis has no unit direction for the weighted norm. -/
theorem unit_transport_without_radial_decomposition :
    let norm := fun p : Nat × Nat => p.1 + 2 * p.2
    let gauge := fun p : Nat × Nat => p.1 + p.2
    let scale := fun k (p : Nat × Nat) => (k * p.1, k * p.2)
    (∀ k p, norm (scale k p) = k * norm p ∧ gauge (scale k p) = k * gauge p) ∧
    (∀ p, gauge (id p) ≤ 1 * gauge p) ∧
    (∀ p q, norm p = 1 → norm q = 1 → id p = q) ∧
    norm (1,0) = 1 ∧ gauge (0,1) ≠ gauge (1,0) * norm (0,1) := by
  dsimp
  refine ⟨?_, ?_, ?_, rfl, by decide⟩
  · intro k p
    simp [Nat.mul_add, Nat.mul_left_comm]
  · intro p
    simp
  · rintro ⟨x,y⟩ ⟨z,w⟩ hp hq
    apply Prod.ext <;> dsimp at * <;> omega

-- OWE-3352

theorem ds_qm033_hermitian_graph_schrodinger_mass_conservation_and_lggr_holonomy
    (d0 d1 a0 b0 a1 b1 th01 th12 th20 al0 al1 al2 : Int) :
    (((d0 * a0) * b0 + (d0 * b0) * (-a0)) +
     (a0 * b1 + b0 * (-a1) + a1 * b0 + b1 * (-a0)) +
     ((d1 * a1) * b1 + (d1 * b1) * (-a1)) = 0) ∧
    (((th01 + (al1 - al0)) + (th12 + (al2 - al1)) + (th20 + (al0 - al2)) = th01 + th12 + th20) ∧
     ((al1 - al0) + (al2 - al1) + (al0 - al2) = 0) ∧
     ((1 + 0 + 0 : Int) = 1 ∧ (1 : Int) ≠ 0)) := by
  have hd0 : (d0 * b0) * (-a0) = -((d0 * a0) * b0) := by
    rw [Int.mul_neg, Int.mul_assoc d0 b0 a0, Int.mul_comm b0 a0, ← Int.mul_assoc d0 a0 b0]
  have hd1 : (d1 * b1) * (-a1) = -((d1 * a1) * b1) := by
    rw [Int.mul_neg, Int.mul_assoc d1 b1 a1, Int.mul_comm b1 a1, ← Int.mul_assoc d1 a1 b1]
  have h1 : b0 * (-a1) = -(a1 * b0) := by
    rw [Int.mul_neg, Int.mul_comm b0 a1]
  have h2 : b1 * (-a0) = -(a0 * b1) := by
    rw [Int.mul_neg, Int.mul_comm b1 a0]
  refine ⟨by omega, ⟨by omega, by omega, by decide⟩⟩

-- OWE-3355

theorem ds_qm033_skew_hermitian_l2_norm_conservation_and_stochastic_separation
    (x0 y0 x1 y1 : Int) :
    (2 * (x0 * y1 + y0 * (-x1) + x1 * y0 + y1 * (-x0)) = 0) ∧
    ((-2 : Int) + 2 = 0 ∧ 2 * (3 * (-2 : Int) + 1 * 2) = -8 ∧ (-8 : Int) < 0) := by
  have hskew : 2 * (x0 * y1 + y0 * (-x1) + x1 * y0 + y1 * (-x0)) = 0 := by
    have h1 : y0 * (-x1) = -(x1 * y0) := by
      rw [Int.mul_neg, Int.mul_comm y0 x1]
    have h2 : y1 * (-x0) = -(x0 * y1) := by
      rw [Int.mul_neg, Int.mul_comm y1 x0]
    omega
  exact ⟨hskew, by decide⟩

-- OWE-3359

theorem qm020_thm4_hilbert_lift_redundancy (w0 w1 w2 : Nat) (hw : 0 < w0 * w1) :
    (∀ o0 o1 o2 : Nat, diagExpectation3 o0 o1 o2 w0 w1 w2 = o0 * w0 + o1 * w1 + o2 * w2) ∧
    purityDiag3 w0 w1 w2 < purityRankOneExpanded3 w0 w1 w2 ∧
    purityRankOneExpanded3 2 3 5 = (2 + 3 + 5) * (2 + 3 + 5) := by
  refine ⟨fun _ _ _ => rfl, ?_, by decide⟩
  unfold purityRankOneExpanded3
  omega

theorem qm020_thm6_p1_scope_fence :
    (1 ^ 2 + 0 ^ 2 = 1 ^ 4 + 0 ^ 4) ∧
    ((1 ^ 2 + 1 ^ 2) ^ 2 ≠ 1 ^ 4 + 1 ^ 4) := by
  decide

theorem qm020_thm7_representation_capacity (d0 d1 c : Int) :
    (plusMinusExpectation d0 d1 0 1 = plusMinusExpectation d0 d1 0 (-1)) ∧
    (c ≠ 0 → plusMinusExpectation d0 d1 c 1 ≠ plusMinusExpectation d0 d1 c (-1)) := by
  constructor
  · rfl
  · intro hc heq
    unfold plusMinusExpectation at heq
    omega

-- OWE-3360

theorem qm003_c17_diagonal_composable_factorization (a0 a1 b0 b1 : Int) :
    Mat2Int.mul (diagMat2 a0 a1) (diagMat2 b0 b1) = diagMat2 (a0 * b0) (a1 * b1) := by
  simp [Mat2Int.mul, diagMat2]

theorem qm003_c17_off_diagonal_obstruction_to_diagonal_factorization :
    let H : Mat2Int := ⟨1, 1, 1, -1⟩
    (Mat2Int.mul H H).m00 = 2 ∧ (diagMat2 H.m00 H.m11).m00 * (diagMat2 H.m00 H.m11).m00 = 1 := by
  decide

-- OWE-3361

theorem power_rule_p2_unique_even_exponent (k : Nat) :
    1 ^ (2 * k) + 1 ^ (2 * k) = 2 ^ k ↔ k = 1 := by
  constructor
  · intro h
    simp only [Nat.one_pow] at h
    match k with
    | 0 => contradiction
    | 1 => rfl
    | k + 2 =>
      have hpow : 2 ^ (k + 2) = 2 ^ k * 4 := by
        rw [Nat.pow_add]
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
  · rintro rfl
    rfl

-- OWE-3362

theorem trace_zero_pinching_contraction (a b : Int) :
    traceZeroDetNeg a 0 ≤ traceZeroDetNeg a b ∧
    (traceZeroDetNeg a 0 = traceZeroDetNeg a b ↔ b = 0) := by
  unfold traceZeroDetNeg
  have hsq : 0 ≤ b * b := int_mul_self_nonneg b
  constructor
  · omega
  · constructor
    · intro h
      have hb2 : b * b = 0 := by omega
      exact (Int.mul_eq_zero.mp hb2).elim id id
    · rintro rfl
      omega

-- OWE-3364

theorem qm032_finite_feynman_interference_vs_stochastic :
    (Mat2Int.mul ⟨1, 1, 1, -1⟩ ⟨1, 1, 1, -1⟩).m01 = 0 ∧
    (Mat2Int.mul ⟨1, 1, 1, 1⟩ ⟨1, 1, 1, 1⟩).m01 = 2 := by
  decide

end Reasoning.FiniteGaugeIdentities
