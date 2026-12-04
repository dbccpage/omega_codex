/-!
Batch 01 finite fixtures from LGGR `LggrVIII`.

Each declaration keeps the source type. A concrete arithmetic fixture does not
discharge a stronger general theorem, and a general theorem elsewhere in Omega
does not by itself close the source identifier.
-/

namespace WitnessedDifference.LggrRecovery.Batch01.FiniteStructures

def absInt (a : Int) : Int :=
  if a ≥ 0 then a else -a

def IsCollision {X A B : Type} (p : X → A) (q : X → B) (x y : X) : Prop :=
  p x = p y ∧ q x ≠ q y

def weightedL1Cost3 (w1 w2 w3 r1 r2 r3 : Int) : Int :=
  w1 * absInt r1 + w2 * absInt r2 + w3 * absInt r3

theorem l1_dual_witness_subgradient_weight_sensitivity
    (w1 w2 w3 dw1 dw2 dw3 z1 z2 z3 r1 r2 r3 : Int)
    (hw1 : absInt z1 ≤ w1) (hw2 : absInt z2 ≤ w2) (hw3 : absInt z3 ≤ w3)
    (hdw1 : dw1 ≥ 0) (hdw2 : dw2 ≥ 0) (hdw3 : dw3 ≥ 0) :
    (absInt z1 ≤ w1 + dw1 ∧ absInt z2 ≤ w2 + dw2 ∧ absInt z3 ≤ w3 + dw3) ∧
    weightedL1Cost3 (w1 + dw1) (w2 + dw2) (w3 + dw3) r1 r2 r3 -
      weightedL1Cost3 w1 w2 w3 r1 r2 r3 =
      dw1 * absInt r1 + dw2 * absInt r2 + dw3 * absInt r3 := by
  dsimp [weightedL1Cost3] at *
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  have h1 : (w1 + dw1) * absInt r1 = w1 * absInt r1 + dw1 * absInt r1 := Int.add_mul w1 dw1 (absInt r1)
  have h2 : (w2 + dw2) * absInt r2 = w2 * absInt r2 + dw2 * absInt r2 := Int.add_mul w2 dw2 (absInt r2)
  have h3 : (w3 + dw3) * absInt r3 = w3 * absInt r3 + dw3 * absInt r3 := Int.add_mul w3 dw3 (absInt r3)
  omega

theorem cycle_bottleneck_weight_pivot_threshold (w_e C_alt d : Int) (hd : d > 0) :
    (w_e < C_alt → w_e * d < C_alt * d) ∧
    (w_e = C_alt → w_e * d = C_alt * d) ∧
    (w_e > C_alt → C_alt * d < w_e * d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h_lt
    exact Int.mul_lt_mul_of_pos_right h_lt hd
  · intro h_eq
    rw [h_eq]
  · intro h_gt
    exact Int.mul_lt_mul_of_pos_right h_gt hd

def statePredictionError {X A B : Type} [DecidableEq B]
    (p : X → A) (q : X → B) (E : A → B) (x : X) : Int :=
  if E (p x) = q x then 0 else 1

theorem single_colliding_pair_error_lower_bound {X A B : Type} [DecidableEq B]
    (p : X → A) (q : X → B) (E : A → B) (x y : X)
    (hcol : IsCollision p q x y) :
    statePredictionError p q E x + statePredictionError p q E y ≥ 1 := by
  rcases hcol with ⟨hp, hq⟩
  dsimp [statePredictionError]
  by_cases hx : E (p x) = q x
  · have hy : E (p y) ≠ q y := by
      intro hy_eq
      apply hq
      rw [← hx, ← hy_eq, hp]
    simp [hx, hy]
  · by_cases hy : E (p y) = q y <;> simp [hx, hy]

theorem disjoint_colliding_pairs_additive_error_lower_bound {X A A' B : Type} [DecidableEq B]
    (p : X → A) (q : X → B) (E : A → B) (f : A → A') (E' : A' → B)
    (x1 y1 x2 y2 : X)
    (hcol1 : IsCollision p q x1 y1) (hcol2 : IsCollision p q x2 y2)
    (_hdisjoint : x1 ≠ x2 ∧ x1 ≠ y2 ∧ y1 ≠ x2 ∧ y1 ≠ y2) :
    ((statePredictionError p q E x1 + statePredictionError p q E y1) +
     (statePredictionError p q E x2 + statePredictionError p q E y2) ≥ 2) ∧
    ((statePredictionError (fun z => f (p z)) q E' x1 +
      statePredictionError (fun z => f (p z)) q E' y1) +
     (statePredictionError (fun z => f (p z)) q E' x2 +
      statePredictionError (fun z => f (p z)) q E' y2) ≥ 2) := by
  have hb1 := single_colliding_pair_error_lower_bound p q E x1 y1 hcol1
  have hb2 := single_colliding_pair_error_lower_bound p q E x2 y2 hcol2
  have hcol1_f : IsCollision (fun z => f (p z)) q x1 y1 := ⟨congrArg f hcol1.1, hcol1.2⟩
  have hcol2_f : IsCollision (fun z => f (p z)) q x2 y2 := ⟨congrArg f hcol2.1, hcol2.2⟩
  have hbf1 := single_colliding_pair_error_lower_bound (fun z => f (p z)) q E' x1 y1 hcol1_f
  have hbf2 := single_colliding_pair_error_lower_bound (fun z => f (p z)) q E' x2 y2 hcol2_f
  exact ⟨by omega, by omega⟩

def stealthDefects (lam : Int) : List (Int × Int × Int) :=
  [(lam, 0, 0), (0, lam, 0), (0, 0, lam),
   (lam, 0, 0), (0, lam, 0), (0, 0, lam)]

def defectL1 (v : Int × Int × Int) : Int :=
  absInt v.1 + absInt v.2.1 + absInt v.2.2

def deleteCoord0 (v : Int × Int × Int) : Int × Int := (v.2.1, v.2.2)

def deleteCoord1 (v : Int × Int × Int) : Int × Int := (v.1, v.2.2)

def deleteCoord2 (v : Int × Int × Int) : Int × Int := (v.1, v.2.1)

theorem realizable_defect_soundness_kernel_intersection
    (lam v1 v2 alpha : Int) (hlam : lam ≥ 0) :
    ((stealthDefects lam).map defectL1).sum = 6 * lam ∧
    (deleteCoord0 (lam, 0, 0) = (0, 0) ∧
     deleteCoord1 (0, lam, 0) = (0, 0) ∧
     deleteCoord2 (0, 0, lam) = (0, 0)) ∧
    ((-(0 : Int) = 0 ∧ -(0 : Int) = 0) ∧
     ((-v1 = 0 ∧ -v2 = 0) ↔ (v1 = 0 ∧ v2 = 0))) ∧
    (absInt (1 + alpha) + absInt (alpha - 1) ≥ 2 ∧
     absInt (1 + 0) + absInt (0 - 1) = 2) := by
  refine ⟨?_, ⟨rfl, rfl, rfl⟩, ⟨⟨rfl, rfl⟩, ?_⟩, ⟨?_, by decide⟩⟩
  · have habs : absInt lam = lam := by
      unfold absInt
      exact if_pos hlam
    have hz : absInt (0 : Int) = 0 := by
      unfold absInt
      exact if_pos (Int.le_refl 0)
    simp only [stealthDefects, defectL1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      habs, hz]
    omega
  · constructor
    · intro h
      exact ⟨(Int.neg_eq_zero).mp h.1, (Int.neg_eq_zero).mp h.2⟩
    · intro h
      exact ⟨(Int.neg_eq_zero).mpr h.1, (Int.neg_eq_zero).mpr h.2⟩
  · dsimp [absInt]
    split <;> split <;> omega

def chshForm (e00 e01 e10 e11 : Int) : Int :=
  e00 + e01 + e10 - e11

def scaledProdRes (p00 p01 p10 p11 : Int) : Int × Int × Int × Int :=
  let s := p00 + p01 + p10 + p11
  let r0 := p00 + p01
  let r1 := p10 + p11
  let c0 := p00 + p10
  let c1 := p01 + p11
  (s * p00 - r0 * c0, s * p01 - r0 * c1, s * p10 - r1 * c0, s * p11 - r1 * c1)

def scaledProdResL1 (p00 p01 p10 p11 : Int) : Int :=
  let (f00, f01, f10, f11) := scaledProdRes p00 p01 p10 p11
  absInt f00 + absInt f01 + absInt f10 + absInt f11

theorem product_retraction_residual_vs_local_extension (d : Int) :
    (d + (-d) = 0 ∧ (-d) + d = 0 ∧
     absInt d + absInt (-d) + absInt (-d) + absInt d = 4 * absInt d) ∧
    (scaledProdRes 1 1 1 1 = (0, 0, 0, 0) ∧ scaledProdResL1 1 1 1 1 = 0) ∧
    (scaledProdRes 1 0 0 1 = (1, -1, -1, 1) ∧ scaledProdResL1 1 0 0 1 = 4 ∧
     chshForm 1 1 1 1 = 2 ∧ chshForm 1 1 1 1 ≤ 2) ∧
    (scaledProdRes 0 1 1 0 = (-1, 1, 1, -1) ∧ scaledProdResL1 0 1 1 0 = 4 ∧
     chshForm 1 1 1 (-1) = 4 ∧ chshForm 1 1 1 (-1) > 2) := by
  dsimp [absInt]
  refine ⟨⟨by omega, by omega, ?_⟩, ⟨by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide⟩⟩
  split <;> split <;> omega

def shapley2P1 (v0 v1 v2 v12 : Int) : Int :=
  (v1 - v0) + (v12 - v2)

def shapley2P2 (v0 v1 v2 v12 : Int) : Int :=
  (v2 - v0) + (v12 - v1)

theorem two_player_shapley_efficiency_and_symmetry
    (v0 v1 v2 v12 : Int) :
    shapley2P1 v0 v1 v2 v12 + shapley2P2 v0 v1 v2 v12 = 2 * (v12 - v0) ∧
    (v1 = v2 → shapley2P1 v0 v1 v2 v12 = shapley2P2 v0 v1 v2 v12) ∧
    ((v1 = v0 ∧ v12 = v2) → shapley2P1 v0 v1 v2 v12 = 0) ∧
    (shapley2P1 0 (-1) (-1) (-1) = -1 ∧
     shapley2P2 0 (-1) (-1) (-1) = -1 ∧
     shapley2P1 0 (-1) (-1) (-1) + shapley2P2 0 (-1) (-1) (-1) = -2 ∧
     2 * ((-1 : Int) + (-1 : Int)) = -4) := by
  dsimp [shapley2P1, shapley2P2]
  refine ⟨by omega, ?_, ?_, ⟨by decide, by decide, by decide, by decide⟩⟩
  · intro hsym
    omega
  · intro hdum
    omega

def prod3 (e1 e2 e3 : Int) : Int :=
  e1 * e2 * e3

def maj2of3 (e1 e2 e3 : Int) : Int :=
  if e1 + e2 + e3 ≥ 2 then 1 else 0

theorem quorum_threshold_vs_product_defect_separation
    (e1 e2 e3 eg : Int)
    (h1 : e1 = 0 ∨ e1 = 1) (h2 : e2 = 0 ∨ e2 = 1) (h3 : e3 = 0 ∨ e3 = 1) :
    (prod3 e1 e2 e3 ≤ maj2of3 e1 e2 e3 ∧
     (eg - prod3 e1 e2 e3) - (eg - maj2of3 e1 e2 e3) = maj2of3 e1 e2 e3 - prod3 e1 e2 e3) ∧
    (0 - prod3 1 1 0 = 0 ∧ 0 - maj2of3 1 1 0 = -1) ∧
    (0 - prod3 1 1 1 = -1 ∧ 0 - maj2of3 1 1 1 = -1) := by
  refine ⟨⟨?_, by omega⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  rcases h1 with rfl | rfl <;>
  rcases h2 with rfl | rfl <;>
  rcases h3 with rfl | rfl <;>
  decide

def tpResDiag (s0 s1 : Int) : Int × Int :=
  (s0 - 1, s1 - 1)

def tpStateDisc (r0 r1 rho0 rho1 : Int) : Int :=
  rho0 * r0 + rho1 * r1

theorem kraus_trace_preservation_and_blindspot_residual
    (s0 s1 st0 st1 : Int) :
    ((s0 - 1) + (st0 - s0) = st0 - 1 ∧
     (s1 - 1) + (st1 - s1) = st1 - 1) ∧
    (tpResDiag 2 0 = (1, -1) ∧
     (2 * 1 + 0 * 1) - (1 + 1) = 0 ∧
     tpStateDisc 1 (-1) 1 1 = 0 ∧
     (2 * 1 + 0 * 0) - (1 + 0) = 1 ∧
     tpStateDisc 1 (-1) 1 0 = 1) := by
  refine ⟨⟨by omega, by omega⟩, ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

def simplexD1 (a01 a12 a02 : Int) : Int :=
  a12 - a02 + a01

def cup2Simplex (a01 b12 : Int) : Int :=
  a01 * b12

theorem simplicial_cup_product_and_leibniz_cocycle_identity
    (f0 f1 f2 f0_a01 f0_a02 f0_a12 f1_a12 : Int) :
    simplexD1 (f1 - f0) (f2 - f1) (f2 - f0) = 0 ∧
    (f1_a12 - f0_a12) + (f0_a12 - f0_a02 + f0_a01) = f1_a12 - f0_a02 + f0_a01 ∧
    (simplexD1 2 3 5 = 0 ∧
     simplexD1 4 (-1) 3 = 0 ∧
     cup2Simplex 2 (-1) = -2 ∧
     cup2Simplex 2 (-1) - cup2Simplex 4 3 = -14) := by
  dsimp [simplexD1, cup2Simplex]
  refine ⟨by omega, by omega, ⟨by decide, by decide, by decide, by decide⟩⟩

theorem mayer_vietoris_local_exactness_gluing_obstruction
    (fUa fUb fVa fVb : Int) :
    (let da := fUa - fVa; let db := fUb - fVb;
     db - da = (fUb - fUa) - (fVb - fVa) ∧
     (da = db ↔ fUb - fUa = fVb - fVa) ∧
     fVa + da = fUa ∧
     (fVb + da) - (fVa + da) = fVb - fVa) ∧
    (let da0 := (0 : Int) - 0;
     let db0 := (2 : Int) - (-1);
     da0 = 0 ∧ db0 = 3 ∧ db0 - da0 = 3) := by
  refine ⟨⟨by omega, ?_, by omega, by omega⟩, ⟨by decide, by decide, by decide⟩⟩
  constructor
  · intro h
    omega
  · intro h
    omega

theorem discrete_hodge_harmonic_orthogonality_and_decomposition :
    (let h0 := (3 : Int); let h1 := 0; let h2 := 0;
     let m := (h0 + h1 + h2) / 3;
     let g0 := h0 - m; let g1 := h1 - m; let g2 := h2 - m;
     let p0 := (0 : Int); let p1 := g0; let p2 := g0 + g1;
     m = 1 ∧
     (g0 = 2 ∧ g1 = -1 ∧ g2 = -1) ∧
     (p1 - p0 = g0 ∧ p2 - p1 = g1 ∧ p0 - p2 = g2) ∧
     (g0 * m + g1 * m + g2 * m = 0) ∧
     (h0 * h0 + h1 * h1 + h2 * h2 = (g0 * g0 + g1 * g1 + g2 * g2) + 3 * m * m)) := by
  refine ⟨by decide, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

def dfaStep (q tok : Nat) : Nat :=
  if tok = 0 then q
  else if q = 0 then 1
  else 2

def dfaRun (q : Nat) (w : List Nat) : Nat :=
  w.foldl dfaStep q

def dfaAccepts (q : Nat) (w : List Nat) : Int :=
  if dfaRun q w = 1 then 1 else 0

theorem dfa_concatenation_state_mismatch_obstruction
    (q q₀ : Nat) (w₁ w₂ : List Nat) (h_reset : dfaRun q₀ w₁ = q₀) :
    (dfaRun q (w₁ ++ w₂) = dfaRun (dfaRun q w₁) w₂ ∧
     dfaAccepts q₀ (w₁ ++ w₂) = dfaAccepts q₀ w₂) ∧
    (let e1 := dfaAccepts 0 [1];
     let e2 := dfaAccepts 0 [1];
     let eg := dfaAccepts 0 ([1] ++ [1]);
     e1 = 1 ∧ e2 = 1 ∧ eg = 0 ∧ eg - e1 * e2 = -1) := by
  refine ⟨⟨?_, ?_⟩, ⟨by decide, by decide, by decide, by decide⟩⟩
  · simp [dfaRun, List.foldl_append]
  · have h_comp : dfaRun q₀ (w₁ ++ w₂) = dfaRun (dfaRun q₀ w₁) w₂ := by
      simp [dfaRun, List.foldl_append]
    unfold dfaAccepts
    rw [h_comp, h_reset]

theorem catalyst_residual_accumulation_and_cycle_ceiling
    (c₀ c₁ c₂ c₃ : Int) :
    (let d1 := c₁ - c₀; let d2 := c₂ - c₁; let d3 := c₃ - c₂;
     c₃ - c₀ = d1 + d2 + d3) ∧
    (let delta := (2 : Int);
     let tau_cat := (5 : Int);
     let n_ceil := tau_cat / delta;
     let l_prod := (if delta ≤ 2 then (1 : Int) else 0) *
                   (if delta ≤ 2 then 1 else 0) *
                   (if delta ≤ 2 then 1 else 0);
     let e_global := if 3 * delta ≤ tau_cat then (1 : Int) else 0;
     n_ceil = 2 ∧
     n_ceil * delta ≤ tau_cat ∧
     (n_ceil + 1) * delta > tau_cat ∧
     l_prod = 1 ∧ e_global = 0 ∧ e_global - l_prod = -1) := by
  refine ⟨by omega, ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

def dirichletEnergy (d₀ d₁ d₂ c : Int) : Int :=
  d₀ * d₀ + d₁ * d₁ + d₂ * d₂ + c * c

theorem hodge_laplacian_energy_sum_of_squares_kernel
    (d₀ d₁ d₂ c : Int)
    (hd0 : d₀ = 0) (hd1 : d₁ = 0) (hd2 : d₂ = 0) (hc : c = 0) :
    dirichletEnergy d₀ d₁ d₂ c = 0 ∧
    (let g0 := (1 : Int); let g1 := 2; let g2 := -3;
     let gdiv0 := g2 - g0; let gdiv1 := g0 - g1; let gdiv2 := g1 - g2;
     let gcurl := g0 + g1 + g2;
     let gl0 := gdiv1 - gdiv0; let gl1 := gdiv2 - gdiv1; let gl2 := gdiv0 - gdiv2;
     g0 * gl0 + g1 * gl1 + g2 * gl2 = gdiv0 * gdiv0 + gdiv1 * gdiv1 + gdiv2 * gdiv2 ∧
     dirichletEnergy gdiv0 gdiv1 gdiv2 gcurl = 42) ∧
    (let h0 := (1 : Int); let h1 := 1; let h2 := 1;
     let div0 := h2 - h0; let div1 := h0 - h1; let div2 := h1 - h2;
     let curl_unfilled := (0 : Int);
     let curl_filled := h0 + h1 + h2;
     h0 * h0 + h1 * h1 + h2 * h2 = 3 ∧
     dirichletEnergy div0 div1 div2 curl_unfilled = 0 ∧
     dirichletEnergy div0 div1 div2 curl_filled = 9) := by
  refine ⟨?_, ⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩
  subst hd0 hd1 hd2 hc
  rfl

theorem discrete_regge_hinge_deficit_and_gauss_bonnet
    (V_int V_bnd E F : Int)
    (h_edge : 2 * E = 3 * F + V_bnd) :
    (let V := V_int + V_bnd;
     6 * V_int + 3 * V_bnd - 3 * F = 6 * (V - E + F)) ∧
    (let eps_flat := (6 : Int) - 6 * 1;
     let eps_cone := (6 : Int) - 4 * 1;
     let kap_bnd := (3 : Int) - 2 * 1;
     let l_prod := (1 : Int);
     let e_global := if eps_cone = 0 then (1 : Int) else 0;
     eps_flat = 0 ∧
     eps_cone = 2 ∧
     eps_cone + 4 * kap_bnd = 6 * (5 - 8 + 4) ∧
     e_global = 0 ∧ e_global - l_prod = -1) := by
  refine ⟨by omega, ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

theorem fibered_pullback_compatibility_and_mediator_uniqueness {W A B C : Type}
    (f : A → C) (g : B → C) (pA : W → A) (pB : W → B) (u' : W → A × B) (w : W)
    (h_comm : f (pA w) = g (pB w))
    (hu1 : (u' w).1 = pA w) (hu2 : (u' w).2 = pB w) :
    (let u := fun x => (pA x, pB x);
     (u w).1 = pA w ∧ (u w).2 = pB w ∧ f (u w).1 = g (u w).2 ∧ u' w = u w) ∧
    (let a := (2 : Nat); let b := (3 : Nat);
     let fa := a % 2; let gb := b % 2;
     let l_prod := (1 : Int) * 1;
     let e_global := if fa = gb then (1 : Int) else 0;
     fa = 0 ∧ gb = 1 ∧ l_prod = 1 ∧ e_global = 0 ∧ e_global - l_prod = -1) := by
  refine ⟨⟨rfl, rfl, h_comm, ?_⟩, ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  cases hpair : u' w with
  | mk fst snd =>
    rw [hpair] at hu1 hu2
    dsimp at hu1 hu2
    rw [hu1, hu2]

theorem optional_stopping_expectation_conservation_vs_skew
    (x0 xu xd xuu xud xdu xdd : Int)
    (hm1 : xu + xd = 2 * x0)
    (hmu : xuu + xud = 2 * xu)
    (hmd : xdu + xdd = 2 * xd) :
    (xuu + xud + xdu + xdd = 4 * x0 ∧
     2 * xu + xdu + xdd = 4 * x0) ∧
    (let x0_w := (0 : Int);
     let xu_w := (1 : Int);
     let xdu_w := (1 : Int);
     let xdd_w := (-3 : Int);
     let b_tail := (1 : Int);
     let drawdown := x0_w - xdd_w;
     let l_prod := (1 : Int);
     let e_global := if drawdown ≤ b_tail then (1 : Int) else 0;
     2 * xu_w + xdu_w + xdd_w = 4 * x0_w ∧
     drawdown = 3 ∧
     e_global = 0 ∧
     e_global - l_prod = -1) := by
  refine ⟨⟨by omega, by omega⟩, ⟨by decide, by decide, by decide, by decide⟩⟩

theorem skew_repair_norm_attainment_divergence_and_obstruction
    (a b : Int) (h_skew : 2 * a ≠ b) :
    (let alpha1_30 := -15 * b;
     let alpha2_30 := -6 * (a + 2 * b);
     let alphainf_30 := -10 * (a + b);
     alpha1_30 - alpha2_30 = 3 * (2 * a - b) ∧
     alpha2_30 - alphainf_30 = 2 * (2 * a - b) ∧
     alpha1_30 - alphainf_30 = 5 * (2 * a - b) ∧
     alpha1_30 ≠ alpha2_30 ∧
     alpha2_30 ≠ alphainf_30 ∧
     alpha1_30 ≠ alphainf_30) ∧
    (let a0 : Int := 1; let b0 : Int := -1;
     let r_inf_1 := a0 + 0;
     let r_inf_2 := b0 + 0;
     let phi_inf := (1 : Nat);
     let l1_at_inf_doubled := 2 * (r_inf_1.natAbs + r_inf_2.natAbs);
     let phi_1_doubled := (2 * a0 + 1).natAbs + (2 * b0 + 2).natAbs;
     let e1 := if r_inf_1.natAbs ≤ phi_inf then (1 : Int) else 0;
     let e2 := if r_inf_2.natAbs ≤ phi_inf then (1 : Int) else 0;
     let l_prod := e1 * e2;
     let e_global := if l1_at_inf_doubled ≤ phi_1_doubled then (1 : Int) else 0;
     phi_1_doubled = 3 ∧
     l1_at_inf_doubled = 4 ∧
     l_prod = 1 ∧
     e_global = 0 ∧
     e_global - l_prod = -1) := by
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by decide, by decide, by decide, by decide, by decide⟩⟩

theorem side_information_channel_capacity_and_fiber_error_floor
    (v0 v1 v2 v3 d0 d1 : Int)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (b0 b1 b2 b3 : Bool) :
    (let p0 := if b0 then d1 else d0;
     let p1 := if b1 then d1 else d0;
     let p2 := if b2 then d1 else d0;
     let p3 := if b3 then d1 else d0;
     let err0 := if p0 = v0 then (0 : Int) else 1;
     let err1 := if p1 = v1 then (0 : Int) else 1;
     let err2 := if p2 = v2 then (0 : Int) else 1;
     let err3 := if p3 = v3 then (0 : Int) else 1;
     err0 + err1 + err2 + err3 ≥ 2) ∧
    (let k_distinct : Int := 4;
     let s_capacity : Int := 2;
     let cap_floor := k_distinct - s_capacity;
     let l_prod := (1 : Int);
     let e_global := if cap_floor ≤ 0 then (1 : Int) else 0;
     cap_floor = 2 ∧
     e_global = 0 ∧
     e_global - l_prod = -1) := by
  refine ⟨?_, ⟨by decide, by decide, by decide⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> dsimp <;> omega

theorem product_of_experts_disjoint_support_collapse_vs_mixture
    (p1_1 p1_2 p2_1 p2_2 : Int)
    (h1 : p1_1 + p1_2 > 0) (h2 : p2_1 + p2_2 > 0) :
    ((p1_1 + p1_2) + (p2_1 + p2_2) ≥ 2) ∧
    (let a1_1 : Int := 1; let a1_2 : Int := 0;
     let a2_1 : Int := 0; let a2_2 : Int := 1;
     let mass1 := a1_1 + a1_2;
     let mass2 := a2_1 + a2_2;
     let d_poe := a1_1 * a2_1 + a1_2 * a2_2;
     let d_moe_scaled := mass1 + mass2;
     let e1 := if mass1 > 0 then (1 : Int) else 0;
     let e2 := if mass2 > 0 then (1 : Int) else 0;
     let l_prod := e1 * e2;
     let e_global := if d_poe > 0 then (1 : Int) else 0;
     mass1 = 1 ∧
     mass2 = 1 ∧
     d_poe = 0 ∧
     d_moe_scaled = 2 ∧
     l_prod = 1 ∧
     e_global = 0 ∧
     e_global - l_prod = -1) := by
  refine ⟨by omega, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

theorem closed_loop_receipt_feedback_repair_convergence_vs_uninformed_retry :
    (let l0 : Int := 1; let eg0 : Int := 0;
     let d0 := eg0 - l0;
     let l_repaired : Int := 1; let eg_repaired : Int := 1;
     let d_repaired := eg_repaired - l_repaired;
     d0 = -1 ∧ d_repaired = 0 ∧ d_repaired - d0 = 1) ∧
    (let b_inf_scaled : Int := 30;
     let b1_scaled : Int := 30;
     let r0_1 : Int := 20; let r0_2 : Int := -20;
     let l0 := (if absInt r0_1 ≤ b_inf_scaled then (1 : Int) else 0) *
               (if absInt r0_2 ≤ b_inf_scaled then (1 : Int) else 0);
     let eg0 := if absInt r0_1 + absInt r0_2 ≤ b1_scaled then (1 : Int) else 0;
     let r1_1 : Int := 24; let r1_2 : Int := -12;
     let l1 := (if absInt r1_1 ≤ b_inf_scaled then (1 : Int) else 0) *
               (if absInt r1_2 ≤ b_inf_scaled then (1 : Int) else 0);
     let eg1 := if absInt r1_1 + absInt r1_2 ≤ b1_scaled then (1 : Int) else 0;
     let r2_1 : Int := 30; let r2_2 : Int := 0;
     let l2 := (if absInt r2_1 ≤ b_inf_scaled then (1 : Int) else 0) *
               (if absInt r2_2 ≤ b_inf_scaled then (1 : Int) else 0);
     let eg2 := if absInt r2_1 + absInt r2_2 ≤ b1_scaled then (1 : Int) else 0;
     (eg0 - l0 = -1) ∧
     (eg1 - l1 = -1) ∧
     (absInt r1_1 + absInt r1_2 < absInt r0_1 + absInt r0_2) ∧
     (l2 = 1 ∧ eg2 = 1 ∧ eg2 - l2 = 0)) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, ⟨by decide, by decide, by decide⟩⟩⟩

theorem coupled_multi_monitor_joint_repair_whack_a_mole_vs_pareto_convergence :
    (let la : Int := 1; let ega : Int := 1;
     let lb : Int := 1; let egb : Int := 0;
     let l_joint := la * lb;
     let eg_joint := ega * egb;
     l_joint = 1 ∧ eg_joint = 0 ∧ eg_joint - l_joint = -1) ∧
    (let k_queries : Int := 4;
     let b1_budget : Int := 2;
     -- Action 1 (Whack-a-Mole): S = 5, α = 0 -> ω_a = 2 + (5 - 4) = 3 > B_1 = 2
     let s_over : Int := 5;
     let cap_def_over := if k_queries - s_over > 0 then k_queries - s_over else 0;
     let ega_over := if cap_def_over = 0 then (1 : Int) else 0;
     let omega_a_over := 2 + (s_over - 4);
     let egb_over := if absInt omega_a_over ≤ b1_budget then (1 : Int) else 0;
     -- Action 2 (Joint Pareto): S = 4, α = 0 -> ω_a = 2 + (4 - 4) = 2 ≤ B_1 = 2
     let s_pareto : Int := 4;
     let cap_def_pareto := if k_queries - s_pareto > 0 then k_queries - s_pareto else 0;
     let ega_pareto := if cap_def_pareto = 0 then (1 : Int) else 0;
     let omega_a_pareto := 2 + (s_pareto - 4);
     let egb_pareto := if absInt omega_a_pareto ≤ b1_budget then (1 : Int) else 0;
     (ega_over = 1 ∧ egb_over = 0 ∧ ega_over * egb_over = 0) ∧
     (ega_pareto = 1 ∧ egb_pareto = 1 ∧ ega_pareto * egb_pareto = 1)) := by
  refine ⟨⟨by decide, by decide, by decide⟩, ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩⟩

theorem infeasible_coupled_multi_monitor_empty_intersection_oscillation_vs_escalation :
    (∀ s : Int, ¬ (s ≥ 4 ∧ s ≤ 2)) ∧
    (let k_queries : Int := 4;
     let b1_budget : Int := 2;
     let s1 : Int := 4;
     let ega1 := if s1 ≥ k_queries then (1 : Int) else 0;
     let egb1 := if absInt s1 ≤ b1_budget then (1 : Int) else 0;
     let eg_joint1 := ega1 * egb1;
     let defect1 := eg_joint1 - 1;
     let s2 : Int := 2;
     let ega2 := if s2 ≥ k_queries then (1 : Int) else 0;
     let egb2 := if absInt s2 ≤ b1_budget then (1 : Int) else 0;
     let eg_joint2 := ega2 * egb2;
     let defect2 := eg_joint2 - 1;
     let osc_l1 := absInt (ega2 - ega1) + absInt (egb2 - egb1);
     let halt_and_escalate := if (ega1 ≠ egb1) ∧ (ega2 ≠ egb2) ∧ (ega1 ≠ ega2) then (1 : Int) else 0;
     (ega1 = 1 ∧ egb1 = 0 ∧ eg_joint1 = 0 ∧ defect1 = -1) ∧
     (ega2 = 0 ∧ egb2 = 1 ∧ eg_joint2 = 0 ∧ defect2 = -1) ∧
     (osc_l1 = 2 ∧ halt_and_escalate = 1)) := by
  refine ⟨?_, ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩⟩⟩⟩
  intro s ⟨h1, h2⟩
  omega

theorem linearized_pipeline_jacobian_soundness_vs_stealth_blindspot :
    (∀ s1 s2 s3 : Int,
      let w1 := s1 - s2;
      let w2 := s2 - s3;
      let w3 := s1 - s3;
      (w3 = w1 + w2) ∧
      ((s1 = s3 ∧ s1 ≠ s2) → (w1 + w2 = 0 ∧ w1 ≠ 0)) ∧
      ((w1 = 0 ∧ w2 = 0) → (w1 = 0 ∧ w2 = 0 ∧ w3 = 0))) ∧
    (let s1 : Int := 1; let s2 : Int := 0; let s3 : Int := 1;
     let w1 := s1 - s2; let w2 := s2 - s3; let w3 := s1 - s3;
     let i_defect := w1.natAbs + w2.natAbs + w3.natAbs;
     let q_blind_score := (w1 + w2).natAbs;
     let q_coupled_score := w1.natAbs + w2.natAbs;
     let rank_d : Int := 2;
     let rank_qd_blind : Int := 1;
     let rank_qd_coupled : Int := 2;
     let intersect_dim_blind := rank_d - rank_qd_blind;
     let intersect_dim_coupled := rank_d - rank_qd_coupled;
     let l_blind := if q_blind_score = 0 then (1 : Int) else 0;
     let eg_blind := if (l_blind = 1) ∧ (i_defect = 0) ∧ (intersect_dim_blind = 0) then (1 : Int) else 0;
     let defect_blind := eg_blind - l_blind;
     let l_coupled := if (intersect_dim_coupled = 0) ∧ (q_coupled_score = i_defect) then (1 : Int) else 0;
     let eg_coupled := if (l_coupled = 1) ∧ (rank_qd_coupled = rank_d) then (1 : Int) else 0;
     let defect_coupled := eg_coupled - l_coupled;
     (i_defect = 2 ∧ q_blind_score = 0 ∧ q_coupled_score = 2 ∧ intersect_dim_blind = 1 ∧ intersect_dim_coupled = 0) ∧
     (l_blind = 1 ∧ eg_blind = 0 ∧ defect_blind = -1) ∧
     (l_coupled = 1 ∧ eg_coupled = 1 ∧ defect_coupled = 0)) := by
  refine ⟨?_, ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩⟩⟩
  intro s1 s2 s3
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro h
    have hs : s1 = s3 := h.1
    have hne : s1 ≠ s2 := h.2
    refine ⟨?_, ?_⟩
    · clear h hne
      omega
    · intro hz
      exact hne ((Int.sub_eq_zero).mp hz)
  · intro h
    have h1 : s1 - s2 = 0 := h.1
    have h2 : s2 - s3 = 0 := h.2
    clear h
    refine ⟨h1, h2, ?_⟩
    omega

end WitnessedDifference.LggrRecovery.Batch01.FiniteStructures
