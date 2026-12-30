import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Prime.Main

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {σ t ε h θ : ℝ} {p : ℕ} {y A A' R R' B : ℝ → G.Sub}

theorem Closes.relVal_left_le (hR : Closes P σ t y A R) (hy : IsSample P σ t y) (hB : Rational P atTop B) :
    ∀ᶠ u in atTop, ∀ (T : G.Sub) (τ : ℝ),
      dist T (G.tensor.left (y u) ⊓ G.tensor.right (A u)) + relVal (G.tensor.left T) (B u) ≤ τ * t →
        relVal (G.tensor.left (R u)) (B u) ≤ τ + 4 * σ := by
  filter_upwards [hy.semistable_rename (IndexRelabelling.even.trans IndexRelabelling.even) (hR.rational.left.inf hB), hy.le_val, hR.relVal_le,
    hR.val_le] with u semi dim inside rank T τ near
  rw [← G.rename_rename_sub, ← G.left_eq] at semi
  rw [dist_eq_relVal_add_relVal] at near
  have size := G.tensor.val_inf (y u) (A u)
  set X := G.tensor.left (y u) ⊓ G.tensor.right (A u)
  have le := val_mono (inf_le_inf_right (G.tensor.left (R u) ⊓ B u) (G.tensor.left_mono (inf_le_left : X ≤ _)))
  have both := relVal_inf_le (G.tensor.left X) (G.tensor.left (R u)) (B u)
  have tri := relVal_triangle (G.tensor.left X) (G.tensor.left T) (B u)
  rw [relVal] at both ⊢
  simp only [Tensor.relVal_left, Tensor.val_left, G.dim_eq, mul_one] at both tri ⊢
  refine le_of_mul_le_mul_right ?_ hy.pos
  linarith [relVal_nonneg T X, mul_le_mul_of_nonneg_right dim (CompleteMetricLattice.val_nonneg (A u)),
    mul_le_mul_of_nonneg_right rank hy.pos.le,
    mul_le_mul_of_nonneg_left (Sample.val_le_one (A u)) (mul_nonneg hy.nonneg hy.pos.le)]

theorem IsSample.nearHeight_product (hy : IsSample P σ t y) (σε : σ ≤ ε) (σh : σ ≤ h) (small : ε ≤ 1)
    (height : ∀ᶠ u in atTop, NearHeight (A u) ε (h * exp u)) :
    ∀ᶠ u in atTop, val (y u) ≤ 2 * t ∧
      NearHeight (G.tensor.left (y u) ⊓ G.tensor.right (A u)) (3 * ε * t) (4 * h * t * exp u) := by
  filter_upwards [hy.height, hy.val_le, height] with u ⟨S, nearS, hS⟩ dim ⟨T, nearT, hT⟩
  have ht := hy.pos
  have σt := mul_le_mul_of_nonneg_right (σε.trans small) ht.le
  have two : val (y u) ≤ 2 * t := by linarith
  have three : val S ≤ 3 * t := by linarith [(abs_le.1 (abs_val_sub_val_le S (y u))).2]
  refine ⟨two, G.tensor.left S ⊓ G.tensor.right T, (G.tensor.dist_inf_inf_le _ _ _ _).trans ?_, by fin_deg, ?_⟩
  · linarith [mul_le_of_le_one_right (dist_nonneg (x := S) (y := y u)) (Sample.val_le_one T),
      mul_le_mul two nearT dist_nonneg (by positivity), mul_le_mul_of_nonneg_right σε ht.le]
  · rw [G.tensor.deg_inf hS.1 hT.1]
    linarith [mul_le_mul_of_nonpos_right (Sample.val_le_one T) (Bundle.IsNeutral.deg_nonpos hS.1), hS.2,
      mul_le_mul_of_nonpos_right three (Bundle.IsNeutral.deg_nonpos hT.1), mul_le_mul_of_nonneg_left hT.2 ht.le,
      mul_le_mul_of_nonneg_right σh (mul_pos ht (exp_pos u)).le]

private theorem dist_le_one (S T : G.Sub) : dist S T ≤ 1 := by
  linarith [MetricLattice.dist_eq S T, Sample.val_le_one (S ⊔ T), CompleteMetricLattice.val_nonneg (S ⊓ T)]

theorem Closes.nearHeight (base : G.HasBaseCurve P) (hy : IsSample P σ t y) (hR : Closes P σ t y A R) (hε : 0 < ε)
    (hσ : σ ∈ Ioc 0 (min ε h)) (height : ∀ᶠ u in atTop, NearHeight (A u) ε (h * exp u)) :
    ∀ᶠ u in atTop, NearHeight (G.tensor.left (R u)) (100 * ε) (100 * h / ε * exp u) := by
  obtain ⟨σε, σh⟩ := le_min_iff.1 hσ.2
  have hh := hσ.1.trans_le σh
  have ht := hy.pos
  rcases le_total 1 ε with large | small
  · exact .of_forall fun u => ⟨⊥, (dist_le_one _ _).trans (by linarith), .mono .bot (neg_nonpos.2 (by positivity))⟩
  obtain ⟨e, he, e₁, e₂⟩ := ((eventually_lt_nhds hε).and (eventually_lt_nhds (mul_pos hε ht))).exists_gt
  obtain ⟨B, hB, slope⟩ := exists_of_slope (h := 50 * h / ε) base hR.rational (by positivity) he
  filter_upwards [slope, hR.relVal_left_le hy hB, hy.nearHeight_product σε σh small height, hR.relVal_le]
    with u ⟨degB, dim, test⟩ holds ⟨_, T, near, hT⟩ inside
  refine ⟨B u, ?_, degB.mono (le_of_eq (by ring))⟩
  replace test := test T _ hT
  rw [show 4 * h * t / (50 * h / ε) = 4 / 50 * (ε * t) by field_simp] at test
  generalize G.tensor.left (y u) ⊓ G.tensor.right (A u) = X at *
  have := holds T (9 * ε) (by linarith [relVal_triangle T X (R u), dist_eq_relVal_add_relVal T X, relVal_nonneg X T,
    mul_le_mul_of_nonneg_right σε ht.le])
  have diff := val_sub_val (B u) (G.tensor.left (R u))
  rw [Tensor.val_left, G.dim_eq] at diff
  linarith [dist_eq_relVal_add_relVal (B u) (G.tensor.left (R u))]

theorem Closes.distAt_le (base : G.HasBaseCurve P) (hy : IsSample P σ t y) (hR : Closes P σ t y A R)
    (hR' : Closes P σ t y A' R') (hε : 0 < ε) (hθ : 0 < θ) (hσ : σ ∈ Ioc 0 (min ε h)) (large : h ≤ ε * (θ * log p))
    (height : ∀ᶠ u in atTop, NearHeight (A u) ε (h * exp u))
    (near : ∀ᶠ u in atTop, distAt P p (θ * exp u) (A u) (A' u) ≤ ε) :
    ∀ᶠ u in atTop, distAt P p (θ * exp u) (R u) (R' u) ≤ 100 * √ε := by
  obtain ⟨σε, σh⟩ := le_min_iff.1 hσ.2
  have ht := hy.pos
  have hs := sqrt_pos.2 hε
  have sq := mul_self_sqrt hε.le
  generalize √ε = s at *
  by_cases hp : ¬p.Prime
  · exact .of_forall fun u => (distAt_of_not_prime hp).trans_le (by positivity)
  rw [not_not] at hp
  rcases le_total 1 s with big | small
  · exact .of_forall fun u => distAt_le_dist.trans ((dist_le_one _ _).trans (by linarith))
  have εs : ε ≤ s := by nlinarith
  obtain ⟨e, he, e₁, e₂⟩ := ((eventually_lt_nhds hε).and (eventually_lt_nhds (mul_pos hε ht))).exists_gt
  obtain ⟨B, hB, atPrime⟩ := exists_at_prime base hR'.rational hp hθ hs he
  have low : 4 * h * t / (θ * log p) ≤ 4 * (ε * t) := by
    rw [div_le_iff₀ (mul_pos hθ (log_prime_pos hp))]
    linarith [mul_le_mul_of_nonneg_right large ht.le]
  filter_upwards [atPrime, hR.relVal_left_le hy hB, hy.nearHeight_product σε σh (εs.trans small) height, hR'.relVal_le,
    near, hR.le_val hy, hR'.val_le] with u ⟨into, test⟩ holds ⟨two, T, close, hT⟩ inside near rank rank'
  have pos := mul_pos hθ (exp_pos u)
  have product : relAt P p (θ * exp u) (G.tensor.left (y u) ⊓ G.tensor.right (A u))
      (G.tensor.left (y u) ⊓ G.tensor.right (A' u)) ≤ 2 * t * ε := by
    rw [relAt, G.tensor.lengthMod_inf_inf (depth_nonneg P p pos.le), mul_div_assoc]
    exact mul_le_mul two (relAt_le_distAt.trans near) relAt_nonneg (by positivity)
  generalize G.tensor.left (y u) ⊓ G.tensor.right (A u) = X at *
  generalize G.tensor.left (y u) ⊓ G.tensor.right (A' u) = X' at *
  have held : relVal (G.tensor.left T) (B u) ≤ 11 * s * t := le_of_mul_le_mul_left (by
    linarith [test T _ hT, relAt_le_add (P := P) (p := p) (t := θ * exp u) T (R' u) X X', dist_eq_relVal_add_relVal T X,
      relVal_nonneg X T, mul_le_mul_of_nonneg_right σε ht.le, congrArg (· * t) sq]) hs
  have := holds T (14 * s) (by linarith [mul_le_mul_of_nonneg_right εs ht.le])
  have tri := relAt_le_add (P := P) (p := p) (t := θ * exp u) (G.tensor.left (R u)) (G.tensor.left (R' u)) (B u)
    (G.tensor.left (R' u))
  rw [relVal_eq_zero_iff.2 le_rfl, G.left_eq, relAt_map, ← G.left_eq] at tri
  rw [distAt]
  linarith [relAt_sub_relAt (P := P) hp pos (R' u) (R u), (abs_le.1 ((abs_val_sub_le_distAt hp pos).trans near)).1]

end FontaineMazurTheory.Monodromy
