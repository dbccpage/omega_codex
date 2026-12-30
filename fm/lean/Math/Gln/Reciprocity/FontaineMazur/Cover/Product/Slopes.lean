import Gln.Reciprocity.FontaineMazur.Cover.Product.LeastSlope

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E E' T : Bundle Λ} {d d' ε : ℝ} {S : (Pt K → ℝ) → E.Sub} {S' : (Pt K → ℝ) → E'.Sub}
  {a c : ℝ → ℝ} {L D : Pt K → ℝ}

open Product

namespace IsWeakCurve

variable (hS : IsWeakCurve V d S) (hS' : IsWeakCurve V d' S') (t : Tensor E E' T) {s s' σ : ℝ}
  (hL : IsDivisor L) (hD : IsDivisor D) (ltD : deg D < d')
  (slopes : ∀ a, Weil.IsNullDivisor a → Weil.deg a = d' → SlopesGE Sub.deg ⊥ (S (base a + L)) (-s - Weil.wt a))
  (slopes' : SlopesGE Sub.deg ⊥ (S' D) (-s'))
include hS hS' t hL hD ltD slopes slopes'

theorem slopesGE_of_product (hc : Weil.IsNullDivisor c) (below : L + D ≤ base c) (lt : d' + Weil.deg c < d)
    (le : Weil.wt c ≤ s + s') : SlopesGE Sub.deg ⊥ (S (L + D)) (-(s + s')) := by
  obtain ⟨X, _, _⟩ := law.exists_along
  refine slopesGE_of_tensor fun ε pos => ?_
  obtain ⟨η, η0, hη, small⟩ := exists_mul_le (6 + d) (mul_pos hS.pos pos) pos
  have hc₀ : IsDivisor (base c : Pt K → ℝ) := (isDivisor_of_null hc).base
  have belowL := (le_add_of_nonneg_right hD.nonneg).trans below
  have hF := hc₀.sub hL belowL
  refine (eventually_const (f := thin K)).1 ?_
  filter_upwards [hS.eventually_exists_product_of hS' X t hc lt hL belowL
    (fun a ha e => (t.slopesGE_bot (slopes a ha e) slopes').mono (by linarith)) le η0, Product.eventually_small one_pos,
    hS'.eventually_lengthMod_le X hD η0, hS'.eventually_colength_le X hD ltD (X.farDepth_nonneg V hF) η0,
    hS'.eventually_val_farSections X] with Δ ⟨Z, N, hval, hZ, hN, least, full, _, rel⟩ ⟨_, h0, _⟩ len colen far
  have ζ0 := div_pos h0 hS'.pos
  rw [← hval] at len colen far ζ0
  refine ⟨E', T, hS'.isNeutral, t, Z, N, hZ.mono (by gcongr), ζ0, hN, ?_, least.mono (by linarith)⟩
  have h₁ := le_of_abs_le (rel D hD below)
  have h₂ := neg_le_of_abs_le (rel _ hF (by simp))
  rw [add_sub_cancel, lengthMod, relVal_eq_val_sup_sub (Sub.red _ _), Sub.val_red (X.farDepth_nonneg V hF),
    X.size_farDepth V hF.integrable, far, X.dim_farBundle, hS'.dim_eq, hc₀.deg_sub hL, relVal, inf_comm] at h₂
  rw [relVal, t.val_inf, inf_assoc, inf_of_le_right hN] at full
  have h₃ := hS.val_sub_le (hL.add hD) hc₀ below
  rw [hL.deg_add hD] at h₃
  rw [dist_eq_two_mul_relVal, relVal_inf_eq_of_le hN, t.val_inf]
  refine le_of_mul_le_mul_left ?_ hS.pos
  linarith [colen _ le_rfl, mul_le_mul_of_nonneg_left full hS.pos.le, mul_le_mul_of_nonneg_right h₃ ζ0.le,
    mul_le_mul_of_nonneg_right (hS'.le_val hD) ζ0.le, mul_le_mul_of_nonneg_right small ζ0.le]

theorem slopesLE_of_product (adm : Admissible (d - d') (L + D)) (top : SlopesLE Sub.deg (S (L + D)) ⊤ σ)
    (hσ : 0 ≤ σ) : SlopesLE Sub.deg (S' D) ⊤ (σ + s) := by
  obtain ⟨X, _, _⟩ := law.exists_along
  have := hS.isSpace
  have := hS'.isSpace
  have := t.isNeutral
  have d0 := hS.pos
  have d0' := hS'.pos
  refine .of_forall_gt fun τ hτ => ?_
  have fin := FinLE.top slopes'.finDeg_right
  have high := slopesGE_harderNarasimhanStep Sub.deg fin τ
  suffices h : harderNarasimhanStep Sub.deg (S' D) ⊤ τ ≤ S' D by
    simpa only [h.antisymm high.le] using slopesLE_harderNarasimhanStep Sub.deg fin τ
  generalize harderNarasimhanStep Sub.deg (S' D) ⊤ τ = R at high
  rw [← relVal_nonpos_iff]
  by_contra! pos
  obtain ⟨θ, θ0, rfl⟩ : ∃ θ > 0, τ = σ + s + 2 * θ := ⟨(τ - σ - s) / 2, by linarith, by ring⟩
  obtain ⟨M, M0, hM⟩ : ∃ M ≥ 0, s + s' + θ ≤ M := ⟨_, abs_nonneg _, le_abs_self _⟩
  obtain ⟨x, x0, hx⟩ : ∃ x > 0, d' * relVal R (S' D) = d * x := ⟨d' * relVal R (S' D) / d, by positivity, by field_simp⟩
  obtain ⟨η, η0, hη, small⟩ := exists_mul_le (3 + 3 * σ + 5 * θ + 2 * M) (mul_pos θ0 x0) θ0
  obtain ⟨b, null, one, low⟩ := exists_low d0' η0
  have hb := isDivisor_of_null null
  have hH := hL.add hD
  obtain ⟨c, hc, below, lt⟩ := adm.exists_divisor hH.nonneg
  rw [lt_sub_iff_add_lt'] at lt
  obtain ⟨hc', lt'⟩ := room hb one d0' hc lt
  have ha := (isDivisor_smul hb d0'.le).add hL
  have up : base (d' • b) + L + D ≤ base (d' • b + c) := (add_assoc ..).trans_le (add_le_add (le_refl (base _)) below)
  specialize slopes _ (null.smul d0'.le) (by simp [one])
  rw [Weil.wt_smul, low] at slopes
  refine (eventually_const (f := thin K)).1 (hS.eventually_of_diagonals hS' X t ?_)
  filter_upwards [eventually_isDiagonal d0' η0, hS.diagonal_relVal hS' X t hc' lt' η0,
    hS.diagonal_mul_le hS' X t hc' lt' hD η0, hS.diagonal_inf_cofactor hS' X t hb one η0,
    hS.diagonal_dist_cofactor hS' X t hb one hc lt η0, (eventually_degGE_cofactor hS' null one).diagonals,
    (hS'.eventually_le_lengthMod X hD ltD (mul_pos d0 η0)).diagonals] with m ⟨ζ0, _, _, hU⟩ rel mul inf near hZ len
  rw [low] at hZ
  generalize cofactor d' S' b m.1 = Z at *
  generalize deg m.1 / d' = ζ at *
  have key := relVal_le_of_slopes (R := t.right Z) (B := t.left (S (L + D)) ⊓ t.right Z)
    (A := t.left (S (base (d' • b) + L)) ⊓ t.right R) (s := M)
    ⟨t.finDeg_right hZ.finDeg, by rw [t.deg_right hZ.finDeg, hS.dim_eq, one_mul]; exact hZ.le⟩ hU inf
    (by simpa using t.slopesLE top (.of_neutral hZ.finDeg)) ((t.slopesGE_bot slopes slopes').mono (by linarith))
    (by simpa using (t.slopesGE slopes high).mono (b := σ + θ) (by linarith)) hσ θ0.le
  obtain ⟨n₁, n₂⟩ := relVal_le_of_dist (near _ hH below)
  replace rel := neg_le_of_abs_le (rel R _ D ha hD up)
  specialize mul _ ha up
  specialize len R
  rw [add_assoc] at rel mul
  rw [hx, ← mul_sub, mul_assoc, ← le_div_iff₀' d0] at len
  generalize t.left (S (L + D)) ⊓ t.right Z ⊔ m.2 = B at *
  generalize t.left (S (base (d' • b) + (L + D))) ⊔ m.2 = B' at *
  generalize t.left (S (base (d' • b) + L)) ⊓ t.right R = A at *
  have h₁ : (x - 3 * η) * ζ ≤ relVal A B := by linarith [relVal_triangle A B B']
  have h₂ := (relVal_triangle _ _ _).trans (add_le_add mul n₂)
  linarith [mul_le_mul_of_nonneg_left h₁ θ0.le, mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ M + σ + θ),
    mul_le_mul_of_nonneg_right small ζ0.le, mul_pos η0 ζ0]

end IsWeakCurve

end FontaineMazurTheory.Cover
