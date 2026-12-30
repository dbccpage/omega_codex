import Gln.Reciprocity.FontaineMazur.Boxes.Local.Barycentre

noncomputable section

open Finset Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Boxes.Mean

variable {Ω Ω' D A 𝒮 : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite D] [Nonempty D]
  [AddCommGroup A] [Finite A] [AddCommGroup 𝒮] [Finite 𝒮] {P : Points}

@[simps] def tilt (θ : Ω → A) : Equiv.Perm (Ω × A) where
  toFun x := (x.1, x.2 + θ x.1)
  invFun x := (x.1, x.2 - θ x.1)
  left_inv _ := by simp
  right_inv _ := by simp

def strain (θ : Ω → A) (x : P.Point Ω) (y : P.Point A) : ℝ :=
  dist (P.relabel (tilt θ) (P.sum x y)) (P.sum x y)

def arrowDefectAt (β : P.Pairing) (θ : Ω → A) (x : P.Point Ω) (y : P.Point A) : ℝ :=
  β.gap (P.relabel (tilt θ) (P.sum x y)) (P.sum x y)

section

variable (β : P.Pairing) (θ θ' : Ω → A) (x x' : P.Point Ω) (y : P.Point A)

theorem arrowDefectAt_add : arrowDefectAt β (θ + θ') x y ≤ arrowDefectAt β θ x y + arrowDefectAt β θ' x y := by
  have : tilt (θ + θ') = tilt θ' * tilt θ := by ext <;> simp [add_assoc]
  refine (β.gap_triangle _ (P.relabel (tilt θ') (P.sum x y)) _).trans ?_
  rw [this, P.relabel_mul, β.gap_relabel]
  rfl

theorem arrowDefectAt_sum {ι : Type} (s : Finset ι) (θ : ι → Ω → A) (x y) :
    arrowDefectAt β (∑ i ∈ s, θ i) x y ≤ ∑ i ∈ s, arrowDefectAt β (θ i) x y := by
  have : tilt (0 : Ω → A) = 1 := by ext <;> simp
  exact le_sum_of_subadditive (arrowDefectAt β · x y) (by simp [arrowDefectAt, this])
    (fun _ _ => arrowDefectAt_add ..) _ _

theorem arrowDefectAt_comp_le (e : Equiv.Perm Ω) :
    arrowDefectAt β (θ ∘ e) x y ≤ strain θ x' y + 2 * β.gap x' (P.relabel e x) := by
  have comm : (tilt (θ ∘ e)).trans (e.prodCongr (.refl A)) = (e.prodCongr (.refl A)).trans (tilt θ) :=
    Equiv.ext fun _ => rfl
  rw [arrowDefectAt, ← β.gap_relabel (e.prodCongr (.refl A)), P.relabel_relabel, comm, ← P.relabel_relabel,
    P.relabel_prodCongr, P.relabel_refl]
  have near := β.gap_sum_left_le x' (P.relabel e x) y
  have := β.gap_triangle (P.relabel (tilt θ) (P.sum (P.relabel e x) y)) (P.relabel (tilt θ) (P.sum x' y))
    (P.sum (P.relabel e x) y)
  rw [β.gap_relabel, β.gap_comm _ (P.sum x' y)] at this
  have le : _ ≤ strain θ x' y := β.gap_le_dist _ _
  linarith [β.gap_triangle (P.relabel (tilt θ) (P.sum x' y)) (P.sum x' y) (P.sum (P.relabel e x) y)]

theorem strain_le_add_dist : strain θ x y ≤ strain θ x' y + 2 * dist x' x := by
  have := dist_triangle4 (P.relabel (tilt θ) (P.sum x y)) (P.relabel (tilt θ) (P.sum x' y)) (P.sum x' y)
    (P.sum x y)
  simp only [P.dist_relabel, P.dist_sum_left, dist_comm x] at this
  unfold strain
  linarith

theorem strain_smul (a : ℝ≥0) : strain θ (a • x) (a • y) = a * strain θ x y := by
  simp only [strain, ← P.smul_sum, P.relabel_smul, dist_smul_smul]

theorem strain_comp_snd (w : P.Point Ω') : strain (fun v : Ω' × Ω => θ v.2) (P.sum w x) y = strain θ x y := by
  have comm : (tilt fun v : Ω' × Ω => θ v.2).trans (.prodAssoc ..) =
    (Equiv.prodAssoc ..).trans ((Equiv.refl Ω').prodCongr (tilt θ)) := rfl
  rw [strain, ← P.dist_relabel (.prodAssoc ..), P.relabel_relabel, comm, ← P.relabel_relabel,
    P.relabel_prodAssoc, P.relabel_prodCongr, P.relabel_refl, P.dist_sum_right, strain]

theorem strain_zero_le (x : P.Point (Ω' × Ω)) (y) :
    strain θ 0 y ≤ strain (fun v : Ω' × Ω => θ v.2) x y + 2 * ‖x ∔ P.sum (P.neg Ω') 0‖ := by
  set m : P.Point (Ω' × Ω) := P.sum (P.neg Ω') 0
  have fixed : strain (fun v : Ω' × Ω => θ v.2) m 0 = 0 := by rw [strain_comp_snd]; simp [strain]
  rw [← strain_comp_snd θ 0 y (0 : P.Point Ω'), P.sum_zero]
  refine (strain_le_add_dist _ _ (x ∔ m) y).trans (add_le_add ?_ le_rfl)
  rw [strain, show P.sum (x ∔ m) y = P.sum x y ∔ P.sum m 0 by rw [P.sum_coneAdd_sum, coneAdd_zero],
    P.relabel_coneAdd, dist_eq_zero.1 fixed]
  exact dist_coneAdd_right_le ..

end

variable {M : Model} {s : Finset ℕ} {B ε : ℝ} {z z' : ∀ p, M.Place p → M.Point Ω} {η η' : M.Point Ω}

theorem strain_le_integral (h : M.IsBarycentre s B z η) {z' : ∀ p, M.Place p → M.Point A} {η'}
    (h' : M.IsBarycentre s B z' η') (θ : Ω → A) :
    strain θ η η' ≤ M.integral s fun p v => strain θ (z p v) (z' p v) :=
  ((h.sum h').relabel _).dist_le (h.sum h')

theorem norm_sq_le_integral (h : M.IsBarycentre s B z η) (hz : ∀ p v, M.HeightLE (z p v) 0) {y}
    (hy : M.HeightLE y 0) : ‖y‖ ^ 2 ≤ (M.integral s fun p v => ⟪y, z p v⟫) +
      (2 * ‖y‖ + M.integral s fun p v => ‖z p v‖) * dist η y := by
  have : M.gain s B z η ≤ (M.integral s fun p v => ⟪y, z p v⟫) +
      (M.integral s fun p v => ‖z p v‖) * dist η y := by
    rw [← M.integral_mul_const, ← M.integral_add]
    refine M.integral_mono fun p _ v => ?_
    linarith [le_of_abs_le ((M.atDepth v (B / p)).abs_pair_sub_le_left η y (z p v)),
      M.pair_eq_inner v (B / p) hy (hz p v)]
  have tri : ‖y‖ ≤ dist η y + ‖η‖ := dist_triangle_left y 0 η
  nlinarith [h.norm_sq_le_gain, sq_nonneg (‖y‖ - ‖η‖), EuclideanCone.norm_nonneg y]

theorem norm_sq_le_perturbed (h : M.IsBarycentre s B z η) (h' : M.IsBarycentre s B z' η')
    (hz : ∀ p v, M.HeightLE (z p v) 0) (hz' : ∀ p v, M.HeightLE (z' p v) 0) {y} (hy : M.HeightLE y 0)
    (near : (M.integral s fun p v => dist (z p v) (z' p v)) ≤ ε) : ‖η'‖ ^ 2 ≤
      ‖η‖ ^ 2 + 2 * (M.integral s fun p v => ⟪y, z' p v⟫ - ⟪y, z p v⟫) + dist η y ^ 2 + 2 * ε ^ 2 := by
  have : M.gain s B z' η - M.gain s B z η ≤ (M.integral s fun p v => ⟪y, z' p v⟫ - ⟪y, z p v⟫) +
      dist η y * M.integral s fun p v => dist (z p v) (z' p v) := by
    rw [← M.integral_const_mul, ← M.integral_add, Model.gain, Model.gain, ← M.integral_sub]
    refine M.integral_mono fun p _ v => ?_
    rw [dist_comm (z p v)]
    linarith [(M.atDepth v (B / p)).four_points_dist η y (z' p v) (z p v),
      M.pair_eq_inner v (B / p) hy (hz p v), M.pair_eq_inner v (B / p) hy (hz' p v)]
  linarith [h.norm_sq_sub_le h', pow_le_pow_left₀ (M.integral_nonneg fun _ _ _ => dist_nonneg) near 2,
    sq_nonneg (dist η y - M.integral s fun p v => dist (z p v) (z' p v))]

variable (D A 𝒮) in
@[simps] def regroup : D × A × 𝒮 ≃ (A × D) × 𝒮 :=
  ⟨fun x => ((x.2.1, x.1), x.2.2), fun x => (x.1.2, x.1.1, x.2), fun _ => rfl, fun _ => rfl⟩

theorem dist_le_of_strain {z : ∀ p, M.Place p → M.Point (A × 𝒮)} {η} (h : M.IsBarycentre s B z η)
    {z₀ : ∀ p, M.Place p → M.Point (A × D)} {η₀} (h₀ : M.IsBarycentre s B z₀ η₀) (θ : D → A × 𝒮)
    {z' : ∀ p, M.Place p → M.Point ((A × D) × 𝒮)}
    (eq : ∀ p v, M.relabel ((tilt θ).trans (regroup D A 𝒮)) (M.sum 0 (z p v)) = z' p v)
    (nonneg : ∀ p v, 0 ≤ ⟪M.sum 0 (M.whole 𝒮), z' p v⟫) {a : ∀ p, M.Place p → ℝ≥0} {w : ℝ≥0}
    (hw : (M.integral s fun p v => a p v) ≤ w)
    (near : (M.integral s fun p v => dist (z' p v ∔ a p v • M.sum 0 (M.whole 𝒮))
      (M.sum (z₀ p v) 0 ∔ a p v • M.sum 0 (M.whole 𝒮))) ≤ ε)
    {d : ℝ} (hd : strain θ 0 η + ‖η ∔ M.sum (M.neg A) 0‖ ≤ d) :
    dist η₀ (M.sum (M.whole A) 0) ≤ ε + d + √(2 * (1 + w) * (‖M.whole 𝒮‖ * d)) := by
  have h' := (((M.isBarycentre_zero h.prime h.pos).sum h).relabel _).congr fun p _ v => eq p v
  set η' := M.relabel ((tilt θ).trans (regroup D A 𝒮)) (M.sum 0 η)
  set m : M.Point ((A × D) × 𝒮) := M.sum 0 (M.whole 𝒮)
  set y : M.Point (A × D) := M.sum (M.whole A) 0
  have known : dist (η' ∔ m) (M.sum y 0 ∔ m) ≤ d := by
    have e₁ : M.relabel (regroup D A 𝒮) (M.sum 0 (M.sum 0 (M.whole 𝒮))) = m := by
      simp only [m, ← M.info_snd, ← M.info_comp_snd]
      exact M.relabel_info_eq _ (by simp)
    have e₂ : M.relabel (regroup D A 𝒮) (M.sum 0 (M.whole _)) = M.sum y 0 ∔ m := by
      simp only [m, y, M.sum_coneAdd_sum, coneAdd_zero, zero_coneAdd]
      rw [← M.info_snd, ← M.info_fst, ← M.info_id, ← M.info_prodMap isUniform_fst isUniform_id]
      exact M.relabel_info_eq _ (by simp)
    have e₃ : M.sum (0 : M.Point A) (M.whole 𝒮) = M.sum (M.neg A) 0 ∔ M.whole _ := by
      simp [← M.sum_whole, M.sum_coneAdd_sum]
    refine (dist_triangle _ (M.relabel (regroup D A 𝒮) (M.sum 0 η) ∔ m) _).trans
      (le_trans (add_le_add ((dist_coneAdd_right_le ..).trans ?_) ?_) hd)
    · simp only [η', ← M.relabel_relabel, M.dist_relabel, strain, le_refl]
    · rw [← e₂, ← e₁, ← M.relabel_coneAdd, M.dist_relabel, M.sum_coneAdd_sum, coneAdd_zero, M.dist_sum_right,
        e₃, ← M.coneAdd_whole_assoc, dist_coneAdd_self]
  have excess : ⟪m, η'⟫ ≤ ‖M.whole 𝒮‖ * d := by
    have := (inner_sub_inner_le m _ _).trans (mul_le_mul_of_nonneg_left known (EuclideanCone.norm_nonneg _))
    simp only [← coneAdd_comm m, inner_self_coneAdd] at this
    simpa [m] using this
  have main := h'.dist_degenerate_le (A := 1 + w) h₀.sum_zero
    (M.constant_sum M.height_zero (M.height_whole 𝒮)) (M.constant_sum M.height_zero (M.height_neg 𝒮))
    (M.isOpposite_sum (coneAdd_zero _) (M.isOpposite 𝒮)) (fun _ _ _ => by simp [Splits]) near
    (by push_cast; linarith)
  have more : dist (η' ∔ (1 + w) • m) (M.sum y 0 ∔ (1 + w) • m) ≤ d := by
    simpa only [← coneAdd_smul_coneAdd_smul, one_smul] using (dist_coneAdd_right_le _ _ (w • m)).trans known
  have same : dist (M.sum η₀ 0 ∔ (1 + w) • m) (M.sum y 0 ∔ (1 + w) • m) = dist η₀ y := by
    simp [m, M.smul_sum, M.sum_coneAdd_sum]
  have root : √(2 * ((1 + w : ℝ≥0) : ℝ) * (⟪m, η'⟫ - M.integral s fun p v => ⟪m, z' p v⟫)) ≤
      √(2 * (1 + w) * (‖M.whole 𝒮‖ * d)) := by
    push_cast
    gcongr √(_ * ?_)
    linarith [M.integral_nonneg (s := s) fun p _ v => nonneg p v]
  have := (dist_triangle_left _ _ _).trans (add_le_add main more)
  rw [same] at this
  linarith

end FontaineMazurTheory.Boxes.Mean
