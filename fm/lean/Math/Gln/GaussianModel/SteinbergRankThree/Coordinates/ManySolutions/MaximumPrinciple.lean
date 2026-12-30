import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.FundamentalDomain
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MeanValue.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.NearbyPoints.Main

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology GaussianFoundations Maass RankTwoForms Half Real

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {z₀ : Fin 3 → Cl} {v : Fin 3 → Fin 3 → Cl} {B₀ w H c : ℝ} {𝒞 : Set G}
  {𝕜 𝕜' : Coef}

theorem passing_thick_mono {α : Type} [Finite α] (Y : α → K.Sub Unit) (A) (b : HasBoundedDistortion z₀ B₀) (k : ∀ l, z₀ l ∈ 𝕜) (k' : ∀ j l, v j l ∈ 𝕜) (l : 𝕜 ≤ 𝕜')
    (p : 0 < w) {T : ℕ} (t : 0 < T) (m) : passing 𝕜' Y (thick z₀ v T (fun _ : σ => m) w A) = passing 𝕜 Y (thick z₀ v T (fun _ : σ => m) w A) := by
  have o (𝕜') (l : 𝕜 ≤ 𝕜') : Over 𝕜' (thick z₀ v T (fun _ : σ => m) w A) := by
    refine IsFrame.over (r := (‖v‖ + 1)⁻¹) (T := T) ⟨b, fun _ => l (k _), fun _ _ => l (k' ..), fun j i => ?_, fun i n e => ?_, fun _ _ _ _ => by simp⟩
      (by positivity) p A (.of_forall fun i => ⟨mul_pos t ((σ.base_pos i).trans_le (σ.base_le i)), by simp⟩)
    · exact mul_inv_le_one_of_le₀ (by linarith [norm_le_pi_norm v j, norm_le_pi_norm (v j) i]) (by positivity)
    · rw [MvPolynomial.coeff_C]; split
      exacts [l (prod_mem fun j _ => prod_mem fun _ _ => inv_mem (site_mem k (fun _ => _) j)), zero_mem _]
  linarith [tendsto_nhds_unique (tendsto_length Y (o _ l)) (tendsto_length Y (o _ le_rfl))]

variable (K) in
theorem IsDomain.exists_side (d : IsDomain 𝒞 B₀) (b : HasBoundedDistortion z₀ B₀) (i : LinearIndependent Cl v) (k : ∀ l, z₀ l ∈ 𝕜) (k' : ∀ j l, v j l ∈ 𝕜)
    (p : 0 < w) (h : 0 ≤ H) (c₀ : 0 < c) : ∃ T > 0, ∀ {α : Type} [Finite α] (Y : α → K.Sub Unit) {A V}, (∀ a, IsThickness (A a)) → IsCompact V →
      Window V H A → (∀ᶠ m in atTop, ∀ g ∈ 𝒞, c ≤ passing 𝕜 Y (thick z₀ v T (fun _ : σ => m) w (seen g A))) →
        ∀ {z} {𝕜' : Coef}, LinearIndependent ℚ_[ℓ] z → (∀ j, z j ∈ 𝕜') → c / 2 ≤ passing 𝕜' Y (point z (stdLevel σ) w A) := by
  obtain ⟨B, C₂, p₂, mean⟩ := exists_mean K B₀ p
  obtain ⟨C₁, p₁, region⟩ := d.bounds K B h p
  obtain ⟨C₃, p₃, near⟩ := exists_near K b.indep i k k' p
  have cont : Continuous fun x : ℝ => (1 + x) ^ 3 * (1 - c) + (C₁ + C₂ + 1) * C₂ * x := by fun_prop
  obtain ⟨t, t₀, slope⟩ := ((eventually_gt_atTop 0).and (((cont.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat).eventually_le_const
    (by simp; linarith : _ < 1 - c / 2))).exists
  refine ⟨t * t + t, by positivity, fun Y A V a cV win many z 𝕜' indep mem => ?_⟩
  obtain ⟨B', b'⟩ := exists_hasBoundedDistortion indep
  obtain ⟨C₄, -, last⟩ := d.bounds K B' h p
  have lev := isLevel_stdLevel σ
  suffices ∃ C, ∀ M ≥ 0, length Y M (point z (stdLevel σ) w A) ≤ (1 - c / 2) * M + C by
    obtain ⟨C, l⟩ := this
    have := le_of_tendsto_of_tendsto (tendsto_length Y (over_point A lev.poly p b' mem))
      ((tendsto_id.const_div_atTop C).const_add (1 - c / 2)) <| (eventually_gt_atTop 0).mono fun M n =>
        (div_le_iff₀ n).2 ((l M n.le).trans_eq (by simp only [id]; field_simp))
    linarith
  refine ⟨(1 + (t : ℝ)⁻¹) ^ 3 * (1 - c) * C₃ + C₃ + (C₁ + C₂ + 1) * C₂ * (C₃ + 1) + C₄, fun M n => ?_⟩
  let s := M / t + C₃ + 1
  let Φ₂ := (1 + (t : ℝ)⁻¹) ^ 3 * (1 - c) * (M + C₃) + C₃
  let Φ := Φ₂ + (C₁ + C₂ + 1) * (C₂ * s)
  have s₁ : 1 ≤ s := le_add_of_nonneg_left (by positivity)
  have lower (j : ℕ) : (∃ᶠ m in atTop, Bounds Y A w M 𝒞 B₀ (fun _ : σ => m) (Φ + j)) → ∃ᶠ m in atTop, Bounds Y A w M 𝒞 B₀ (fun _ : σ => m) Φ := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine fun f => ih (Eventually.frequently ?_)
      obtain ⟨m', old, m₁, new⟩ := (f.and_eventually (region Y a win n)).exists
      filter_upwards [eventually_ge_atTop m₁, mean Y cV win n, near Y cV win n, many] with m big mean near many g mem y by'
      have := mean g (Φ := Φ + (j + 1 : ℕ) + C₁) (gain := (C₁ + C₂ + 1) * (C₂ * s)) by' b s₁ (by positivity)
        (new (m := fun _ => m) old (.const _) (.of_forall fun _ => big) g mem) fun y l => by
        have k := near g (mul_pos t₀ t₀) t₀ (l.trans (exp_le_exp.2 (by simp only [s]; linarith)))
        grw [show (((t * t : ℕ) + t) / (t * t : ℕ) : ℝ) = 1 + (t : ℝ)⁻¹ by push_cast; field_simp, ← many g mem] at k
        simp only [Φ, Φ₂]; linarith [(j + 1).cast_nonneg (α := ℝ)]
      rw [mul_div_cancel_right₀ _ (by positivity)] at this; push_cast at this; linarith
  obtain ⟨C, top⟩ := Change.exists_length_bound Y B₀ p n
  obtain ⟨j, big⟩ := exists_nat_ge (C - Φ)
  have start (m : ℕ) : Bounds Y A w M 𝒞 B₀ (fun _ : σ => m) (Φ + j) := fun g _ y b => (top _ (.const _) b).trans (sub_le_iff_le_add'.1 big)
  obtain ⟨m', old, m₁, new⟩ := ((lower j (.of_forall start)).and_eventually (last Y a win n)).exists
  have := new old lev.poly (lev.tendsto.eventually_ge_atTop _) 1 d.one z b'
  rw [show seen 1 A = A by ext; simp [seen]] at this
  simp only [Φ, Φ₂, s, Function.comp, div_eq_mul_inv M] at this slope
  linarith [mul_le_mul_of_nonneg_right slope n]

end SteinbergRankThree.Coordinates.Many
