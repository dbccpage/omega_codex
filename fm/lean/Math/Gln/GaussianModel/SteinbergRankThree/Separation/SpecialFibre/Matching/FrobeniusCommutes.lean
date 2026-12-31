import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Matching.OffsetDigits

noncomputable section
namespace SteinbergRankThree.Separation.Matching
open GaussianFoundations Filter Topology Coords

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop} {ε : ℝ}

theorem tendsto_frobenius {P y s h} (f : 𝒞.IsFrobenius P y s h) : Tendsto (fun n => (h n).1) atTop (𝓝 1) := (Units.continuous_val.tendsto 1).comp f.tendsto

theorem eventually_mimics {P y s h} (f : 𝒞.IsFrobenius P y s h) (a ρ) (p : 0 < ε) : ∀ᶠ n in atTop, Mimics 𝒞 P a y (s n) (h n) ρ ε := by
  obtain ⟨r, q, near⟩ := exists_re_mem (𝒞.eventually_dist_red a (half_pos p))
  filter_upwards [f.near a (half_pos p), eventually_reRight (tendsto_frobenius f) ρ q] with n b c u v l
  have := (near _ (c v l)).out P y 0 (u * (h n).1 + re v)
  rw [show u * (h n).1 + re v + re (reRight (h n).1 v - v) = (u + re v) * (h n).1 by rw [re.map_sub, re_reRight]; noncomm_ring] at this
  linarith [b (u + re v), dist_triangle_left (P.red (𝒞.val a y (s n) (u + re v))) (P.red (𝒞.val a y 0 (u * (h n).1 + re v))) (P.red (𝒞.val a y 0 ((u + re v) * (h n).1)))]

theorem Laws.commutes (H : Laws 𝒞 good) (ch : 𝒞.Charts (Fin 2)) : 𝒞.Commutes good := by
  obtain ⟨ε, p, C, η, e, k⟩ := H.splits_offset ch
  obtain ⟨J, small⟩ := (eventually_dilRe_le 7 one_pos).exists
  obtain ⟨l, count⟩ := H.few_blocks ch (C * dilRatio ^ J + C * dilRatio ^ J)
  obtain ⟨c, c0, c1⟩ := exists_pos_mul_lt one_pos (5 * l + 2 : ℝ)
  obtain ⟨I, large⟩ := (eventually_dilRe_le 1 c0).exists
  refine ⟨ε, p, k.mono fun R ⟨ρ, k⟩ => (eventually_reRight tendsto_id 2 one_pos).mono fun μ near P y y' g g' fit s h h' f f' => ?_⟩
  obtain ⟨d, d0, d1⟩ := exists_pos_mul_lt c0 ‖reRight μ‖
  filter_upwards [eventually_mimics f 𝒞.ruler ρ e, eventually_mimics f' 𝒞.ruler ρ e, eventually_reRight (tendsto_frobenius f) 2 d0,
    eventually_reRight (tendsto_frobenius f') 2 c0] with n m m' t t'
  generalize (h n).1 = γ, (h' n).1 = γ' at *
  by_contra ne
  obtain ⟨x, hx⟩ : ∃ x, ‖reRight (μ * γ' - γ * μ) x‖ = 5 * c := by
    have : ‖realPart₂ (μ * γ' - γ * μ)‖ ≠ 0 := by rw [norm_ne_zero_iff, map_sub, sub_ne_zero]; exact fun e => ne (realPart₂_eq_iff.1 e.symm)
    use (5 * c / ‖realPart₂ (μ * γ' - γ * μ)‖) • realPart₂ 1
    rw [map_smul, ← realPart₂_mul_right, one_mul, norm_smul_of_nonneg (by positivity), div_mul_cancel₀ _ this]
  refine count (J := 0) g g' (((k P y y' g' 0 1 1 (mimics_one e) (mimics_one e) μ (-I) J).or (k P y y' g' _ _ _ m m' μ (-I) J)).mono (by simp) fun _ _ => id)
    (fun i => (i : ℝ) • x) (fun i => reRight μ ((i : ℝ) • x)) fun i il j ji a a' b b' ha ha' hb hb' => ?_
  simp only [Nat.cast_zero, dilRe_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at ha ha' hb hb' ⊢
  have fits v w γ (k : ℤ) (_ : k > -I) x (o : x = re v ∨ x = re w) : 𝒞.meanGap P R 𝒞.ruler y y' (x * (dil ^ k).1.1 * γ) (x * (dil ^ k).1.1 * γ * μ) ≤ ε := by
    obtain rfl | rfl := o <;> rw [← re_dilRe, ← re_reRight γ] <;> exact fit _
  have big v (o : c < ‖v‖) : 1 < ‖dilRe (-I) v‖ := lt_of_not_ge fun a => o.not_ge (by simpa using large _ a)
  have n₁ : ‖a - b‖ ≤ 2 := (norm_sub_le_of_le ha hb).trans (by norm_num)
  have n₂ : ‖a' - b'‖ ≤ 2 := (norm_sub_le_of_le ha' hb').trans (by norm_num)
  let o := a' - b' - (a - b) - (reRight μ (a - b) - (a - b))
  let z := (i - j : ℝ) • reRight (μ * γ' - γ * μ) x
  let w := reRight γ' (a' - b') - (a' - b') - reRight μ (reRight γ (a - b) - (a - b))
  have o₁ : ‖o‖ ≤ 2 + 2 + 1 := norm_sub_le_of_le (norm_sub_le_of_le n₂ n₁) (near _ n₁)
  have w₁ : ‖w‖ ≤ c + c := norm_sub_le_of_le (t' _ n₂) (((reRight μ).le_opNorm_of_le (t _ n₁)).trans d1.le)
  have ⟨z₁, z₂⟩ : 5 * c ≤ ‖z‖ ∧ ‖z‖ ≤ 5 * l * c := by
    have : (j + 1 : ℝ) ≤ i := mod_cast ji
    have : (i : ℝ) ≤ l := mod_cast il.le
    rw [norm_smul_of_nonneg (by linarith), hx]; constructor <;> nlinarith [j.cast_nonneg (α := ℝ)]
  by_cases q : c < ‖o‖
  · exact .inl ⟨fits _ _ _, o, by simp only [o, map_add, map_sub, re_reRight]; noncomm_ring, big _ q, small _ (by linarith)⟩
  · refine .inr ⟨fits _ _ _, z + (o + w), ?_, big _ ?_, small _ ?_⟩
    · simp only [z, ← map_smul, sub_smul]; simp only [o, w, map_add, map_sub, re_reRight]; noncomm_ring
    · linarith [norm_le_add_norm_add z (o + w), norm_add_le o w]
    · linarith [norm_add_le z (o + w), norm_add_le o w]

end SteinbergRankThree.Separation.Matching
