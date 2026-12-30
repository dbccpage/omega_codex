import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers

noncomputable section
namespace SteinbergRankThree.Gauss.Sorted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {N A Y N' A' J J' : K.Sub Unit} {T : Set Site} {θ t u κ : ℝ}

def gain (N A Y : K.Sub Unit) (θ : ℝ) : ℝ := len (lat Y) (twist θ (lat N ⊔ sub A)) / exc N A

theorem gain_nonneg : 0 ≤ gain N A Y θ := div_nonneg (len_nonneg ..) (exc_nonneg ..)

theorem gain_perm (g) : gain (perm g N) (perm g A) (perm g Y) θ = gain N A Y θ := by
  rw [gain, gain, ← len_move g (lat Y)]; simp

variable (y : Y ≤ N)
include y

theorem lat_le_target : lat Y ≤ lat N ⊔ sub A := le_sup_of_le_left (lat_mono y)

theorem gain_mono : Monotone (gain N A Y) := fun _ _ h =>
  div_le_div_of_nonneg_right (len_mono_right _ (twist_le_twist h le_rfl) (within_twist_iff.2 (lat_le_target y).within)) (exc_nonneg ..)

theorem gain_eq (a : A ≤ N) (p : 0 ≤ θ) : gain N A Y θ = θ * excMod θ Y A / exc N A := by
  obtain rfl | p := p.eq_or_lt
  · rw [gain, twist_zero, len_of_le (lat_le_target y), zero_mul]
  rw [gain, excMod, mul_div_cancel₀ _ p.ne', ← len_inf_of_le (Z := sub A ⊔ _) (lat_le_sub_iff.2 y), sup_inf_assoc_of_le _ (sub_le_sub_iff_le.2 a),
    Hom.map_sup, twist_sub, twist_lat, sup_comm, inf_comm]

theorem concentrated_cut (pos : 0 < exc N A) (p : 0 ≤ θ) :
    Concentrated (lat N ⊔ sub A) (lat Y ⊔ twist θ (lat N) ⊔ sub A) (θ - gain N A Y θ) (θ ^ 2 / 4) := by
  have l := lat_le_target (A := A) y
  have l' := sup_le l (twist_le _ p)
  have e := len_eq_of_le_left l (twist θ (lat N ⊔ sub A))
  rw [len_twist_eq_fibreRank _ p, lat_sup_sub] at e
  convert concentrated_of_le (a := 0) (b := θ) (l'.trans (twist_zero _).ge) le_sup_right using 1
  · simp [sup_assoc]
  · rw [expMean, ValuedField.vol, len_of_le l', lat_sup_sub, gain]; field_simp; linarith
  · simp

theorem step (j : J ≤ N') (j' : J' ≤ N') (pos : 0 < exc N A) (o : On T N ∧ On T A ∧ On T Y) (o' : On Tᶜ N' ∧ On Tᶜ A' ∧ On Tᶜ J ∧ On Tᶜ J')
    (h : 1 - expProb (lat N' ⊔ sub A') (lat J') t ≤ u) (h' : ∀ s ∈ Set.Icc 0 θ, 1 - expProb (lat N' ⊔ sub A') (lat J) (t - s) ≤ u - κ * (θ - s)) :
    1 - expProb (lat (N ⊓ N') ⊔ sub (A ⊔ A')) (lat (Y ⊓ J ⊔ N ⊓ J')) t ≤ u - κ * gain N A Y θ := by
  obtain ⟨_, _, _⟩ := o
  obtain ⟨_, _, _, _⟩ := o'
  have wy := (lat_le_target (A := A) y).within
  have wj := (lat_le_target (A := A') j).within
  have wj' := (lat_le_target (A := A') j').within
  have e := expProb_smul_sup (by simpa only [lat_sup_sub] using pos.ne') t wy wj wj'
  rw [sup_sub_smul_sup_sub, expProb_inf_target (smul_le_target le_sup_left.within le_sup_left.within)
    (sup_le (smul_le_target wy wj) (smul_le_target .rfl wj')), sup_smul_eq] at e
  simp only [← mul_eq_smul, pow_unit] at e
  rw [lat_mul_lat, lat_mul_lat, lat_mul_lat, sub_mul_eq, sup_comm A'] at e
  have le := e.ge.trans <| expProb_mono (Z := lat (Y ⊓ J ⊔ N ⊓ J') ⊔ sub (A ⊔ A'))
    (by rw [← sup_assoc]; exact sup_le_sup (lat_sup_le ..) (sub_le_sub_iff_le.2 (inf_le_left.trans le_sup_left))) le_rfl
  rw [expProb_sup_sub] at le
  rw [gain, len_twist_eq_mean _ _ _ wy, lat_sup_sub, mul_div_cancel_left₀ _ pos.ne']
  have ae := ae_le_exponent ((lat_le_target (A := A) y).trans (twist_zero _).ge)
  set μ := expLaw (lat N ⊔ sub A) (lat Y)
  set P := expProb (lat N' ⊔ sub A') (lat J') t
  have mass : μ.real .univ ≤ 1 := le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_Iic_atTop μ)) fun s =>
    (expLaw_Iic _ _ s wy).trans_le (expProb_le_one ..)
  have i : Integrable (fun s => max (θ - s) 0) μ := .of_bound (by fun_prop) (max θ 0) <| ae.mono fun s p => by
    rw [Real.norm_of_nonneg (le_max_right ..)]; gcongr; linarith
  have i' : Integrable (fun s => expProb (lat N' ⊔ sub A') (twist s (lat J) ⊔ lat J') t) μ :=
    .of_bound (Antitone.measurable fun _ _ l => expProb_mono (sup_le_sup_right (twist_le_twist l le_rfl) _) le_rfl).aestronglyMeasurable 1 <|
      .of_forall fun _ => (Real.norm_of_nonneg (expProb_nonneg ..)).trans_le (expProb_le_one ..)
  have : ∫ s, (κ * max (θ - s) 0 - (u - (1 - P))) ∂μ ≤ ∫ s, (expProb (lat N' ⊔ sub A') (twist s (lat J) ⊔ lat J') t - P) ∂μ := by
    refine integral_mono_ae ((i.const_mul κ).sub (integrable_const _)) (i'.sub (integrable_const _)) (ae.mono fun s p => ?_)
    beta_reduce
    obtain q | q := le_total s θ
    · have := expProb_mono (M := lat N' ⊔ sub A') (le_sup_left (a := twist s (lat J)) (b := lat J')) (le_refl t)
      rw [expProb_twist] at this; rw [max_eq_left (sub_nonneg.2 q)]; linarith [h' s ⟨p, q⟩]
    · have := expProb_mono (M := lat N' ⊔ sub A') (le_sup_right (a := twist s (lat J)) (b := lat J')) (le_refl t)
      rw [max_eq_right (sub_nonpos.2 q)]; linarith
  rw [integral_sub (i.const_mul κ) (integrable_const _), integral_const_mul, integral_const, smul_eq_mul] at this
  linarith [mul_le_of_le_one_left (sub_nonneg.2 h) mass]

end SteinbergRankThree.Gauss.Sorted
