import Gln.ZilberPink.Siegel.ThetaHeightExplicit.Separation
import Gln.ZilberPink.Siegel.ThetaHeightComparison.Conjugate
import Gln.AbelianVarieties.ThetaSpan.GaussianSums
import Gln.AbelianVarieties.ThetaSpan.ThetaConstantDecay
import Gln.AbelianVarieties.ThetaSpan.ConeImage
import Gln.AbelianVarieties.ThetaSpan.ConeClosed
import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.ThetaFunctionTransformation
import Gln.AbcConjecture.NumberFields.ThetaHeights.EffectiveFaltingsHeight.FrameJacobianNonvanishingReduced
import Gln.AbcConjecture.NumberFields.ThetaHeights.EffectiveFaltingsHeight.FrameJacobianNonvanishing
import Gln.AbcConjecture.NumberFields.ThetaHeights.EffectiveFaltingsHeight.ThetaConstantBoundsReduced
import Gln.AbcConjecture.NumberFields.ThetaHeights.EffectiveFaltingsHeight.ThetaCongruenceTransformation

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.N
open SiegelZilberPink.Bridge AbcNumberFields.ThetaHeights Matrix Complex MvPolynomial

theorem frameN : FaltingsHeightExplicit.FrameJacobianNonvanishingWith fun g => 2 * levF g (red g) := by
  have h := frameJacobianNonvanishingWithOf_holds _
    (fun g c => max (FaltingsHeightExplicit.frameJacobianLevel g c) (levF g (red g))) symplecticActionSiegel_holds redWith
    (fun g c hc M hM => frameJacobianNonvanishingReducedExplicit_holds g c hc M ((le_max_left _ _).trans hM))
    (frameJacobianTransportOf_holds symplecticActionSiegel_holds thetaFunctionTransformation_holds
      thetaConstantSmooth_holds)
  convert h using 3 with g
  rw [max_eq_right (show _ ≤ levF g (red g) from ThetaSpanTheory.frame_le g (red_pos g)), max_eq_left (Nat.succ_pos _)]

theorem imageN : FaltingsHeightExplicit.ThetaConeImageWith thetaImageLevel := by
  have h := coneClosedWithOf _ (fun g c => max (FaltingsHeightExplicit.chiDecayLevel g c) (levC g (red g)))
    symplecticActionSiegel_holds redWith thetaFunctionTransformation_holds thetaConstantSmooth_holds
    fun g c hc M hM => chiDecayReducedExplicit_holds g c hc M ((le_max_left _ _).trans hM)
  have h' : FaltingsHeightExplicit.ThetaConeClosedOffWith fun g => 2 * levC g (red g) := by
    convert h using 3 with g
    rw [max_eq_right (show _ ≤ levC g (red g) from ThetaSpanTheory.chi_le g (red_pos g)), max_eq_left (Nat.succ_pos _)]
  exact coneImageWithOf _ _ (thetaConeIdealPrimeOf_holds thetaConstantSmooth_holds)
    (thetaConeTrdegBound_holds symplecticActionSiegel_holds siegelReduction_proved) frameN thetaConstantSmooth_holds h'
    graphPresentationExists_holds zeroLocusClosureOffDisc_holds
    (monicCoverConnectedOf_holds hypersurfaceComplementConnected_holds linewisePolynomial_holds)
    immersionOpenIntoGraph_holds

theorem decayN (g M n : ℕ) (hn : 0 < n) (hM : levC g n ≤ M) : Decay g M n := by
  haveI : NeZero M := ⟨by unfold levC at hM; omega⟩
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h6 : (1 : ℝ) ≤ (6 * (n : ℝ) ^ 2) ^ g := one_le_pow₀ (by nlinarith)
  rintro τ ⟨hτ, r1, r2, r3, r4⟩
  obtain ⟨⟨c', k1⟩, k2, k3⟩ := decayWith g (1 / n) (by positivity) M ((ThetaSpanTheory.chi_le g hn).trans hM) _ h6
    (fun c => tsum_le_of_sum_le' (by positivity) (ThetaSpanTheory.sum_six hn
      (by have : 0 ≤ Real.pi * (1 / (n : ℝ)) ^ 2 := by positivity
          linarith)
      (fun i => by positivity) fun i => (div_le_one hM').2 (Nat.cast_le.2 (c.1 i).2.le))) τ
    ⟨r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hτ.1.apply i j] at this), r3, r4⟩
  have e : (dec g n : ℝ) = ((6 * (n : ℝ) ^ 2) ^ g) ^ 4 ^ g + 32 * n := by rw [dec, ← pow_mul]; push_cast; rfl
  have h7 := le_self_pow₀ h6 (by positivity : 4 ^ g ≠ 0)
  have hδ : 1 / (dec g n : ℝ) ≤ min (1 / 2) (Real.pi * (1 / n) / 32) := by
    refine (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 32 * n) (by linarith)).trans
      (le_min (one_div_le_one_div_of_le two_pos (by linarith)) ?_)
    rw [show Real.pi * (1 / (n : ℝ)) / 32 = Real.pi / (32 * n) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
  refine ⟨⟨ch.symm c', hδ.trans ?_⟩, fun i => ?_, fun T hT => ?_⟩
  · rwa [nul_eq_om_mul_thetaConstant, norm_mul, norm_characteristic_phase, one_mul, Equiv.apply_symm_apply]
  · rw [nul_eq_om_mul_thetaConstant, norm_mul, norm_characteristic_phase, one_mul]; linarith [k2 (ch i)]
  · rw [prod_eq, norm_mul, norm_prod, Finset.prod_eq_one fun i _ => norm_characteristic_phase i, one_mul, toCh_thetaNull_eq_thetaConstant]
    refine (k3 _ ((isQT_iff_isQuarterTransversal_map T).1 (mem_quarterTransversals.1 hT))).trans ?_
    rw [Finset.card_map, card_eq_four_pow_of_isQT (mem_quarterTransversals.1 hT)]
    have htr : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => le_trans (by positivity) (r1 i)
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδ htr)))
      (Real.exp_pos _).le (Nat.cast_nonneg _)

theorem base_named_level_holds : ThetaBaseExplicitLevel := by
  intro g n M hn hM hd
  haveI : NeZero M := ⟨hM.ne'⟩
  have dI : thetaImageLevel g ∣ M := ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans hd
  have d4 : 4 ∣ M := dvd_trans ⟨levF g (red g) * levC g (red g), by rw [thetaImageLevel]; ring⟩ dI
  have d2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ d4
  have h₁ := decayN g M n hn (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd))
  have h₂ := (imageN g).2 M hM dI
  have h₃ := sepN g M hM (((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans hd)
  have h₄ := (thetaFunctionCongruenceExplicit_holds g 2 le_rfl).2 M hM d4 d2
  have h₅ := (frameN g).2 M hM ((dvd_mul_right _ _).trans dI)
  refine ⟨d4, ⟨base_hol, fun T hT => card_eq_four_pow_of_isQT (mem_quarterTransversals.1 hT), base_mono d2, base_chi d4,
    ⟨_, _, one_div_pos.2 (Nat.cast_pos.2 (by unfold dec; positivity)), h₁⟩, ?_, ?_, ?_, eq_zero_of_deriv_nul_eq_mul h₅⟩, h₁⟩
  · rintro x ⟨T, hT, hx⟩ hP
    obtain ⟨τ, hτ, s, e⟩ := h₂ (toCharacteristicCoords x) (fun P hPm => by
        show eval (toCharacteristicCoords x) P = 0
        rw [← sum_homogeneousComponent P, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        obtain ⟨Q, hQ, eQ⟩ := Match.isForm_comp (homogeneousComponent_isHomogeneous k P) (toCharacteristicCoords (g := g) (M := M))
        refine (eQ x).trans (hP k Q hQ fun τ hτ => (eQ _).symm.trans ?_)
        show eval (toCharacteristicCoords (thetaNull₂ M τ)) _ = 0
        rw [toCh_thetaNull_eq_thetaConstant]
        exact eval_component P _ (fun s => hPm _ ⟨τ, hτ, s, rfl⟩) k)
      ⟨_, (isQT_iff_isQuarterTransversal_map T).1 (mem_quarterTransversals.1 hT), fun h0 => hx (by rw [prod_eq, h0, mul_zero])⟩
    have e' : x = s • thetaNull₂ M τ := toCh_injective (by rw [map_smul, toCh_thetaNull_eq_thetaConstant]; exact e)
    refine ⟨τ, hτ, s, fun h0 => hx ?_, e'⟩
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [card_eq_four_pow_of_isQT (mem_quarterTransversals.1 hT)]; positivity)
    exact Finset.prod_eq_zero hi (by rw [e', h0, zero_smul, Pi.zero_apply])
  · intro τ hτ τ' hτ' hp
    obtain ⟨κ, hκ, eκ⟩ := (par_iff τ τ').1 hp
    obtain ⟨γ, hγ, hcg, e⟩ := h₃ τ τ' hτ hτ' ⟨κ, hκ, eκ⟩
    refine ⟨⟨γ, hγ⟩, Subgroup.subset_closure fun σ hσ => (par_iff _ _).2 ?_, e⟩
    obtain ⟨ε, hε, ht⟩ := h₄ γ hγ hcg
    obtain ⟨A, h, h0, e1⟩ := ht τ hτ
    obtain ⟨A', h', h0', e2⟩ := ht σ hσ
    refine ⟨h' 0 * (κ / h 0), mul_ne_zero (h0' 0) (div_ne_zero hκ (h0 0)), funext fun c => ?_⟩
    obtain ⟨c', hc', hn⟩ := nullClassNonzeroTwoOf_holds TorusJoin.thetaVectorNonzeroEven g M τ c hM d2 hτ
    have k1 := e1 0 c'
    have k2 := e2 0 c
    rw [mulVec_zero] at k1 k2
    have k3 : κ * thetaConstant M τ c' = h 0 * ε c' * thetaConstant M τ c' := by
      rw [← e] at k1
      exact (congrFun eκ c').symm.trans k1
    have k4 : ε c = κ / h 0 := by
      rw [hε c c' hc', mul_right_cancel₀ hn k3, mul_div_cancel_left₀ _ (h0 0)]
    rw [k4] at k2
    exact k2
  · intro γ hγ
    obtain ⟨τ, hτ, hfree⟩ := siegelGenericFree_holds g
    obtain ⟨δ, hδ, hcg, e⟩ := h₃ τ (act γ.1 τ) hτ (siegelActionSiegel_holds g _ _ γ.2 hτ).2
      ((par_iff _ _).1 (par_of_stab hγ τ hτ))
    let d : Sp g := ⟨δ, hδ⟩
    have hM' := siegelActionMul_holds g
    have hfix : siegelAction (d⁻¹ * γ).1 τ = τ := by
      rw [show siegelAction (d⁻¹ * γ).1 τ = siegelAction d⁻¹.1 (act γ.1 τ) from (hM' _ _ _ d⁻¹.2 γ.2 hτ).1, e,
        ← show siegelAction (d⁻¹ * d).1 τ = siegelAction d⁻¹.1 (siegelAction δ τ) from (hM' _ _ _ d⁻¹.2 hδ hτ).1,
        inv_mul_cancel]
      exact siegelActionOne_holds g τ
    have hγe : γ.1 = δ * (d⁻¹ * γ).1 := congrArg Subtype.val (mul_inv_cancel_left d γ).symm
    rw [mul_comm M 2] at hcg
    rcases hfree _ (d⁻¹ * γ).2 hfix with h1 | h1
    · left; rw [hγe, h1, mul_one]; exact hcg
    · right; rw [hγe, h1]
      intro i j
      have : δ * -1 - -1 = -(δ - 1) := by simp only [mul_neg, mul_one, neg_sub]; abel
      rw [this, Matrix.neg_apply]
      exact (hcg i j).neg_right

theorem conjugate_point_named_level_holds : ThetaConjugationExplicitLevel := by
  intro g L hL hd σ k hk τ hτ
  have d4 : 4 ∣ L := dvd_trans ⟨levF g (red g) * levC g (red g), by rw [thetaImageLevel]; ring⟩ hd
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  obtain ⟨⟨k', hk'⟩, t, ek⟩ := exists_rem (L := 2 * L ^ 2) (by positivity) k
  have ekc : (k : ℂ) = k' + 2 * L ^ 2 * t := by exact_mod_cast ek
  have hσ : ∀ n : ℤ, σ (ex (n / (2 * L ^ 2))) = ex (n * k / (2 * L ^ 2)) := by
    intro n
    rw [div_eq_mul_one_div, ex_zpow, map_zpow₀, hk, ← ex_zpow, mul_div_assoc]
  have hlev : σ (levelRootOfUnity L 1) = levelRootOfUnity L k' := by
    have e1 : levelRootOfUnity L 1 = ex ((2 : ℤ) / (2 * L ^ 2)) := by
      rw [levelRootOfUnity, ex]; congr 1; push_cast; field_simp
    rw [e1, hσ, levelRootOfUnity, ex, exp_eq_exp_iff_exists_int]
    refine ⟨2 * t, ?_⟩
    rw [ekc]; push_cast; field_simp
  have hcop : Nat.Coprime k' L := by
    have hp : IsPrimitiveRoot (levelRootOfUnity L 1) (L ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (L ^ 2) (by positivity)
      simpa [levelRootOfUnity] using this
    have hq := hp.map_of_injective (f := σ) σ.injective
    have e : levelRootOfUnity L k' = levelRootOfUnity L 1 ^ k' := by
      rw [levelRootOfUnity, levelRootOfUnity, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [hlev, e] at hq
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self L two_ne_zero)
      ((hp.pow_iff_coprime (by positivity) k').1 hq)
  obtain ⟨w, hw⟩ := twistBijective_holds g L hL k' hcop
  have hε : ∀ c : Characteristic g L, twistScalar L k' c ≠ 0 := fun c => exp_ne_zero _
  obtain ⟨T, hT, hχ⟩ := thetaChiNonvanishing g L hL d4 τ hτ
  have hχ' : ∀ c ∈ T, thetaConstant L τ c ≠ 0 := by
    rw [chiProduct, map_prod, Finset.prod_ne_zero_iff] at hχ
    exact fun c hc => by simpa [thetaVector] using hχ c hc
  obtain ⟨τ', hτ', s, e⟩ := (imageN g).2 L hL hd
    (fun c => σ (thetaConstant L τ (w.symm c)) / twistScalar L k' (w.symm c))
    (fun P hP => by
      have := conjZero g L hL σ k' hcop hlev w hw τ hτ 0 (rename Sum.inl P) (by
        rintro _ ⟨ρ, hρ, z, s, r, rfl⟩
        have := hP _ ⟨ρ, hρ, s, rfl⟩
        rw [aeval_rename]
        exact this)
      rw [eval_rename] at this
      exact this)
    ⟨_, twistTransversal_holds g L hL k' d4 hcop w hw T hT, by
      rw [chiProduct, map_prod, Finset.prod_map, Finset.prod_ne_zero_iff]
      intro c hc
      simpa [hε] using hχ' c hc⟩
  have e' : ∀ c, σ (thetaConstant L τ c) = twistScalar L k' c * (s * thetaConstant L τ' (w c)) := by
    intro c
    have := congrFun e (w c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, thetaVector] at this
    rw [← this, mul_div_cancel₀ _ (hε c)]
  refine ⟨τ', hτ', s, fun h0 => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := hT.2.2.2 (show ((0, 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈ _ from fun j => by simp)
    have := e' c
    rw [h0, zero_mul, mul_zero, map_eq_zero] at this
    exact hχ' c hc this
  · choose a p hp using fun j => exists_rem hL (-y (.inr j))
    choose b q hq using fun j => exists_rem hL (y (.inl j))
    have hp' : ∀ j, -(y (.inr j) : ℂ) = (a j : ℕ) + L * p j := fun j => by exact_mod_cast hp j
    have hq' : ∀ j, (y (.inl j) : ℂ) = (b j : ℕ) + L * q j := fun j => by exact_mod_cast hq j
    have yl : ∀ j, ((fromBlocks (k • 1) 0 0 1 : Mat g ℤ) *ᵥ y) (.inl j) = k * y (.inl j) := by
      intro j; simp [fromBlocks_mulVec, smul_mulVec]
    have yr : ∀ j, ((fromBlocks (k • 1) 0 0 1 : Mat g ℤ) *ᵥ y) (.inr j) = y (.inr j) := by
      intro j; simp [fromBlocks_mulVec]
    have hdm : ∀ j, ((k' * (b j : ℕ) % L : ℕ) : ℂ) + L * ((k' * (b j : ℕ) / L : ℕ) : ℂ) = k' * (b j : ℕ) :=
      fun j => by exact_mod_cast Nat.mod_add_div (k' * (b j : ℕ)) L
    rw [th_eq τ _ (a, b) p q (fun j => by push_cast; field_simp; linear_combination hp' j)
        (fun j => by push_cast; field_simp; linear_combination hq' j),
      th_eq τ' _ (w (a, b)) p (fun j => ((k' * (b j : ℕ) / L : ℕ) : ℤ) + 2 * L * t * (b j : ℕ) + k * q j)
        (fun j => by
          rw [hw, yr]; show _ = ((a j : ℕ) : ℂ) / L + _
          push_cast; field_simp; linear_combination hp' j)
        (fun j => by
          rw [hw, yl]; show _ = ((k' * (b j : ℕ) % L : ℕ) : ℂ) / L + _
          have := hdm j
          generalize (k' * (b j : ℕ) % L : ℕ) = u at this ⊢
          generalize (k' * (b j : ℕ) / L : ℕ) = v at this ⊢
          push_cast; field_simp
          linear_combination (k : ℂ) * hq' j - this + ((b j : ℕ) : ℂ) * ekc),
      map_mul, e']
    have e1 : ∑ j, (((((y (.inr j) : ℚ) / L : ℚ)) : ℂ) * ((((y (.inl j) : ℚ) / L : ℚ)) : ℂ) / 2 +
        ((a j : ℕ) : ℂ) / L * q j) =
        ((∑ j, (y (.inr j) * y (.inl j) + 2 * L * (a j : ℕ) * q j) : ℤ) : ℂ) / (2 * L ^ 2) := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e1, hσ, ← mul_assoc, mul_left_comm]
    congr 2
    rw [twistScalar, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-∑ j, 2 * t * (a j : ℕ) * (b j : ℕ), ?_⟩
    simp only [yl, yr, hw, twistCharacteristic]
    rw [← mul_add, mul_comm _ (2 * (Real.pi : ℂ) * I), ← mul_add]
    congr 1
    rw [Int.cast_neg, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize (k' * (b j : ℕ) / L : ℕ) = v
    push_cast; field_simp; ring

end SiegelZilberPink.N
