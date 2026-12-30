import Gln.ZilberPink.SiegelEffective.UniformBounds.FibrePowerStatements
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.NumberDegreeComplexity
import Gln.ZilberPink.SiegelEffective.Monotonicity

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.U
open SiegelZilberPink Matrix Complex MvPolynomial SpecialDimensionCount
variable {g M : ℕ}

theorem fewTh (f : SiegelBackgroundResults) {𝒯} {𝔉 : Pt g → Prop} {c : ℝ} {b δ ω : ℕ} {C : ℕ → ℕ → ℕ} (hl : Lvl g M 𝒯) (hG : GaloisMarkingExistsAtLevel g M)
    (hA : ASat g M) (hb : 16 ≤ b) (hM : M ≤ b) (hm : M ^ (2 * g) ≤ b) (hred : ∀ τ ∈ siegel g, ∃ γ : Sp g, 𝔉 (act γ.1 τ))
    (h𝔉 : ∀ τ, 𝔉 τ → Reduced c τ) (hS : LemSat g c b) (hX : PointComplexityBoundAt g M b) (hC : CountBoundOn g M 𝔉 C)
    (hω : (powerTower 3 b * (C (δ + 1) (16 * b * 1) + 1)) ^ 8 ≤ ω) : FewThetaPointsBound BaseCoefficientSet g M δ ω := by
  intro V hV
  have hmod := f.firstAuxiliaryFact g M 𝒯 hl
  have hsp := f.fTS g M 𝒯 hl hG
  have hcut : IsCutOutByForms (siegel g) (thetaNull₂ M) (⊥ : Subfield ℂ) δ V := hV.imp fun 𝒢 h => ⟨fun P hP => ⟨(h.1 P hP).1, fun m => by
    obtain ⟨q, hq⟩ := (h.1 P hP).2 m
    exact hq ▸ SubfieldClass.ratCast_mem (⊥ : Subfield ℂ) q⟩, h.2⟩
  have hK : FT.FinitelyGeneratedBounded 1 ⊥ := ⟨0, Fin.elim0, algebraicIndependent_empty_type, fun i => i.elim0, ⊥, inferInstance,
    IntermediateField.finrank_bot.le, (bot_le : (⊥ : Subfield ℂ) ≤ IntermediateField.toSubfield ⊥)⟩
  have hM0 := hl.1
  have hz : 0 < 2 * M ^ 2 := by positivity
  have hζ : zt M ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
    rw [zt, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  have hX' : ∀ d, ∀ p ∈ siegel g, F.DegLe ⊥ d (thetaNull₂ M p) → ∃ N ≤ b * d ^ b, SpecialOrbitOfComplexity M (spA M p) N := fun d p hp hd => by
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hX d p hp hd
    exact ⟨n, h4, (((f.secondAuxiliaryFact g _ 𝒯 hl).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩
  have hcard : Fintype.card (LevelCharacteristic g M) = M ^ (2 * g) := by simp [two_mul]
  obtain ⟨u, u1, u2, u3, u4, u5, u6⟩ := OptimalSubvarietyConstants.atoms hb hM hm
  have hb0 : 0 < b := by omega
  obtain ⟨d₀, n₀, a1, -, a3, a4, a5⟩ := OptimalSubvarietyConstants.nums (C := (stab g M).index * C (δ + 1) (2 * (8 * 1 * b)) * b)
    (c := C (δ + 1) (16 * b * 1) + 1) hb0 one_pos one_pos hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * 1 * b) = 16 * b * 1 by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((index_le f.fA2 f.fL2 hl).trans u1) u2) (Nat.le_succ _)) u3 u4 u5
  have hO := specialDimensionCountBound_siegel (δ := δ + 1) (n := 8 * 1 * b) f hl hA hred h𝔉 hS hb0 (by positivity) hC
  have hcnt := FT.top_card f hmod hsp hz hζ hK hcut hb0 hX' hO a3 a1 a4
  rw [hcard] at hcnt
  rw [pow_one, pow_one, mul_one (_ * _ ^ 5)] at a5
  have a6 := (a5.trans (OptimalSubvarietyConstants.omega_le u6 (Nat.succ_pos _))).trans hω
  have hfin : {W | Opt M V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := hcnt s fun W hW => h1 hW
    omega
  refine ⟨hfin, ?_, fun W hW j => ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact ((hcnt _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans a6
  · obtain ⟨P, p1, p2, p3⟩ := (FT.top_deg f hmod hsp hz hζ hK hcut hb0 hX' hO a3 hW rfl).1 j
    rw [hcard] at p2
    exact ⟨_, P, Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ (hcnt {W} fun W' h => Finset.mem_singleton.1 h ▸ hW)).trans a6),
      p1, ⟨p2.1, fun _ => trivial⟩, p3⟩

theorem passage (f : SiegelBackgroundResults) {C : ℕ → ℕ} (hl : IsAdmissibleLevel₃ g M) (h : ∀ δ, FewThetaPointsBound Set.univ g M δ (C δ)) : UniformOptimalSubvarietyBound g M fun δ => C δ ^ 2 := by
  intro Γ hΓ V hV δ hcut
  classical
  obtain ⟨hl, hG⟩ := hl
  obtain ⟨hfin, hn, hd⟩ := h δ V hcut
  have hmod := f.firstAuxiliaryFact g M _ hl
  obtain ⟨-, -, hidx, -, hcl, hinv, -, -⟩ := f.fA2 g M _ hl
  have hq := fun W' => NoetherianQuotients.quot_opt (a := fun (γ : Sp g) τ => act γ.1 τ) (W' := W') (f.closedSetFormsComparison₂ g M _ hl Γ hΓ) f.fN1
    (f.fKR _ _ _ _ _ hmod).1
    (fun τ hτ => ⟨act_one_eq f.fL2 τ, fun γ _ => ⟨act_mem f.fL2 γ hτ, fun δ _ => act_mul_eq f.fL2 δ γ hτ⟩⟩)
    (fun W hW => ⟨finite_translates f.fL2 hidx hinv Γ hW, fun γ _ => hcl γ W hW⟩)
    (fun S hS γ _ => (f.secondAuxiliaryFact g M _ hl).2.1 S hS γ) (special_iff_sat f.fL2 hl hΓ)
    (f.fP3 _ _ _ _ _ _ _ _ _ hmod (f.fTS g M _ hl hG)).1 hV
  have hsub : {W | Optimal (forms Γ) Γ V W} ⊆ orb Γ '' {W | Opt M V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, (((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans
    hn).trans (Nat.le_self_pow two_ne_zero _), fun W' hW' j => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset (Set (Pt g)), ∀ W, W ∈ s ↔ Opt M V W ∧ dm M W = dim (forms Γ) W' :=
    ⟨hfin.toFinset.filter fun W => dm M W = dim (forms Γ) W', fun W =>
      Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
  have hd' : ∀ W ∈ s, DegSt Set.univ M (dim (forms Γ) W') (C δ) W := fun W hW => ((hs W).1 hW).2 ▸ hd W ((hs W).1 hW).1
  choose! e P p0 p1 p2 p3 using fun W hW => hd' W hW j
  choose! k k1 k2 using fun W hW => (p2 W hW).1
  refine ⟨_, ∏ W ∈ s, P W, le_rfl, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k k2⟩, fun _ => trivial⟩,
    fun τ hτ => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun W hW => (k1 W hW).trans (Nat.cast_le.1 (p0 W hW))).trans
      ((Nat.mul_le_mul_right _ (le_trans ?_ hn)).trans_eq (sq _).symm)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun W hW => ((hs W).1 hW).1) hfin
  · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
    rw [map_prod]
    exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (p3 W ((hs W).2 ⟨h1, h3⟩) τ h2)

theorem theta_level_count_of (f : SiegelBackgroundResults) (hq : ∀ g M, 0 < M → ∀ T, T ∈ QuarterTransversals g M ↔ SiegelHeightBound.Qtr T) (good : EffectiveGoodLevel) (lems : EffectiveProjectorSizeBound) (pkg : ThetaPackage) (tc : ThetaConstantsInClass)
    (cnt : PointCountBound) (est : EffectiveEstimate) (eqn : EffectiveThetaEquations) (ht : HTn) (cx : CXn) : FrameAndPassageToGroup := by
  refine ⟨fun g M δ hM hd => ?_, fun g M C => passage f⟩
  have gd := good g M hM hd
  generalize hb : E 20 M = b at gd
  have bg := gd.big
  obtain ⟨e1, e2⟩ := est g M b gd
  have lv : SiegelHeightBound.IsGoodLevelWithMarking g M := ⟨dvd_trans ⟨4, rfl⟩ gd.dvd, ⟨_, gd.lvl, hq g M hM⟩, gd.gal, _, e1⟩
  have h := ht g M _ lv ⟨gd.mono (le_E 30 b), e1, (eqn g M b gd lv).mono (up le_rfl)⟩
  rw [E_E] at h
  have c := cx g M _ (bg.E _) (up0 _ gd.g_le) hM (up0 _ gd.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_E] at c
  have lo := gd.low.trans gd.le.1
  have t := tc g M _ (up0 _ lo) (pkg g M b gd)
  rw [E_E] at t
  have rp : (0 : ℝ) < N.red g := by exact_mod_cast N.red_pos g
  have k : E 74 b ≤ kap M := by
    rw [← hb, E_E]
    exact (E_le_ack (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine ⟨⟨gd.lvl, gd.gal⟩, (eqn g M b gd lv).mono ((up le_rfl).trans k), fewTh f gd.lvl gd.gal gd.as
    (le_trans (by norm_num) (bg.E _)) (up0 _ gd.le.1) (up0 _ gd.le.2) gd.red.1 gd.red.2.1
    ((lems g _ b bg gd.g_le (one_div_pos.2 rp) (by rw [one_div, inv_inv]; exact_mod_cast gd.red.2.2)).mono (upR le_rfl))
    c (cnt g M _ hM (up0 _ lo) t) ?_⟩
  unfold SiegelTowerBound
  generalize kap M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + 1 + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have x2 : E (1 + 2) b ≤ δ + 1 + κ := (up le_rfl).trans x1
  have x3 : δ ≤ δ + 1 + κ := by omega
  have x4 : 1 ≤ δ + 1 + κ := by omega
  exact powerTower_mul_pow_eight_le _ ((bg.E _).mono x1) x1 x2 x3 x4

end SiegelEffective.U
