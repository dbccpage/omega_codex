import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.FormalTheorem
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.FieldsOfDefinition
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.NoetherianQuotients
import Gln.ZilberPink.SiegelEffective.OptimalSubvarieties.Constants

set_option autoImplicit false
noncomputable section
namespace SiegelEffective
open SiegelZilberPink Matrix Complex MvPolynomial SpecialDimensionCount
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem frame (f : SiegelBackgroundResults) : EffectiveFrameStatement := by
  intro g M 𝒯 𝔉 c b C hl hG hA hb hM hm hc hred h𝔉 hS hX hC Γ hΓ V hV
  classical
  have hmod := f.firstAuxiliaryFact g M 𝒯 hl
  have hsp := f.fTS g M 𝒯 hl hG
  have hno := (f.fKR _ _ _ _ _ hmod).1
  refine ⟨exists_cut hno ((f.closedSetFormsComparison₂ g M 𝒯 hl Γ hΓ V).1 hV).1, fun δ D e K he hK hcut => ?_⟩
  have hK' : FT.FinitelyGeneratedBounded D K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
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
  have hnum := fun e (he : 0 < e) => OptimalSubvarietyConstants.nums (C := (stab g M).index * C (δ + 1) (2 * (8 * e * b)) * b)
    (c := C (δ + 1) (16 * b * e) + 1) hb0 he hK'.pos hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((index_le f.fA2 f.fL2 hl).trans u1) u2) (Nat.le_succ _)) u3 u4 u5
  have hO := fun e (he : 0 < e) => specialDimensionCountBound_siegel (δ := δ + 1) (n := 8 * e * b) f hl hA hred h𝔉 hS hb0 (by positivity) hC
  obtain ⟨d₀, n₀, a1, -, a3, a4, a5⟩ := hnum e he
  obtain ⟨d₁, -, -, b2, b3, -⟩ := hnum 1 one_pos
  have hcnt := FT.top_card f hmod hsp hz hζ hK' hcut hb0 hX' (hO e he) a3 a1 a4
  rw [hcard] at hcnt
  have hω := OptimalSubvarietyConstants.le_rpow he (a5.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (OptimalSubvarietyConstants.omega_le u6 (Nat.succ_pos _)) _)))
  have hfin : {W | F.Optimal (siegel g) (F.fm (thetaNull₂ M)) (Special (stab g M)) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := hcnt s fun W hW => h1 hW
    omega
  obtain ⟨-, -, hidx, -, hcl, hinv, -, -⟩ := f.fA2 g M 𝒯 hl
  have hq := fun W' => NoetherianQuotients.quot_opt (a := fun (γ : Sp g) τ => act γ.1 τ) (W' := W') (f.closedSetFormsComparison₂ g M 𝒯 hl Γ hΓ) f.fN1 hno
    (fun τ hτ => ⟨act_one_eq f.fL2 τ, fun γ _ => ⟨act_mem f.fL2 γ hτ, fun δ _ => act_mul_eq f.fL2 δ γ hτ⟩⟩)
    (fun W hW => ⟨finite_translates f.fL2 hidx hinv Γ hW, fun γ _ => hcl γ W hW⟩)
    (fun S hS γ _ => (f.secondAuxiliaryFact g M 𝒯 hl).2.1 S hS γ) (special_iff_sat f.fL2 hl hΓ)
    (f.fP3 _ _ _ _ _ _ _ _ _ hmod hsp).1 hV
  have hsub : {W | Optimal (forms Γ) Γ V W} ⊆ orb Γ '' {W | F.Optimal (siegel g) (F.fm (thetaNull₂ M)) (Special (stab g M)) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, le_trans (Nat.cast_le.2 ?_) hω, fun W' hW' => ⟨fun j => ?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (hcnt _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (Pt g)), ∀ W, W ∈ s ↔ F.Optimal (siegel g) (F.fm (thetaNull₂ M)) (Special (stab g M)) V W ∧
        F.dim (siegel g) (F.fm (thetaNull₂ M)) W = dim (forms Γ) W' :=
      ⟨hfin.toFinset.filter fun W => F.dim (siegel g) (F.fm (thetaNull₂ M)) W = dim (forms Γ) W', fun W =>
        Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose! P p1 p2 p3 using fun W hW =>
      (FT.top_deg f hmod hsp hz hζ hK' hcut hb0 hX' (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
    choose! k k1 k2 using fun W hW => (p2 W hW).1
    refine ⟨_, ∏ W ∈ s, P W, hω, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k k2⟩,
      LeastSpecialComplexity.coeff_prod_mem_subfield (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
    · rw [hcard] at k1
      exact (Finset.sum_le_card_nsmul _ _ _ k1).trans (Nat.mul_le_mul_right _ (hcnt s fun W hW => ((hs W).1 hW).1))
    · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (p3 W ((hs W).2 ⟨h1, h3⟩) τ h2)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, h6⟩ := (FT.top_deg f hmod hsp hz hζ hK' hcut hb0 hX' (hO 1 one_pos) b3 h1 rfl).2
    refine ⟨_, h3 _ h4, cplx_of f hl hΓ (fun τ hτ => (hred τ hτ).imp fun _ => h𝔉 _) hS h6 ?_⟩
    exact_mod_cast (OptimalSubvarietyConstants.cplx_le hb0 hK'.pos (Nat.succ_pos _) u2 u3 b2 h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (OptimalSubvarietyConstants.omega_le u6 (Nat.succ_pos _))) _)

end SiegelEffective
