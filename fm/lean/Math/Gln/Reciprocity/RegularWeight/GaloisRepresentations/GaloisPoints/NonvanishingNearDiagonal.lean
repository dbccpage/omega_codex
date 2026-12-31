import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisDatum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.RootGaps
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.UnramifiedTaylorWilesBlock
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace NormFunctor
namespace NonvanishingNearDiagonalPoint
open ChangeOfWeight Polynomial

theorem fin_min (n : ℕ) (f : Fin n → ℝ) (hf : ∀ i, 0 < f i) : ∃ ε > (0 : ℝ), ∀ i, ε ≤ f i := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  | inr h =>
    obtain ⟨j, hj⟩ := Finite.exists_min f
    exact ⟨f j, hf j, hj⟩

theorem ne_of_near {K : Type} [NormedField K] (x y : K) (κ d : ℝ) (hy : κ ≤ ‖y‖) (hxy : ‖x - y‖ ≤ d)
    (hd : d < κ) : x ≠ 0 := by
  intro hx
  rw [hx, zero_sub, norm_neg] at hxy
  linarith

theorem norm_mul_sub {K : Type} [NormedField K] (a b a' b' : K) :
    ‖a * b - a' * b'‖ ≤ ‖a‖ * ‖b - b'‖ + ‖a - a'‖ * ‖b'‖ := by
  have : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [this, ← norm_mul, ← norm_mul]
  exact norm_add_le _ _

theorem gneNear : ChangeOfWeight.T.TestSequenceGenericNear := by
  intro l _ E m q k D U ex Q Dn A Δ Tp _ _ _ _ _ Wt V J Ref x₀ r W 𝒜' α' hm hth hG s c' ξ hc' hξ
  obtain ⟨i, κ, hκ, hq0, hqe, hmarg⟩ := hG s c' ξ hc' hξ
  set a : Fin 𝒜'.dL → Fin m → Ql l := fun c e =>
    ((ξ (W.β (MvPolynomial.X (Sum.inl (⟨𝒜'.γg i c, 𝒜'.γg_mem i c⟩, e)))) : OE E) : Ql l) with ha
  choose αξ hαξ using fun c => RootContinuity.split_fin m (a c)
  obtain ⟨h1, h2, h3⟩ := hmarg αξ (fun c e => by rw [hαξ c, RootContinuity.monicOfLowerCoeffs_coeff])
  choose R hR1 hRα hRc using fun c => RootContinuity.roots_cont m (αξ c)
  set Rall := ∑ c, R c with hRall
  have hRle : ∀ c, R c ≤ Rall := fun c =>
    Finset.single_le_sum (f := R) (fun c _ => zero_le_one.trans (hR1 c)) (Finset.mem_univ c)
  have hR0 : 0 ≤ Rall := Finset.sum_nonneg fun c _ => zero_le_one.trans (hR1 c)
  set qn := ‖𝒜'.qL i‖ with hqn
  have hqn0 : 0 ≤ qn := norm_nonneg _
  set θ := κ / (2 * (1 + qn + 2 * Rall)) with hθdef
  have hden : 0 < 2 * (1 + qn + 2 * Rall) := by positivity
  have hθ : 0 < θ := div_pos hκ hden
  have hθκ : θ * (1 + qn + 2 * Rall) < κ := by
    rw [hθdef, div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  choose ε hε hεc using fun c => hRc c θ hθ
  obtain ⟨ε₁, hε₁, hε₁le⟩ := fin_min 𝒜'.dL ε hε
  refine ⟨ε₁, hε₁, ?_⟩
  intro z hO hann hnear μ
  refine ⟨i, ?_⟩
  set b : Fin 𝒜'.dL → Fin m → Ql l := fun c e => z (𝒜'.Th (𝒜'.γg i c) e) with hb
  choose αz hαz using fun c => RootContinuity.split_fin m (b c)
  have hclose : ∀ c, ∀ e : Fin m,
      ‖(∏ s, (X - C (αξ c s))).coeff e - (∏ s, (X - C (αz c s))).coeff e‖ ≤ ε c := by
    intro c e
    rw [hαξ, hαz, RootContinuity.monicOfLowerCoeffs_coeff, RootContinuity.monicOfLowerCoeffs_coeff, norm_sub_rev]
    have h := hnear (MvPolynomial.X (Sum.inl (⟨𝒜'.γg i c, 𝒜'.γg_mem i c⟩, e)))
    rw [show α' (MvPolynomial.X (Sum.inl (⟨𝒜'.γg i c, 𝒜'.γg_mem i c⟩, e))) = 𝒜'.Th (𝒜'.γg i c) e from by
      simp [α']] at h
    exact h.trans (hε₁le c)
  have hz := fun c s => hεc c (αz c) (hclose c) s
  apply 𝒜'.gnz i μ z αz hann hO _ hq0 hqe
  · intro c s
    obtain ⟨_, t, ht⟩ := hz c s
    exact ne_of_near _ _ κ θ (h1 c t) ht.le (by nlinarith)
  · intro c s s'
    obtain ⟨_, t, ht⟩ := hz c s
    obtain ⟨_, t', ht'⟩ := hz c s'
    rw [Ne, ← sub_eq_zero]
    refine ne_of_near _ _ κ (θ * (1 + qn)) (h2 c t t') ?_ (by nlinarith)
    have : αz c s - 𝒜'.qL i * αz c s' - (αξ c t - 𝒜'.qL i * αξ c t') =
        (αz c s - αξ c t) - 𝒜'.qL i * (αz c s' - αξ c t') := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    nlinarith
  · intro c s s' e _
    obtain ⟨hbs, t, ht⟩ := hz c s
    obtain ⟨_, t', ht'⟩ := hz (𝒜'.cc c) s'
    rw [Ne, ← sub_eq_zero]
    refine ne_of_near _ _ κ (θ * (2 * Rall)) (h3 c t t' e) ?_ (by nlinarith)
    rw [sub_sub_sub_cancel_right]
    refine (norm_mul_sub _ _ _ _).trans ?_
    have hα' := hRα (𝒜'.cc c) t'
    have hRc' := hRle (𝒜'.cc c)
    have hRc := hRle c
    nlinarith [norm_nonneg (αz c s), norm_nonneg (αξ (𝒜'.cc c) t'), norm_nonneg (αz c s - αξ c t),
      norm_nonneg (αz (𝒜'.cc c) s' - αξ (𝒜'.cc c) t')]
  · intro c e he
    rw [hαz c]
    rcases Nat.lt_or_ge e m with h | h
    · exact (RootContinuity.monicOfLowerCoeffs_coeff m (b c) ⟨e, h⟩).symm
    · have hem : e = m := le_antisymm he h
      subst hem
      have := hth (𝒜'.γg i c) e le_rfl (𝒜'.γg_mem i c) z hO
      rw [this, if_pos rfl]
      have := RootContinuity.prod_coeff_top e (αz c)
      rw [hαz c] at this
      exact this.symm

end NonvanishingNearDiagonalPoint
end NormFunctor
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace NormFunctor
namespace GaloisDatumConstruction
open ChangeOfWeight

theorem galDOf : ChangeOfWeight.T.GalDOf := by
  intro l _ E m q k D U ex Q Dn A Δ Tp _ _ _ _ _ Wt V J Ref x₀ r W 𝒜' ε₀ α' hW hε0 hε1 hCS hLI hses hkill
    hses0 hkill0 hlat hth ha hb hc hd s c' ξ hc' hξ
  rcases W with ⟨Z, 𝒜, L, Rt, ιR, σR, J₁, dg, XP, 𝓔, f', g', aE, bU, bR, μc⟩
  dsimp only at hW
  subst hW
  obtain ⟨ε₁, hε₁, hb'⟩ := hb s c' ξ hc' hξ
  obtain ⟨ε₂, hε₂, hd'⟩ := hd s c' ξ hc' hξ
  obtain ⟨ε₃, hε₃, hc''⟩ := hc s c' ξ hc' hξ
  have hrad := 𝒜'.rad_pos ε₀ hε0
  refine ⟨min (min ε₁ ε₂) (min ε₃ (𝒜'.rad ε₀)), by positivity, ?_⟩
  intro e he z hsup _ hO hnear
  have hn₁ : ∀ p, ‖z (α' p) - _‖ ≤ ε₁ := fun p =>
    (hnear p).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hn₂ : ∀ p, ‖z (α' p) - _‖ ≤ ε₂ := fun p =>
    (hnear p).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hn₄ : ∀ p, ‖z (α' p) - _‖ ≤ ε₃ := fun p =>
    (hnear p).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hn₃ : ∀ p, ‖z (α' p) - _‖ ≤ 𝒜'.rad ε₀ := fun p =>
    (hnear p).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨j₀, hj₀⟩ := hsup
  obtain ⟨eq⟩ := (hLI A Δ (𝒜'.𝔇.Tr l) (𝒜'.𝔇.alg l) l 𝒜'.𝒦 _ (V (μc e)) (UltrametricNormEstimates.unit_p 𝒜'.𝔇 l)
    (fun a b c h => (hses a b c).mpr h) hkill (hlat e he)).1 j₀
  have hs : ∃ j, ∀ f, (∀ v : 𝒜'.𝒦.K j (V (μc e)), f • v = 0) → z f = 0 :=
    ⟨j₀, fun f hf => (RingHom.mem_ker).mp (UltrametricNormEstimates.mem_of_lgP_ne_zero_of_smul_eq_zero _ _ _ eq hj₀ f hf)⟩
  have h1 := UltrametricNormEstimates.one_deg 𝒜'.𝒦 𝒜'.𝒦₀ (V (μc e)) z (fun f hf => hCS A Δ Tp U 𝒜'.𝔇 l Fact.out 𝒜'.t 𝒜'.u
    𝒜'.𝒦 𝒜'.𝒦₀ 𝒜'.anchor 𝒜'.anchor₀ (V (μc e)) f hf) hs
  have h4 : ∀ i b, ‖z (𝒜'.𝔇.alg l (𝒜'.η i b))‖ ≤ 𝒜'.rad ε₀ := by
    intro i b
    have h := hn₃ (MvPolynomial.C (𝒜'.η i b))
    rw [show α' (MvPolynomial.C (𝒜'.η i b)) = 𝒜'.𝔇.alg l (𝒜'.η i b) from MvPolynomial.eval₂Hom_C _ _ _,
      OneParameterSetting.β, MvPolynomial.eval₂Hom_C] at h
    exact UltrametricNormEstimates.norm_le_of_ultrametric_sub_le _ _ _ h ((ha s c' ξ hc' hξ).1 i b)
  have h5 : ∀ γ, (∀ n, γ n ∈ Dn n) → ∀ e', ‖z (𝒜'.Th γ e') - 𝒜'.th₀ γ e'‖ ≤ 𝒜'.rad ε₀ := by
    intro γ hγ e'
    by_cases he' : e' < m
    · have h := hn₃ (MvPolynomial.X (Sum.inl (⟨γ, hγ⟩, ⟨e', he'⟩)))
      rw [show α' (MvPolynomial.X (Sum.inl (⟨γ, hγ⟩, ⟨e', he'⟩))) = 𝒜'.Th γ e' from by
        simp [α']] at h
      have h2 := (ha s c' ξ hc' hξ).2 ⟨γ, hγ⟩ ⟨e', he'⟩
      exact UltrametricNormEstimates.norm_sub_le_ultrametric_trans _ _ _ _ h h2
    · rw [hth γ e' (not_lt.mp he') hγ z hO, sub_self, norm_zero]
      exact hrad.le
  obtain ⟨y, hy⟩ := 𝒜'.galR₀ ε₀ hε0 hε1 (μc e) z h1 (hb' z hO ⟨V (μc e), h1⟩ hn₁ (μc e)) (hc'' e he z ⟨j₀, hj₀⟩ hO hn₄) hO h4 h5
  exact ⟨y, hy, hd' e he z y ⟨j₀, hj₀⟩ hO hn₂ hy⟩

end GaloisDatumConstruction
end NormFunctor
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace NormFunctor
namespace FixedGaloisDatum
open ChangeOfWeight

theorem fixGalOf : ChangeOfWeight.T.FixGalOf := by
  intro l _ E m q k D U ex Q Dn A Δ Tp _ _ _ _ _ Wt V J Ref x₀ F 𝒜' μ₀ ε₀ z₀ v₀ α'' hF hv hη hε0 hε1 hLI hJ
    hses0 hkill0 hlat hO₀ hth hz₀η hz₀th hne
  rcases F with ⟨Z, 𝒜, FV, S, sA, sZ, ηS, J'⟩
  dsimp only at hF hJ hη hlat hv ⊢
  subst hF
  subst hJ
  obtain ⟨ε₁, hε₁, hne'⟩ := hne
  have hrad := 𝒜'.rad_pos ε₀ hε0
  refine ⟨min ε₁ (𝒜'.rad ε₀), by positivity, ?_⟩
  intro z hsup _ hO hnear
  have hn : ∀ p, ‖z (α'' p) - z₀ (α'' p)‖ ≤ min ε₁ (𝒜'.rad ε₀) := fun p => by
    rw [← hv]; exact hnear p
  obtain ⟨hgW, hdl⟩ := hne' z hsup hO fun p => (hn p).trans (min_le_left _ _)
  obtain ⟨j₀, hj₀⟩ := hsup
  obtain ⟨eq⟩ := (hLI A Δ (𝒜'.𝔇.Tr l) (𝒜'.𝔇.alg l) l 𝒜'.𝒦₀ _ (V μ₀) (UltrametricNormEstimates.unit_p 𝒜'.𝔇 l)
    (fun a b c h => (hses0 a b c).mpr h) hkill0 hlat).1 j₀
  have h1 : ∃ j, ∀ f, (∀ v : 𝒜'.𝒦₀.K j (V μ₀), f • v = 0) → z f = 0 :=
    ⟨j₀, fun f hf => (RingHom.mem_ker).mp (UltrametricNormEstimates.mem_of_lgP_ne_zero_of_smul_eq_zero _ _ _ eq hj₀ f hf)⟩
  have h4 : ∀ i b, ‖z (𝒜'.𝔇.alg l (𝒜'.η i b))‖ ≤ 𝒜'.rad ε₀ := by
    intro i b
    have h := hn (MvPolynomial.C (ηS i b))
    rw [show α'' (MvPolynomial.C (ηS i b)) = 𝒜'.𝔇.alg l (𝒜'.η i b) by
      rw [← hη]; exact MvPolynomial.eval₂Hom_C _ _ _] at h
    exact UltrametricNormEstimates.norm_le_of_ultrametric_sub_le _ _ _ (h.trans (min_le_right _ _)) (hz₀η i b)
  have h5 : ∀ γ, (∀ n, γ n ∈ Dn n) → ∀ e', ‖z (𝒜'.Th γ e') - 𝒜'.th₀ γ e'‖ ≤ 𝒜'.rad ε₀ := by
    intro γ hγ e'
    by_cases he' : e' < m
    · have h := hn (MvPolynomial.X (Sum.inl (⟨γ, hγ⟩, ⟨e', he'⟩)))
      rw [show α'' (MvPolynomial.X (Sum.inl (⟨γ, hγ⟩, ⟨e', he'⟩))) = 𝒜'.Th γ e' from by
        simp [α'']] at h
      have h2 := hz₀th γ hγ e' he'
      exact UltrametricNormEstimates.norm_sub_le_ultrametric_trans _ _ _ _ (h.trans (min_le_right _ _)) h2
    · rw [hth γ e' (not_lt.mp he') hγ z hO, sub_self, norm_zero]
      exact hrad.le
  exact 𝒜'.galR₀ ε₀ hε0 hε1 μ₀ z h1 hgW hdl hO h4 h5

end FixedGaloisDatum
end NormFunctor
end
end
section

noncomputable section
namespace NormFunctor
namespace C

theorem galDOfM : ChangeOfWeight.T.GalDOf := GaloisDatumConstruction.galDOf

theorem nonvanishing_near_diagonal_point : ChangeOfWeight.T.TestSequenceGenericNear := NonvanishingNearDiagonalPoint.gneNear

theorem fixGalOfM : ChangeOfWeight.T.FixGalOf := FixedGaloisDatum.fixGalOf

end C
end NormFunctor
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing

noncomputable section
namespace NormFunctor
namespace BlockCharpolyConjugation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem blk_one {Z : PatchedRingCoordinates D q k} {U : Ultrafilter ℕ} (hA : Z.A U) : ChangeOfWeight.BlockRepresentation.patchedRepUpperBlock Z 1 = 1 := by
  unfold ChangeOfWeight.BlockRepresentation.patchedRepUpperBlock
  rw [hA.one]
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

theorem charpoly_conj_blk {Z : PatchedRingCoordinates D q k} {U : Ultrafilter ℕ} (hA : Z.A U) (hLF : Gal D.L ≤ Gal D.F) (τ g : G)
    (hτ : τ ∈ Gal D.L) (hg : g ∈ Gal D.L) :
    (Z.r fun _ => τ * g * τ⁻¹).toBlocks₁₁.charpoly = (Z.r fun _ => g).toBlocks₁₁.charpoly := by
  have hτs : IsSequenceInSubgroup (Gal D.L) (fun _ : ℕ => τ) := fun _ => hτ
  have hgs : IsSequenceInSubgroup (Gal D.L) (fun _ : ℕ => g) := fun _ => hg
  have e : (fun _ : ℕ => τ * g * τ⁻¹) = (fun _ : ℕ => τ) * (fun _ : ℕ => g) * (fun _ : ℕ => τ)⁻¹ := rfl
  have h1 : (Z.r fun _ => τ * g * τ⁻¹).toBlocks₁₁ =
      ChangeOfWeight.BlockRepresentation.patchedRepUpperBlock Z (fun _ => τ) * ChangeOfWeight.BlockRepresentation.patchedRepUpperBlock Z (fun _ => g) * ChangeOfWeight.BlockRepresentation.patchedRepUpperBlock Z (fun _ => τ)⁻¹ := by
    change ChangeOfWeight.BlockRepresentation.patchedRepUpperBlock Z _ = _
    rw [e, ChangeOfWeight.BlockRepresentation.block_rep_mul hA hLF (ChangeOfWeight.BlockRepresentation.sequence_mul_mem_subgroup hτs hgs) (ChangeOfWeight.BlockRepresentation.sequence_inv_mem_subgroup hτs), ChangeOfWeight.BlockRepresentation.block_rep_mul hA hLF hτs hgs]
  have h2 : ChangeOfWeight.BlockRepresentation.patchedRepUpperBlock Z (fun _ => τ)⁻¹ * ChangeOfWeight.BlockRepresentation.patchedRepUpperBlock Z (fun _ => τ) = 1 := by
    rw [← ChangeOfWeight.BlockRepresentation.block_rep_mul hA hLF (ChangeOfWeight.BlockRepresentation.sequence_inv_mem_subgroup hτs) hτs, inv_mul_cancel, blk_one hA]
  rw [h1, NearbyRootSeparation.charpoly_conj _ _ _ h2]
  rfl

theorem charpoly_at {Z : PatchedRingCoordinates D q k} {U : Ultrafilter ℕ} (hA : Z.A U) (hLF : Gal D.L ≤ Gal D.F) (F : ℕ → Fld)
    (hLv : ChangeOfWeight.FactorsThroughGaloisLevels Z F) (τ g : G) (γ : ℕ → G) (hτ : τ ∈ Gal D.L) (hg : g ∈ Gal D.L) (hγ : IsSequenceInSubgroup (Gal D.L) γ)
    (hgγ : ∀ n, g⁻¹ * γ n ∈ Gal (F n)) (ψ : Pt Z.R) :
    ((Z.r fun _ => τ * g * τ⁻¹).toBlocks₁₁.map ψ).charpoly = ((Z.r γ).toBlocks₁₁.charpoly).map (ψ : Z.R.R →+* Ql l) := by
  have hc := charpoly_conj_blk hA hLF τ g hτ hg
  have hr : Z.r (fun _ => g) = Z.r γ := hLv _ _ (fun _ => hLF hg) (fun n => hLF (hγ n)) hgγ
  rw [hr] at hc
  rw [← hc, ← Matrix.charpoly_map]
  rfl

end BlockCharpolyConjugation
end NormFunctor
end
end
