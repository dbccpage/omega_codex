import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.FrameBounds.RowColumnBounds
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.FrameBounds.EventualFrameHulls
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.ComponentFrames
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.CuttingBlocks
import Gln.GaussianModel.RankTwo.Heights.Sizes.Defs
import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.Main

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Planes Component Heights Filter Topology Points
variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y) {j : SitedFieldEmbedding S.const.lin E}

theorem typical_rules [Levels.Reciprocal Θ Y.toRules] [Levels.SmallExcess Y.toRules] (same : ∀ p, Θ.primes.div p = W.primes.div p) (quadrics : HasQuadrics R) :
    ∀ᶠ F : Points.Far W in typicalFar W, ∀ [F.Principal] {𝒢 : Ground Q R j} (𝒜 : 𝒢.AtPrime F) (𝓕 : Heights.Complete.Frames F.surface),
      (𝒜.huge 𝒜.good.generic_gauss).Fits F.surface →
      (∀ a b, 𝓕.late a b = ExactFrameFilter.late (Q := F.sample R ((𝒜.emb 0).comp j)) F.surface ![b, a]) → Rules 𝓕 := by
  have := Knives.Short.blocksFill R.unitDegree
  filter_upwards [typical_supplied R same, typical_allCutsGainBounded R same quadrics, typical_sharp_gauss R] with F supply lines sharp _ 𝒢 𝒜 𝓕 h eq
  have fits : F.surface.Fits (F.sample R ((𝒜.emb 0).comp j)) := h.fits
  specialize supply _ 𝒜.good.embeds fits
  constructor <;> simp only [eq]
  · refine fun _ _ => (ExactFrameFilter.tendsto_fst_under.eventually ExactFrameFilter.eventually_isAlg).mono fun X x => ?_
    obtain ⟨Z, -, -, N, A, B, _, v, -, e⟩ := x.exists_evaluates fits
    exact e ▸ Samp.steady_sampled_of_steadyUnderRelations ((F.steady_gauss R _).allSteady (Tracks.of_le v ExactFrameFilter.ae_right))
  · intro γ γ0
    have gives {A : ℝ} (p : 0 < A) := ExactFrameFilter.gives_floor (a := ![0, A]) (Fin.forall_fin_two.2 ⟨le_rfl, p.le⟩)
    refine (fibreCutGainLE_first fits supply (V := fun A => ExactFrameFilter.block (𝒜.huge 𝒜.good.generic_gauss) fun i δ => ⌊![0, A] i / δ⌋₊) (fun _ _ => ⟨_, isCuttingBlock_plain _⟩)
      (fun A p => ExactFrameFilter.tendsto_under_block h (gives p)) (fun γ p => (lines γ p).imp fun C h a b A x y z => ?_) γ0).imp
        fun C worn a b A b1 big pa le s m => ?_
    · refine eventually_curry_iff.2 <| (h a b A x y z).mono fun δ h => h.mono fun r h => ?_
      rintro _ ⟨-, B, A, φ, _, listed, basis, v, rfl⟩
      simpa [ExactFrameFilter.block, blocks] using h B listed 𝒜.good basis v
    obtain ⟨δ, late, worn⟩ := ((ExactFrameFilter.tendsto_block h (ExactFrameFilter.knives_neBot h) (gives (pa.trans_le le)) (b := ![b, a]) (𝒳 := s)
      (Fin.forall_fin_two.2 ⟨one_pos.trans_le b1, pa⟩) (by simpa [add_comm] using m)).and (eventually_curry_iff.1 (worn b1 big pa le))).exists
    obtain ⟨r, late, worn⟩ := (late.and worn).exists
    exact ⟨_, _, isCuttingBlock_plain _, (late.and worn).mono fun X h => ⟨mul_comm X.1 _ ▸ h.1, h.2⟩⟩
  · exact fibreCutGainLE_second fits supply (sharp _) fun _ _ _ h => h.1.algebraic

end RankTwoForms.Congruence.Fibre
