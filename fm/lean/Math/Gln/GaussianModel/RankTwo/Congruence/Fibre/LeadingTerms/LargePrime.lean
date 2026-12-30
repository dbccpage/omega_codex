import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.Main
import Gln.GaussianModel.RankTwo.Congruence.Fibre.LeadingTerms.BoundedLattices

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Planes Points Heights
variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {R : S.Realises Y} {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K} {𝓒 : Class (Data.lin F.K)} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Tensor E]
  [GaussianFoundations.Complete E] [IsRich E] {j : SitedFieldEmbedding S.const.lin E} {𝒢 : Heights.Ground Q R j} {𝓕 : Heights.Complete.Frames F.surface}

theorem hasLeads (𝒜 : 𝒢.AtPrime F) (e : (𝒜.emb 0).comp j = f) (fits : F.surface.Fits (F.sample R f))
    (late : ∀ a b, ExactFrameFilter.late (Q := F.sample R f) F.surface ![b, a] ≤ 𝓕.late a b) (steady : ∀ {a b}, 0 < a → 0 < b → ∀ᶠ X in 𝓕.late a b, X.1.Steady F.gauss)
    (fibres : Fibres 𝓕) (absorbs : Absorbs (F.sample R f) 𝓕) (frames : ∀ N : Integers.Piece S, N.HasFrames Y f 𝓒) (models : Integers.HasModels Y F f 𝓒) :
    HasLeads S Y 𝓕 := by
  refine Choice.hasLeads ⟨rfl, rfl, rfl⟩ (fun a p b q => ?_) frames steady R fibres absorbs models
  obtain ⟨I, 𝒰, u, X, x, t, frame, large, h⟩ := exists_bounded_frame 𝒜 𝓕 fits (late a b) frames p q e
  exact ⟨I, 𝒰, u, X, x, t, frame, large, fun ε p => (h ε p).mono fun _ ⟨N, M, a, b, r, c, i, v, ⟨h⟩⟩ => ⟨N, M, a, b, r, ⟨c, i, v⟩, h⟩⟩

end RankTwoForms.Congruence.Fibre
