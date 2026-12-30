import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.Main
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.FarModuleChoice
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Main
import Gln.GaussianModel.RankTwo.Heights.TypicalPlace
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.Main
import Gln.GaussianModel.RankTwo.MainComponent.Main
import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.ExactFrames

namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Component

instance {K : Lin} [Tensor K] [ValuedField K] {P : Type} (𝓢 : Surface K P) : Counted 𝓢 := ⟨fun 𝒰 => have ⟨_, p, m, _, l, _⟩ := claims 𝓢 𝒰; ⟨p, m, l⟩⟩

variable {Ω E : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

theorem Pads.At.pad {ℋ : Huge S j} {𝓢 : Surface ℋ.K ℋ.Q.toSample.P} {𝔭 : Pads S} {σ n V} (a : 𝔭.At ℋ.Q.toSample 𝓢 σ n V) (F : ℋ.Fits 𝓢)
    (w : ℋ.Q.IsGeneric 𝓢.w) (g : ℋ.Q.IsGeneric 𝓢.g) : F.frames.Pad V.toSample₂ := by
  have := a.hasLim
  have o : (𝔭.sys n).Over S.const ⊤ := Sys.over_sys.2 ⟨Class.top _, trivial, by simpa [a.rank, Pads.sys] using a.rank_pos⟩
  have v {u : Weight _} (h : ℋ.Q.IsGeneric u) (l : u.ae ≤ 𝓢.w.ae ⊔ 𝓢.g.ae) := (h.values_twist (.act S (.of 1 σ))).1 fun ε p =>
    (a.values ε p).imp fun _ e => ⟨e.1, e.2.filter_mono (l.trans (Pads.ae_add ..).ge)⟩
  replace w := v w le_sup_left; replace g := v g le_sup_right
  exact ExactFrameFilter.pad_of_isLattice F _ (Z := (S.act (.of 1 σ)).sysMap (𝔭.sys n)) (S.over_act.2 o)
    ⟨_, by simpa [Pads.sys, Space.toSample₂, a.source, fnOver] using Sample.evaluates_sys w ⊤, .refl _⟩
    ⟨Submonoid.subset_closure ⟨_, _, _, this, by rw [(S.surf.isChange _).field_eq_fnField]; exact fnOver_mem S _ _, w, g, rfl⟩,
      by simp [a.rank_toSample], by simpa [a.rank_toSample] using a.rank_pos⟩

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} {C : Coordinate W}
  {R : S.Realises C} {𝒢 : Ground Q R j} {F : Far W} {𝒜 : 𝒢.AtPrime F}

theorem _root_.RankTwoForms.Heights.Ground.AtPrime.Ready.hasModules [Q.HasMembers C] (h : 𝒜.Ready) : letI 𝓕 : Frames F.surface := (h.fits one_pos).frames
    HasPresentations 𝒢.toSizes 𝒜.embAt (𝒜.withFrames 𝓕).Q 𝓕 → (𝒜.withFrames 𝓕).HasModules R Θ := fun cheap =>
  have f := h.fits one_pos; have w := h.typical.fits.generic; have g := h.typical.fits.gauss
  RankTwoForms.Heights.Complete.hasModules 𝒜 _ w g h.typical.isSkew.ranks_gauss (Frames.castelnuovo f.frames_algebraic h.near h.typical.isSkew.shares_gauss f.frames_blocks f.frames_absorbsBoth)
    (Near.nearBoxes f.frames_algebraic h.near) fun _ s _ t half _ η _ slow _ deep =>
      ⟨1, exists_choice cheap t half η (fun σ _ n => (Pads.exists_at s w g σ n).imp fun _ a => ⟨a, Pads.At.pad (ℋ := (h.legs one_pos).toHuge) a f w g⟩) slow deep⟩

end RankTwoForms.Heights.Complete
