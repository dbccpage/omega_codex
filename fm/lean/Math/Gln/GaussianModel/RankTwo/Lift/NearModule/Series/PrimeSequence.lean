import Gln.GaussianModel.RankTwo.Heights.TypicalPlace
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.OneSetModule
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.Countable.Main

namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Heights Square Filter

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ}
  [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor E] [GaussianFoundations.Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} (l : (0 : ℝ) < 1)

theorem concrete {j : SitedFieldEmbedding S.const.lin E} {𝒢 : Heights.Ground Q R j} {F} (ℬ : 𝒢.AtPrime F) {γ} (g : (F.sample R ((ℬ.emb 0).comp j)).IsGeneric γ) :
    Concrete 𝒢 (ℬ.legs g l) ℬ.unit := by
  refine ⟨rfl, ℬ.unit_pos, ℬ.excMod_emb, fun u v _ _ A f => (ℬ.emb_germ v (f.scale (principalPosition u) 0)).trans (.trans ?_ (ℬ.emb_germ _ f).symm)⟩
  congr! 2; simp only [mirror, Square.scale, Θ.tr_tr _ _ (f.mem _)]; rw [map_add]; abel_nf

theorem hasReference (same : ∀ p, Θ.primes.div p = W.primes.div p) (moves : Y.Faithful)
    (h : ∀ᶠ F in typicalFar W, F.IsFine → ∀ (j : SitedFieldEmbedding S.const.lin (IteratedFunctionField Θ)) (𝒢 : Heights.Ground Q R j) (ℬ : 𝒢.AtPrime F) (r : ℬ.Ready), HasLift (r.legs l)) :
    HasReference Q R := by
  obtain ⟨j, k⟩ := typical_ready Q R same moves
  refine ((frequently_isFine W).and_eventually (h.and k)).mono fun F ⟨f, h, k⟩ => ?_
  obtain ⟨𝒢, -, ℬ, r⟩ := k f
  exact ⟨_, _, _, _, j, 𝒢, ℬ, _, r.typical.generic_gauss, _, l, concrete .., (h f j 𝒢 ℬ r).hasDemands⟩

end RankTwoForms.Lift.Near
