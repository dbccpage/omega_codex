import Gln.GaussianModel.RankTwo.Heights.Sizes.LiouvilleInequality

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Square Filter

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor]
  [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} [Q.HasMembers Y] {R : S.Realises Y} {s : Setup Θ R} {F : Far W} {c : ℝ}

theorem Setup.Laws.atPrime (k : s.Laws Q) (u : F.HasUnit Q c) (h : s.IsUsual F)
    (fine : Tendsto (fun n => (F.p n, F.v n)) F.𝒰 (Integers.most W.primes)) : Nonempty ((s.ground F Q).AtPrime F) := by
  have e : Θ.primes = W.primes := by have e := k.same; generalize Θ.primes = D at e; cases D; congr; exact funext e
  exact .intro {
    emb := farEmb u 0
    emb_germ _ _ _ _ := farEmb_germ u
    embAt := farAt u 0
    embAt_germ _ _ _ _ := farAt_germ u
    good := let ⟨_, h⟩ := h.good; s.eq_of_embeds u h.embeds ▸ h
    unit := c
    unit_pos := u.pos
    fine
    tendsto_huge := fun _ m => fine (e ▸ most_iff.1 (Taylor.most m))
    large := u.large
    tendsto_unit := u.tendsto
    tendsto_reductionRankModulo X Z _ _ _ := tendsto_reductionRankModulo u X Z
    excMod_emb _ _ _ _ _ _ := excMod_farEmb u
    emb_act x _ _ X m := by simpa only [SitedFieldEmbedding.comp_apply, Setup.act_toLin _ m] using congrArg (fun f : SitedFieldEmbedding _ _ => f (S.const.toLin X)) (s.farEmb_zero u x)
    continuous_emb := continuous_farEmb u 0
    emb_neutral _ _ _ _ m := by obtain ⟨Z, n, rfl⟩ := IteratedFunctionField.neutral_iff.1 m; simp only [farEmb_neutral u n]
    red_sup := red_farEmb_sup u
    losses := k.losses u h fine }

end RankTwoForms.Heights
