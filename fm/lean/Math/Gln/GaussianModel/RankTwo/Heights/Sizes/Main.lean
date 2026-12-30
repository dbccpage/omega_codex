import Gln.GaussianModel.RankTwo.Heights.Sizes.TypicalFinePlace
import Gln.GaussianModel.RankTwo.Heights.Sizes.Reciprocity
import Gln.GaussianModel.RankTwo.Heights.Sizes.ExplicitLegs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Main
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.FineSequences

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Square Filter Topology Real ValuedField

variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} {Θ : Integers.Theta L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}

theorem smallTests_holds (R : S.Realises Y) (σ : SmallNumbers W) : SizesDef1 Y σ S := fun T c ε e => by
  let l : Filter (ℕ × LogLeg) := comap Prod.fst atTop ⊓ 𝓟 {x | |x.2.1 - log x.1| ≤ c}
  have top : Tendsto Prod.fst l atTop := tendsto_comap.mono_left inf_le_left
  have near : ∀ᶠ x in l, |x.2.1 - log x.1| ≤ c := mem_inf_of_right (mem_principal_self _)
  have far : Tendsto (·.2.1) l atTop := tendsto_atTop_mono' _ (near.mono fun _ _ => by grind)
    (tendsto_atTop_add_const_right _ (-c) (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp top)))
  have := T.tendsto_rank (s := Leg.exp ∘ Prod.snd) (c := exp c) σ Y top (tendsto_exp_atTop.comp far) (by
      filter_upwards [near, top.eventually_gt_atTop 0] with x h p
      grw [← exp_log (Nat.cast_pos.2 p), ← exp_add, ← le_of_abs_le h, sub_add_cancel]; rfl)
  rw [T.rank_eq R] at this
  exact (eventually_comap.1 (eventually_inf_principal.1 (this.eventually_le_const e))).mono fun P h y => h (P, y) rfl

variable [Sheaves L] [Places L] [HasCopies L] (Q : Square Θ) [Q.Crossings] [Q.Taylor]

variable [Q.HasMembers Y] (R : S.Realises Y)

theorem typical_atPrime (same : ∀ p, Θ.primes.div p = W.primes.div p) (quadrics : HasQuadrics R) (law : SameLaw Y Q) :
    ∃ j : SitedFieldEmbedding S.const.lin (IteratedFunctionField Θ), ∀ᶠ F in typicalFar W, F.IsFine → ∃ 𝒢 : Ground Q R j, 𝒢.toGerms = IteratedFunctionField.germs Q ∧ Nonempty (𝒢.AtPrime F) := by
  obtain ⟨⟨j, g⟩, ⟨σ⟩⟩ := And.intro (IteratedFunctionField.exists_isGround Q R) (nonempty_smallNumbers W)
  let s : Setup Θ R := ⟨j, g, σ, smallTests_holds R σ⟩
  have k : s.Laws Q := ⟨same, (quadrics.and ((sameMeans Y).small σ)).mono fun _ h => ⟨h.1, h.2⟩, reciprocal Q law⟩
  exact ⟨j, (k.usual.and (typical_hasUnit Q same)).mono fun F ⟨h, c, u⟩ fine => ⟨s.ground F Q, rfl, k.atPrime u h fine⟩⟩

end RankTwoForms.Heights
