import Gln.GaussianModel.RankTwo.Points.Legs.Embedding
import Gln.GaussianModel.RankTwo.Points.Statement
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Main
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.Main
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.MeanTests
import Gln.GaussianModel.RankTwo.Points.Grid.Main
import Gln.GaussianModel.RankTwo.Points.Cuts.Main
import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.Main
import Gln.GaussianModel.RankTwo.Points.Skew.Main
import Gln.GaussianModel.RankTwo.Points.Separation.Main
import Gln.GaussianModel.RankTwo.Points.Balance.Exponents
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.Main
import Gln.GaussianModel.RankTwo.Points.Ruled.Main
import Gln.GaussianModel.RankTwo.Square.Main
import Gln.GaussianModel.RankTwo.Square.Reciprocity.ExplicitKernels
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Pointwise.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main

namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} (R : S.Realises Y)

structure Far.IsTypical (F : Far W) (R : S.Realises Y) (f : SitedFieldEmbedding S.const.lin F.K) : Prop extends F.IsGood R f where
  generic_gauss : (F.sample R f).IsGeneric F.gauss
  invariant : F.Invariant Y.toRules
  rowGap_tendsto_zero : F.HasVanishingRowGap Y.toRules
  rows (s M) : ((F.sample R f).plain s).Iso M → F.grids.RowBound M (Member.degree s 0)
  columns (s) : F.grids.swap.RowBound ((F.sample R f).plain s) (Member.degree s 1)
  blocks : Grid.BlocksFill F.grids (F.sample R f).member
  sharp : (F.sample R f).Sharp F.w skew F.grids.RowBound
  sharp_gauss : (F.sample R f).Sharp F.gauss (.of · ·) fun X b => F.Algebraic F.gauss.ae X.kernel (F.gauss X.rank * b)
  irreducible : (F.sample R f).Irreducible F.gauss
  isSkew : F.IsSkew R f
  shares : (F.sample R f).KeepsShares F.w
  finiteDegrees : F.FiniteDegrees R f
  separate_const : F.SeparatesDeep Y.toRules f

namespace Main
variable [HasCopies L] {Θ : Integers.Theta L} (Q : Square Θ) (same : ∀ p, Θ.primes.div p = W.primes.div p)

instance : Levels.SmallExcess Y.toRules := Levels.smallExcess (nonempty_smallNumbers W).some (scattered Y)

include Q same

variable (Y) in
theorem reciprocal : Levels.Reciprocal Θ Y.toRules := have := Q.hasMembers same Y; Q.reciprocal Y same

variable (Y) in
theorem sameLaw : SameLaw Y Q := have := Q.hasMembers same Y; Points.sameLaw Y Q same

theorem embeds : ∀ᶠ F in typicalFar W, ∃ f, F.Embeds R f := have := Q.hasMembers same Y; typical_embeds Q R same

theorem symmetries : Symmetries R := have := Q.hasMembers same Y; Points.symmetries Q R same

variable (moves : Y.Faithful)
include moves

theorem typical : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → F.IsTypical R f := by
  have := Q.hasMembers same Y; have := reciprocal Y Q same; have := Knives.Short.blocksFill R.unitDegree
  have separate := Separate.typical_separates moves R Q same (symmetries R Q same) (Fixed.hasFixed same _) <| by
    filter_upwards [embeds R Q same, typical_isGeneric R, typical_columns_plain R same] with F ⟨f, e⟩ g c
    exact ⟨f, e, g f e, fun s => ⟨⟨_, e.rows_plain (g f e) F.carries s _ (.refl _)⟩, _, c f e (g f e) s⟩⟩
  filter_upwards [typical_isGeneric R, typical_invariant Y, typical_rowGap_tendsto_zero Y, typical_columns_plain R same,
    Grid.typical_blocksFill R.unitDegree (limitEx_rate Y), typical_sharp R (limitEx_rate Y), typical_sharp_gauss R, typical_isSkew R Q same,
    separate, typical_ruled (symmetries R Q same) Q same, typical_preservesLatticeTests R]
    with F generic invariant rowGap_tendsto_zero columns blocks sharp gauss isSkew separate ruled tests f embeds
  replace generic := generic f embeds
  replace columns := columns f embeds generic
  replace isSkew := isSkew f embeds generic
  have rows := embeds.rows_plain generic F.carries
  have finiteDegrees : F.FiniteDegrees R f := fun s => ⟨⟨_, rows s _ (.refl _)⟩, _, columns s⟩
  exact {
    embeds, generic, invariant, rowGap_tendsto_zero, rows, columns, blocks, isSkew, finiteDegrees
    law := F.plane_law
    separate := (separate f embeds).1
    poised := embeds.poised generic F.carries blocks columns
    ruled := ruled f embeds generic
    generic_gauss := embeds.isGeneric_gauss generic F.carries
    sharp := sharp f
    sharp_gauss := gauss f
    irreducible := embeds.irreducible generic fun s => (finiteDegrees s).2
    shares := Skew.keepsShares isSkew.const generic fun r => Skew.generic_limit isSkew.const r generic fun x m o => tests x m o f
    separate_const := (separate f embeds).2 }

theorem exists_typical : ∀ᶠ F in typicalFar W, ∃ f, F.IsTypical R f := by
  filter_upwards [embeds R Q same, typical R Q same moves] with F e h using e.imp h

theorem hasQuadrics : HasQuadrics R := (exists_typical R Q same moves).mono fun _ h => h.imp fun _ h => h.toIsGood

end Main
end RankTwoForms.Points
