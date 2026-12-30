import Gln.GaussianModel.RankTwo.MainComponent.Frames.SmallBase
import Gln.GaussianModel.RankTwo.MainComponent.Frames.PieceDegree
import Gln.GaussianModel.RankTwo.MainComponent.Frames.ConstantGaussExponent.Main
import Gln.GaussianModel.RankTwo.Points.Skew.Irreducible
import Gln.GaussianModel.RankTwo.Points.Grid.Existence
import Gln.GaussianModel.RankTwo.Points.Grid.Main
import Gln.GaussianModel.RankTwo.Points.RandomPoints.HaarLaw
import Gln.GaussianModel.RankTwo.Points.Line.BlockRank
import Gln.GaussianModel.RankTwo.Points.RandomPoints.FixedRatioExcess
import Gln.GaussianModel.RankTwo.Points.Statement

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes ValuedField Filter Topology Component

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K}

theorem gaussRows_pt : ∀ᶠ C in F.grids.filter, ∀ ω r c, F.gaussPt (fun i => (C.pt ω r c i).1) ω.2 = F.gaussRows.pt C ω r :=
  Grid.eventually_grid_all fun _ _ _ _ _ _ _ _ => rfl

@[reducible] def surface : Surface F.K F.Pt where
  w := F.w
  g := F.gauss
  plane := F.plane
  law := F.plane_law
  grids := F.grids.shuffle
  gauss := F.gaussRows.shuffle (fun ω z => F.gaussPt (fun i => (z i).1) ω.2) F.gaussRows_pt
  base ω := limUnder F.𝒰 ω.2.2.1.1
  plane_pt := F.grids.eventually_shuffle (F.grids_plane.mono fun _ h _ _ _ _ => h ..)
  diagonal := F.grids.eventually_shuffle (F.grids_diagonal.mono fun _ h _ _ => (h _).select _ _)
  multiplies := F.grids_multiplies.mono fun _ h => F.grids.eventually_shuffle (h.mono fun _ h _ _ _ => (h _ _).select _ _)
  alike := F.grids.alike_shuffle
  alike_swap := F.grids.alike_swap_shuffle

variable {F} (h : F.IsGood R f) {s t : Multiset Member} {σ : ℝ} {O M : Samp F.K F.Pt}
include h

theorem IsGood.generic_gauss : (F.sample R f).IsGeneric F.gauss := h.embeds.isGeneric_gauss h.generic F.carries

theorem IsGood.piece_rows [IsRich L] (p : F.surface.Piece (Q := F.sample R f) s σ O) (i : (O * (F.sample R f).plain t).Iso M) :
    F.grids.RowBound M (Member.degree s 0 / σ + Member.degree t 0) ∧ F.surface.gauss.Sees M (Member.degree s 0 / σ + Member.degree t 0) := by
  obtain ⟨X, x, l⟩ := Surface.Piece.exists_sys (Q := F.sample R f) p h.generic i
  have k := (h.embeds.rows h.generic F.carries x l).2
  exact ⟨k.1, k.2.shuffle (G := F.grids) (fun ω z => F.gaussPt (fun i => (z i).1) ω.2) F.gaussRows_pt⟩

variable (columns : ∀ t, F.grids.swap.RowBound ((F.sample R f).plain t) (Member.degree t 1))
include columns

theorem IsGood.piece_rigid (p : (F.sample R f).IsPiece F.gauss.ae s M) : Rigid F.gauss M.kernel := by
  rw [← M.sampled_source_kernel] at p
  obtain ⟨X, a⟩ := p.exists_values
  simpa only [inf_of_le_right (M.kernel_le _)] using h.generic_gauss.irreducible (fun s => exists_tendsto_len (columns s)) a

theorem IsGood.fits [IsRich L] (fill : Grid.BlocksFill F.grids (F.sample R f).member) : F.surface.Fits (F.sample R f) where
  generic := h.generic
  gauss := h.generic_gauss
  separate := h.separate
  shallow s := ((F.sample R f).exists_values_plain ((F.sample R f).samp_top_kernel_plain_eq s) F.w).elim fun _ a => (F.sample_steady R f).allSteady a.2
  rows p i := Grids.RowBound.shuffle (h.piece_rows p i).1
  sees p i := (h.piece_rows p i).2
  steady p _ _ _ l := h.piece_rigid columns (p.1.mono le_sup_right) (by within)
  columns t := Grids.columns_shuffle fun _ l => l.swap.deg (columns t)
  fillsRow_turn R η p := (fill.small_turn R η p).mono fun _ h t j l => ⟨Grids.FillsRow.shuffle (h t j l).1, Grids.FillsRow.swap_shuffle (h t j l).2⟩
  slight_turn e := Frames.slight (Q := F.sample R f) (𝓢 := F.surface) (G := F.grids) rfl h.generic fill h.piece_rows columns e

omit h columns

variable (R) in
theorem typical_fits [IsRich L] [ValuedLimits] [HasCopies L] {Θ : Integers.Theta L} [Levels.Reciprocal Θ Y.toRules] [Levels.SmallExcess Y.toRules]
    (same : ∀ p, Θ.primes.div p = W.primes.div p) :
    ∀ᶠ F in typicalFar W, ∀ f, F.IsGood R f → F.surface.Fits (F.sample R f) := by
  filter_upwards [typical_columns_plain R same, Grid.typical_blocksFill R.unitDegree (limitEx_rate Y)] with F c b f h using h.fits (c f h.embeds h.generic) b

end RankTwoForms.Points.Far
