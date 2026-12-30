import Gln.GaussianModel.RankTwo.Points.Cuts.ExactBlocks
import Gln.GaussianModel.RankTwo.Points.Cuts.RowDegree
import Gln.GaussianModel.RankTwo.Points.Cuts.YomdinForLengths
import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.Main
import Gln.GaussianModel.RankTwo.Points.Blocks.Main
import Gln.GaussianModel.RankTwo.Points.Grid.Existence
import Gln.GaussianModel.RankTwo.Points.Grid.Filling.RectangleFilling

namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Real
variable {τ : Scale} {Ω L : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Coordinate W}

theorem typical_sharp (R : S.Realises Y) (rate : Blocks.HasRate Y.toRules) :
    ∀ᶠ F in typicalFar W, ∀ f, (F.sample R f).Sharp F.w skew F.grids.RowBound := by
  filter_upwards [Blocks.typical_fills R.unitDegree rate (Grid.levels W) false] with F fill f γ g
  obtain ⟨η, pos, small⟩ := exists_between (show 0 < min (γ / 2) (1 / 2) by positivity)
  obtain ⟨small, half⟩ := lt_min_iff.1 small
  filter_upwards [fill (η ^ 2 / 2) (by positivity), eventually_gt_atTop 0] with k fill k0 C C0
  filter_upwards [fill, eventually_ge_atTop C, eventually_ge_atTop 1] with r fill large one δ m X x b b0 rank degree
  have d0 := (inv_pos.2 C0).trans_le m.1
  have a0 : 0 < η * (k * δ) := by positivity
  replace fill := fill δ d0
    ((abs_le.2 ⟨log_inv C ▸ log_le_log (by positivity) m.1, log_le_log d0 m.2⟩).trans (by linarith [log_le_log C0 large, log_nonneg one])) 0 _ le_rfl
  rw [Member.turn_zero] at fill
  replace fill : Grid.FillsColumns .. := fill
  have : HasLim (F.value Y.toRules · (skew δ r)) := .of_on Y.countable fun _ => F.on_member ..
  exact (degree.often.wears (γ := η) (V := (F.sample R f).member (skew δ r) ^ k) rank (fill.fillsRow (by positivity) (by nlinarith))
    (by simp [Sample.member]) le_rfl (by nlinarith) half.le).mono (by gcongr <;> linarith) (by linarith)

end RankTwoForms.Points
