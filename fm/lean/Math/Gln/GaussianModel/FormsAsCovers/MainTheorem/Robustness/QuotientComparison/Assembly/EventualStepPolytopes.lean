import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.HilbertExtrapolation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.PolytopeVolumeRatio
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TestHypotheses

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Main.Choices.Frame
open Filter Topology Summit.Near Summit.Near.Top
open Products.Steps (tick)
variable {G : Given} {C : Choices G} {Q H} (F : C.Frame Q H) {i q : ℕ} {h r : ℝ} {U : C.Top → ℝ}

theorem flat_step (e : (2 ^ i / q : ℝ) = h) (n) :
    (2 ^ i • F.frame.deg (tick .one q 1) n).1 = h • (Q 1 ∘ C.place 1 + (F.N n • C.farPoints 1 + F.N' n • (C.nearLine 1 ⊔ 0))) := by
  rw [← F.one, ← e, Products.Lat.Frame.deg, Finset.sum_eq_single_of_mem .one (Finset.mem_univ _) fun _ _ ne => by simp [ne], ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simp [Products.Lat.Frame.dir, div_eq_mul_inv]

theorem tendsto_near : Tendsto F.N' F.frame.𝒰 atTop :=
  tendsto_atTop_mono' _ ((F.between.1.eventually_le_const one_pos).mono fun n => (div_le_one (F.pos n).2.1).1) (tendsto_snd.comp (F.lim.mono_right curry_le_prod))

theorem plus_step (e : (2 ^ i / q : ℝ) = h) (k : IsPlus U ∧ IsPlus (Q 1 ∘ C.place 1 - r • U)) {n} {x y z : ℝ} (le : x ≤ h * r ∧ y ≤ h * F.N n ∧ z ≤ h * F.N' n) :
    IsPlus ((2 ^ i • F.frame.deg (tick .one q 1) n).1 - (x • U + y • C.farPoints 1 + z • (C.nearLine 1 ⊔ 0))) := by
  convert (((k.2.smul (show 0 ≤ h by rw [← e]; positivity)).add (k.1.smul (sub_nonneg.2 le.1))).add ((plus_far C 1).smul (sub_nonneg.2 le.2.1))).add
    ((isPlus_point (unit_near C 1)).smul (sub_nonneg.2 le.2.2)) using 1
  rw [F.flat_step e]; module

end FormsAsCovers.Summit.Main.Choices.Frame
