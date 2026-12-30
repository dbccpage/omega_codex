import Gln.GaussianModel.RankTwo.Descent.FarNearClasses
import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.Main
import Gln.GaussianModel.RankTwo.Descent.Pairing.Main
import Gln.GaussianModel.RankTwo.Descent.Pairing.Volume

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Surf MeasureTheory
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {F : Coeff S} {v : ℝ}

theorem exists_pairs {s : ℝ × ℝ} (s0 : 0 < s.1 ∧ 0 < s.2) : ∃ z C, Pairs S s z C := by
  obtain ⟨z, l, C, h⟩ := exists_pairing s0
  refine ⟨z, max C 1, by constructor <;> linarith [s0.1, s0.2], fun B Y M X g θ U ν x y _ p d u n => ?_⟩
  have e : twisted s z ν = ν - (2⁻¹ : ℝ) • nearSum s + (fun _ => z, 0) :=
    Prod.ext (funext fun i => by fin_cases i <;> simp [twisted, -Matrix.add_cons, -Matrix.sub_cons] <;> ring) (by simp [twisted])
  refine le_trans ?_ (e ▸ h x p d y.measurable y.bdd y.mean u n)
  have : 0 ≤ ∫ Λ, g Λ ^ 2 := by positivity
  nlinarith [le_max_left C 1, le_max_right C 1, sq_nonneg θ]

theorem DegreeOneModuleWithFarModel.Bounds.le_dot {W : DegreeOneModuleWithFarModel F v} {α} (b : W.Bounds α) : 2 * v ≤ dot α α := by
  obtain ⟨-, n, X, m, l⟩ := b
  obtain ⟨μ, ν, h, μ0, ν0, e⟩ := W.flat
  have a := e.trans (Presented.IsModel.le_vol m h μ0 ν0)
  have c := (inter_le_dot_proj _).trans (l.dot (nef_proj (.cls X)))
  have d := l.dot (W.far.ground.change.nef n)
  rw [IsChange.dot_cl, dot_comm] at d
  norm_num [Varieties.vol, sq] at a
  linarith

def classes (h : HasDiagonals S) : Classes S := .of (Image.hasImages h) (fun B => exists_pairs B.sides_pos) fun _ _ W =>
  let ⟨X, α, m, n, d, l⟩ := W.exists_model h
  ⟨α, ⟨d, n, X, m, l⟩, DegreeOneModuleWithFarModel.Bounds.le_dot ⟨d, n, X, m, l⟩⟩

end RankTwoForms.Descent
