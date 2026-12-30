import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Defs

noncomputable section
namespace RankTwoForms.Tests
open GaussianFoundations Lin.Sub

variable {F : Lin} [Ranked F] {ι : Type} [Finite ι] (t : Tests F) (θ : ℝ) (X Y : F.Sub ι)

protected def exc : ℝ := t θ (.fst + .snd : Mat (ι ⊕ ι) ι) (X.prod Y) - rk Y

protected def dist : ℝ := t.exc θ X Y + t.exc θ Y X

protected theorem dist_comm : t.dist θ X Y = t.dist θ Y X := add_comm _ _

@[simp] theorem testExcess_comp (φ : ℝ → ℝ) : Tests.exc (fun s => t (φ s)) θ X Y = t.exc (φ θ) X Y := rfl

@[simp] theorem dist_comp (φ : ℝ → ℝ) : Tests.dist (fun s => t (φ s)) θ X Y = t.dist (φ θ) X Y := rfl

end RankTwoForms.Tests
