import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.Defs

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {η : ℝ}

theorem Kit.Data.Frame.of_withError {𝒦 : Kit.Data K P} {N} (h : (𝒦.withError η).Frame N) : 𝒦.Frame N := ⟨h.1, h.2⟩

theorem Kit.Data.Twisted.of_withError {𝒦 : Kit.Data K P} {ν C B S Γ} (h : (𝒦.withError η).Twisted ν C B S Γ) : 𝒦.Twisted ν C B S Γ := { h with }

def Kit.withError (𝒦 : Kit K P) (l : 𝒦.η ≤ η) : Kit K P :=
  have up {a b : ℝ} (h : a ≤ b + 𝒦.η) : a ≤ b + η := by linarith
  { toData := 𝒦.toData.withError η
    toStock := { 𝒦.toStock with η_pos := 𝒦.η_pos.trans_le l }
    rel_on f := 𝒦.rel_on f.of_withError
    share_rel f := (𝒦.share_rel f.of_withError).trans l
    balanced f o x := up (𝒦.balanced f.of_withError o x)
    le_dim f o := up (𝒦.le_dim f.of_withError o)
    cut n p g d e f o x s := (𝒦.cut n p g d e f.of_withError o x s).imp fun _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, up d, up e⟩
    share_rel' f := (𝒦.share_rel' f.of_withError).trans l
    jet_lies f := 𝒦.jet_lies f.of_withError
    jet_mem f := 𝒦.jet_mem f.of_withError
    share_jet f o d := (𝒦.share_jet f.of_withError o d).trans l
    gauss_le f o d x := up (𝒦.gauss_le f.of_withError o d x)
    gauss_source f := 𝒦.gauss_source f.of_withError
    matching n p g d e f o k x s := up (𝒦.matching n p g d e f.of_withError o k x s)
    cut' n p g d e f o k x s := (𝒦.cut' n p g d e f.of_withError o k x s).imp fun _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, up d, e⟩
    maximum f t o x := up (𝒦.maximum f.of_withError t o x)
    jet_generates f o d x := up (𝒦.jet_generates f.of_withError o d x)
    glue f o d := (𝒦.glue f.of_withError o d).imp fun _ ⟨a, b⟩ => ⟨fun i => ⟨(a i).1, (a i).2.trans l⟩, b.trans l⟩
    exists_separator o s := by
      obtain ⟨D, E, p, d, g, c, e, a, b, δ, i, o, r, h⟩ := 𝒦.exists_separator o s
      exact ⟨D, E, p, d, g, c, fun i => let ⟨a, b, c, d⟩ := e i; ⟨a, b, c, d.trans l⟩, a.trans l, up b, δ, i, o, r, up h⟩ }

@[simp] theorem Kit.toData_withError (𝒦 : Kit K P) (l : 𝒦.η ≤ η) : (𝒦.withError l).toData = 𝒦.toData.withError η := rfl

end RankTwoForms.Lift
