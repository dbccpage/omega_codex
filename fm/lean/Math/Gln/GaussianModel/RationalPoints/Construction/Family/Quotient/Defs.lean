import Gln.GaussianModel.RationalPoints.Construction.Family.Degree

noncomputable section
namespace GaussianFoundations.Points.Construction.Fam
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι β J : Type} [Finite ι] [Finite β] [Finite J] {L : Lin} [Module k L.M] [Linear k L]
  [Ranked L] [Complete L] (t : J → ℤ) (w : β → M k → k) (S : Finset (M k)) (Y Y' : (Fam (J → M k) L).Sub ι)

abbrev cut : (Fam (J → M k) L).Sub (β × ι) := Curve.cut w S fun u => shift t u Y

protected def h0 (e : ℤ) : ℝ := sSup {r | ∃ (β : Type) (_ : Finite β) (w : β → M k → k) (S : Finset (M k)),
  IsBasis w (e + S.card) ∧ r = rk (Γ t w Y' ⊓ cut t w S Y) - rk (Γ t w Y)}

end GaussianFoundations.Points.Construction.Fam
