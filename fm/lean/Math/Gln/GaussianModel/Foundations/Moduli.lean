import Gln.GaussianModel.Foundations.Moduli.ProperCover.Main

namespace GaussianFoundations.Third
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] (c : Moduli.SmoothCurve L) (c' : Moduli.SmoothCurve L')

theorem moduli_theorem4 : Moduli.CurveModuliProperties c := c.theorem4

theorem moduli_theorem5 : Moduli.CurveModuliStructure c := c.theorem5

theorem moduli_theorem6 : Moduli.NotApproximableByMatrices c := Moduli.theorem6 c

theorem moduli_theorem7 : Moduli.CurveModuliLaws c := c.theorem7

theorem moduli_oneCurve : Moduli.OneCurve c c' := Moduli.oneCurve c c'

include c in
theorem moduli_riemann : RiemannHypothesis := c.riemann

theorem moduli_theorem92 : Moduli.CurvesEmbedWithCommonTangent c c' := c.theorem92 c'

theorem moduli_corollary93 : Moduli.ConstantsIsomorphismExtends := Moduli.corollary93

theorem moduli_corollary94 : Moduli.ModuliFieldGeneratesIntegerField c ∧ Moduli.LiesInLarge c := ⟨c.corollary94, c.liesInLarge⟩

theorem moduli_example : Statement.LargeThetaModelExists ∧ Moduli.IntegersAreSmooth ∧ Moduli.ProperCover :=
  ⟨Main.theorems234.1, Moduli.integersAreSmooth, Moduli.properCover⟩

end GaussianFoundations.Third
