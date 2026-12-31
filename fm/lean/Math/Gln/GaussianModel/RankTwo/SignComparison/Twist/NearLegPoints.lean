import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearLegRotation

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K}

variable (S f) in
abbrev legEmb (s : Leg) : SitedFieldEmbedding S.const.lin K := f.comp (Symmetry.act S (.ofLegs 1 s)).const

abbrev Sample.leg (Q : Sample S f) (s : Leg) : Sample S (legEmb S f s) := Q.twist (.act S (.ofLegs 1 s))

theorem of_mul_nearTurn (r t) : .of 1 r * nearTurn t = .ofLegs 1 (.exp (Real.log r, t)) := by
  ext : 1 <;> simp [funext_iff, nearTurn, Member.of, Leg.ext_iff]

theorem continuous_nearTurn : Continuous nearTurn :=
  continuous_induced_rng.2 (by simp only [Function.comp_def, nearTurn, Member.ofLegs]; fun_prop)

end RankTwoForms.Points
