import Gln.GaussianModel.SteinbergRankThree.Congruence.AlgebraicClasses
import Gln.GaussianModel.SteinbergRankThree.Congruence.LaminationModel
import Gln.GaussianModel.SteinbergRankThree.Congruence.NormTwist
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Main
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.EigenformToSteinbergForm

namespace SteinbergRankThree
open Join Isogeny

variable [Datum]

theorem SteinbergForm.congruence (f : SteinbergForm) : Full.Congruence f.α := by
  obtain ⟨_⟩ := Tate.nonempty
  obtain ⟨O, ⟨isogeny⟩⟩ := Isogeny.exists_origin
  obtain ⟨Θ, e, o⟩ := Constants.Small.exists_theta O.codes.Θ (Classical.arbitrary _)
  obtain ⟨X⟩ := nonempty_start (O := { O with codes := { O.codes with Θ, primes_eq := e.trans O.codes.primes_eq } }) fun t => ⟨_, Set.finite_singleton _, o t⟩
  obtain ⟨_, standard⟩ := (Isogeny.Over.nonempty_ground X.𝔊 isogeny).some.exists_standard fun _ => divisible_groundConstants
  obtain ⟨𝓜, fibred, ⟨laminated⟩⟩ := X.exists_model
  exact (𝓜.descended X.flat X.strong X.lifts laminated standard f).elim (X.congruence fibred)

theorem Statement.Eigenform.congruence (f : Eigenform E D) (h : f.Steinberg lam) : Full.Congruence f.α :=
  have ⟨F, t, e⟩ := f.exists_form h
  funext₂ e ▸ F.congruence.twist t

end SteinbergRankThree
