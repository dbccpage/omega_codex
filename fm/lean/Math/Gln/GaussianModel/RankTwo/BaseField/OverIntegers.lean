import Gln.GaussianModel.RankTwo.BaseField.Defs
import Gln.GaussianModel.RankTwo.BaseField.RayClass.ClassField

noncomputable section
namespace RankTwoForms
open GaussianFoundations Filter
variable {L : Lin} [World L] [Sheaves L] [Places L]

@[simps] def RayPrime.degOne (p : RayPrime) : Ideles.DegOne Fld := ⟨p.ideal, (congrArg Nat.Prime p.absNorm_ideal).mpr p.2⟩

@[simp] theorem RayPrime.pnorm_ideal (p : RayPrime) : Ideles.pnorm p.ideal = p.1 := p.absNorm_ideal

structure Integers.Theta.Over (Θ : Theta L) where
  old : GaussianFoundations.Integers.Theta L
  auxiliary_comparison : old.field ≤ Θ.field
  div : Ideles.Place Fld → L.Div
  div_eq (p) : Θ.primes.div p = (fldDeg : ℝ) • div p.ideal
  Z : Flow
  N : GaussianFoundations.Integers.Cover old Z
  le : Θ.field ≤ N.field
  part : RayClassTheory.Part div N
  posn : part.S → Posn
  continuous_toLogPosition : Continuous posn
  position_surjective : Function.Surjective posn
  toLogPosition_fst (u) : (posn u).1 = Z.pos u
  act_theta (u : part.S) (t) : N.act u (Θ.A t) = Θ.A (t + posn u)
  mem_of_fix {u} : (∀ t, N.act u (Θ.A t) = Θ.A t) → u ∈ part.S
  position_frobenius : ∀ᶠ p : RayPrime in cofinite, posn (part.Fr p.degOne) = p.frob
  hecke (ψ : AddChar Posn Circle) : Continuous ψ → ∃ χ : Ideles.Class Fld →ₜ* Circle, ∀ p : RayPrime, χ (Ideles.primeClass p.ideal) = ψ p.frob
  classField : RayClassTheory.HasClassField old div (Fintype.card RayClass) fun 𝔭 => ∀ p : RayPrime, p.ideal = 𝔭 → p.frob.2.2 = 0

end RankTwoForms
