import Gln.GaussianModel.RankTwo.BaseField.RayClass.Defs

namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Integers Filter NumberField Module
open GaussianFoundations.Ideles (Place DegOne)
variable {L : Lin} [World L] [Sheaves L] [Places L] {F : Type} [Field F] [NumberField F]

structure HasClassField (Θ : Integers.Theta L) (div : Place F → L.Div) (n : ℕ) (Q : Place F → Prop) : Prop where
  fields : HasNumberFields Θ
  always {L' : Lin} [World L'] [Sheaves L'] [Places L'] [HasCopies L'] (φ : Ext L L') : HasNumberFields (Θ.map φ.weak)
  code : Nonempty (IdeleCode div 1)
  out : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (div' : Place E → L.Div), finrank F E ≤ n ∧ Maass.Legs.Factors Θ.primes div' ∧
    Nonempty (IdeleCode div' 1) ∧ (∀ 𝔓, div' 𝔓 ≤ (finrank ℚ F : ℝ) • div (𝔓.under (𝓞 F))) ∧ ∀ᶠ 𝔓 : DegOne E in cofinite, Q (𝔓.1.under (𝓞 F))

end RayClassTheory
