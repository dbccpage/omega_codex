import Gln.GaussianModel.RankTwo.BaseField.RayClass.Defs

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter
open GaussianFoundations.Ideles (Place DegOne)

variable {F : Type} [Field F] [NumberField F]

def CongruenceIn {L : Lin} [World L] [Sheaves L] [Places L] (Θ : Integers.Theta L) (div : Place F → L.Div) (α : Place F → Fin 3 → ℂ) : Prop :=
  ∃ (Z : Flow) (N : Cover Θ Z) (P : RayClassTheory.Part div N) (d : ℕ) (ρ : P.S →ₜ* Matrix.unitaryGroup (Fin d) ℂ), 0 < d ∧
    ∀ ε > 0, ∀ᶠ v : DegOne F in cofinite, ∀ z ∈ spectrum ℂ (ρ (P.Fr v)).1, ∃ i, ‖z - α v.1 i‖ < ε

def Congruence (α : Place F → Fin 3 → ℂ) : Prop :=
  ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (Θ : Integers.Theta L) (div : Place F → L.Div),
    RayClassTheory.HasNumberFields Θ ∧ (∀ n ≠ 0, Nonempty (RayClassTheory.IdeleCode div n)) ∧ CongruenceIn Θ div α

end SteinbergRankThree
