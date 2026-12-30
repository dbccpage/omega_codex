import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {α ι κ : Type} [Finite ι] [Finite κ]

structure LenLe (ε : ℝ) (Y Z : K.Mod ι) : Prop where
  within : Y ≲ Z
  le : len Y Z ≤ ε

variable (K α ι) in
structure FinModule where
  lattice : K.Mod ι
  rel : α → K.Mod ι
  unit : ℝ

namespace FinModule
variable (T : Set Site) (ε : ℝ) (y : FinModule K α ι) (y' : FinModule K α κ)

structure Lies : Prop where
  lattice : ValuedField.Lies T y.lattice
  rel (i) : ValuedField.Lies T (y.rel i)

@[simps] def times (Z : K.Sub Unit) : FinModule K α ι := ⟨y.lattice ⊓ (sub Z).pow ι, y.rel, rk Z * y.unit⟩

structure Matches (Γ : K.Mod (ι ⊕ κ)) : Prop where
  le : Γ ≤ y.lattice.prod y'.lattice
  fst : LenLe ε y.lattice (Γ.map .fst)
  snd : LenLe ε y'.lattice (Γ.map .snd)
  image (i) : LenLe ε (Γ.relImage (y.rel i)) (y'.rel i)
  preimage (i) : LenLe ε (Γ.relPreimage (y'.rel i)) (y.rel i)

def Alike : Prop := ∃ (S : Set Site) (Z Z' : K.Sub Unit) (Γ : K.Mod (ι ⊕ κ)), T ⊆ S ∧ y.Lies S ∧ y'.Lies S ∧ On Sᶜ Z ∧ On Sᶜ Z' ∧
  ValuedField.Lies Tᶜ Γ ∧ 0 < rk Z * y.unit ∧ rk Z * y.unit = rk Z' * y'.unit ∧ Matches (ε * (rk Z * y.unit)) (y.times Z) (y'.times Z') Γ

@[simps] def presented (θ v : ℝ) (Φ : α → K.Sub (Unit ⊕ Unit)) : FinModule K α Unit :=
  ⟨ball 0, fun i => (sub (Φ i)).relImage (ball θ) ⊔ ball θ, v⁻¹⟩

end FinModule
end RankTwoForms.Heights
