import Gln.GaussianModel.Foundations.Ideles.Volume
import Mathlib.Algebra.Central.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Padics.ProperSpace

namespace SteinbergRankThree

open NumberField GaussianFoundations.Ideles

class Datum where
  E : Type
  [field : Field E]
  [numberField : NumberField E]
  [totallyReal : IsTotallyReal E]
  [galois : IsGalois ℚ E]
  D : Type
  [divisionRing : DivisionRing D]
  [algebra : Algebra E D]
  [central : Algebra.IsCentral E D]
  finrank_D : Module.finrank E D = 9
  ℓ : ℕ
  [prime : Fact ℓ.Prime]
  lam : Place E
  embL : E →+* ℚ_[ℓ]
  norm_embL (a : E) : ‖embL a‖ = ‖algebraMap E (lam.adicCompletion E) a‖
  matL : D →+* Matrix (Fin 3) (Fin 3) ℚ_[ℓ]
  matL_algebraMap (a : E) : matL (algebraMap E D a) = algebraMap ℚ_[ℓ] _ (embL a)

export Datum (E D finrank_D ℓ lam embL norm_embL matL matL_algebraMap)

attribute [instance_reducible, instance] Datum.field Datum.divisionRing Datum.algebra
attribute [instance] Datum.numberField Datum.totallyReal Datum.galois Datum.central Datum.prime
attribute [simp] matL_algebraMap

variable [Datum]

instance : FiniteDimensional E D := Module.finite_of_finrank_pos (by simp [finrank_D])
instance : CharZero D := charZero_of_injective_algebraMap (algebraMap E D).injective
instance : Countable E := GaussianFoundations.Ideles.countable E
instance : Countable D := (Module.finBasis E D).equivFun.injective.countable

theorem matL_smul (a : E) (x : D) : matL (a • x) = embL a • matL x := by simp [Algebra.smul_def]

end SteinbergRankThree
