import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

open MeasureTheory

namespace FontaineMazurTheory.Character

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]

structure IsBlock (μ : Measure K) (S : Subgroup K) (r : ℕ) (f : K → ℂ) : Prop where
  isOpen : IsOpen (S : Set K)
  pos : 0 < r
  continuous : Continuous f
  zero : ∀ k ∉ S, f k = 0
  conj : ∀ x ∈ S, ∀ k, f (x⁻¹ * k * x) = f k
  one : f 1 = r
  finite : FiniteDimensional ℂ (translates f)
  finrank_le : Module.finrank ℂ (translates f) ≤ S.index * r ^ 2
  norm_eq : S.index * ∫ k, ‖f k‖ ^ 2 ∂μ = 1

end FontaineMazurTheory.Character
