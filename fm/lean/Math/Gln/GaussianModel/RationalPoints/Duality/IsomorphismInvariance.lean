import Gln.GaussianModel.RationalPoints.Duality.CompactOperators

namespace GaussianFoundations.Points.UnitaryFlowRepresentation
open Zeros
open scoped InnerProductSpace
variable {Z : Flow} {H H' X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {R : UnitaryFlowRepresentation Z H} {R' : UnitaryFlowRepresentation Z H'} {S : Spectrum Z} (f : H →ₗᵢ[ℂ] H') (comm : ∀ z v, R'.U z (f v) = f (R.U z v))
include comm

theorem Hodge.map [CompleteSpace H] [CompleteSpace H'] {cls : X → H} {Ω} (h : R.Hodge S cls Ω) : R'.Hodge S (fun P => f (cls P)) Ω := by
  refine ⟨fun P Q B _ m p => ?_, h.swap, h.symm, fun z P P' Q Q' => ?_, h.mul⟩
  · simpa only [op_inner _ (flowTestFunctions.isBdd m), comm, f.inner_map_map] using h.nonneg P Q B m p
  obtain ⟨T, T', a, b, c⟩ := h.translate z P P' Q Q'
  exact ⟨T, T', by rw [a, comm]; exact f.1.map_smul_of_tower .., by rw [b, comm]; exact f.1.map_smul_of_tower .., c⟩

theorem Attains.map {σ t} (h : R.Attains S σ t) : R'.Attains S σ t :=
  let ⟨e, n, v, p, ne, m, le, i, eq⟩ := h
  ⟨e, n, f ∘ v, p, ne, m, le, i.map_injOn f.1 f.injective.injOn, by simpa only [Function.comp, comm, f.inner_map_map]⟩

end GaussianFoundations.Points.UnitaryFlowRepresentation
