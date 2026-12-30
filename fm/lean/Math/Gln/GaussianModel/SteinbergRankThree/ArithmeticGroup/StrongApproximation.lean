import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Approximation.StrongApproximation

namespace SteinbergRankThree

open NumberField Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

variable [Datum]

theorem Γ.denseRange_toG : DenseRange toG :=
  (Prod.fst_surjective.denseRange.comp lamFactor.denseRange continuous_fst).mono <| by rintro _ ⟨p, rfl⟩; exact ⟨p.1, (mul_one _).symm⟩

theorem Γ.denseRange_toSL : DenseRange toSL := denseRange_of_mat denseRange_matL fun _ => rfl

theorem Γ.exists_compact_G {V : Set SL(3, ℚ_[ℓ])} (h : V ∈ 𝓝 1) : ∃ C : Set G, IsCompact C ∧ ∀ g s, ∃ γ, toG γ * g ∈ C ∧ toSL γ * s ∈ V :=
  have ⟨_, _, k, k', co⟩ := Γ.cocompact
  exists_compact_of_denseRange denseRange_toSL k k' co h

theorem Γ.exists_compact_SL {V : Set G} (h : V ∈ 𝓝 1) : ∃ C : Set SL(3, ℚ_[ℓ]), IsCompact C ∧ ∀ g s, ∃ γ, toG γ * g ∈ V ∧ toSL γ * s ∈ C := by
  obtain ⟨_, _, k, k', co⟩ := Γ.cocompact
  obtain ⟨C, k, co⟩ := exists_compact_of_denseRange (f := toSL) denseRange_toG k' k (fun s g => (co g s).imp fun _ => .symm) h
  exact ⟨C, k, fun g s => (co s g).imp fun _ => .symm⟩

theorem Split.denseRange {K : Type} [NontriviallyNormedField K] (s : Split K) :
    DenseRange fun p : Γ × SL(3, K) => (Γ.toG p.1 * s.sl p.2, Γ.toSL p.1) := by
  simpa [directFactor] using s.directFactor.denseRange

end SteinbergRankThree
