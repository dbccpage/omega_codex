import Gln.Reciprocity.FontaineMazur.Automorphy.LocalGlobalCompatibility.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.LocalGlobalCompatibility.AlmostAllPrimes
import Gln.Reciprocity.FontaineMazur.Local.Parameters.TateTwist

open FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory

theorem geometricRepresentationsMatchEverywhere_of (arithmetic : GeometricRepresentationsAreArithmetic)
    (automorphic : PureRepresentationsAreAutomorphic ℚ RamanujanSelberg.Form.IsTemperedAtAlmostAllPlaces) (away : MatchAwayFromEll) (atEll : MatchAtEll)
    (weights : MatchOfWeights) : GeometricRepresentationsMatchEverywhere := by
  intro 𝔔 𝒮 h ℓ _ σ r ρ cont pos irr fin deRham
  obtain ⟨m, w, ρ', eq, deRham, ar⟩ := exists_arithmetic_twist arithmetic cont pos irr fin deRham
  obtain ⟨f, tempered, almost⟩ := automorphic.exists_form σ 𝔔 ar
  have all (σ : PadicAlgCl ℓ →+* ℂ) := automorphic.matchesAll σ h
  refine ⟨m, w, ρ', f, eq, h.exists_isOf f tempered, fun P mem k => ?_⟩
  obtain ⟨finite, real⟩ := @away (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instIsAlgClosure ℚ) 𝔔 𝒮 ℓ _ σ h.1 (all σ) r w ρ' ar P mem (almost P k)
  exact ⟨finite, atEll 𝔔 𝒮 ℓ σ h.1 (all σ) r w ρ' ar deRham P mem (almost P k), real,
    weights 𝔔 𝒮 ℓ h.1 all σ r w ρ' ar deRham P mem (almost P k)⟩

end FontaineMazurTheory
