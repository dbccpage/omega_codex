import Gln.Reciprocity.FontaineMazur.Primes.Main
import Gln.Reciprocity.FontaineMazur.Primes.AbsoluteFrobenius

open Filter Topology

namespace FontaineMazurTheory.Primes

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {φ : ℕ → Gal(Ω/ℚ)}

theorem exists_hasDensity_conj_mem (hφ : ∀ p, p.Prime → IsFrobenius p (φ p)) {σ : Gal(Ω/ℚ)}
    {U : Set Gal(Ω/ℚ)} (hU : U ∈ 𝓝 σ) :
    ∃ a δ, HasDensity a δ (1 / 20) ∧ ∀ p, 0 < a p → p.Prime ∧ ∃ τ, τ * φ p * τ⁻¹ ∈ U := by
  rw [← map_mul_left_nhds_one, mem_map] at hU
  obtain ⟨E, sub⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).1 hU
  obtain ⟨F, _, _, _, _, ker⟩ : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsGalois ℚ F)
      (_ : Algebra F Ω), (AlgEquiv.restrictNormalHom F).ker = E.fixingSubgroup :=
    ⟨E, inferInstance, .of_module_finite ℚ _, E.isGalois, inferInstance, E.restrictNormalHom_ker⟩
  refine ⟨_, _, (hasDensity_law F (AlgEquiv.restrictNormalHom F σ)).outside (ramified F), fun p pos => ?_⟩
  have good : p ∉ ramified F := fun bad => by simp [outside, bad] at pos
  rw [outside, if_neg good] at pos
  have hp := prime_of_law_ne_zero pos.ne'
  obtain ⟨τ, eq⟩ := (hφ p hp).exists_conj_eq good pos
  exact ⟨hp, τ, by simpa using sub (ker.le ((MonoidHom.eq_iff _).1 eq))⟩

theorem dense_conj_frobenius (hφ : ∀ p, p.Prime → IsFrobenius p (φ p)) (bad : Finset ℕ) :
    Dense {σ : Gal(Ω/ℚ) | ∃ p τ, p.Prime ∧ p ∉ bad ∧ σ = τ * φ p * τ⁻¹} := by
  refine fun σ => mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨a, δ, density, mem⟩ := exists_hasDensity_conj_mem hφ hU
  obtain ⟨p, ⟨hp, pos⟩, good⟩ := (density.frequently.and_eventually
    (Nat.cofinite_eq_atTop ▸ bad.eventually_cofinite_notMem)).exists
  obtain ⟨-, τ, mem⟩ := mem p pos
  exact ⟨_, mem, p, τ, hp, good, rfl⟩

end FontaineMazurTheory.Primes
