import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.PlacesDefs
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.BrauerNesbitt

noncomputable section

open NumberField IsDedekindDomain Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

theorem HasWeight.isDeRham {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ r w : ℕ} [Fact ℓ.Prime] {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)}
    (h : HasWeight ρ w) (eleven : ArithmeticRepresentationsAreDeRham) (cont : Continuous ρ)
    (ss : ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W, (ρ g).val *ᵥ v ∈ W) →
      ∃ W' : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ g, ∀ v ∈ W', (ρ g).val *ᵥ v ∈ W') ∧ IsCompl W W') :
    ∃ ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k, FontaineMazurTheory.IsDeRham (ρ.comp ι.autCongr.symm.toMonoidHom) := by
  have : IsAlgClosure k CharactersWithLocalConditions.Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  let ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k := IsAlgClosure.equiv k _ _
  obtain ⟨P, hP⟩ := (h.autCongr ι).choice
  have fin := Filter.eventually_cofinite.1 hP
  have good (𝔭) (out : 𝔭 ∉ fin.toFinset) := not_not.1 (mt fin.mem_toFinset.2 out)
  refine ⟨ι, eleven k ℚ ℓ (algebraMap ℚ _) w r _ fin.toFinset (fun 𝔭 => (P 𝔭).map (Int.castRingHom ℚ))
    (cont.comp (continuous_autCongr_symm ι)) (fun 𝔭 out 𝔓 max lies => ⟨((good 𝔭 out).2 𝔓 max lies).1, fun σ hσ => ?_⟩)
    (fun 𝔭 _ n => ?_) (fun 𝔭 out e α root => (good 𝔭 out).1 α ?_) fun W hW => ?_⟩
  · rw [((good 𝔭 out).2 𝔓 max lies).2 σ hσ, Polynomial.map_map]
    exact congrArg (Polynomial.map · (P 𝔭)) (RingHom.ext_int _ _)
  · rw [Polynomial.coeff_map]
    exact isIntegral_algebraMap (R := ℤ)
  · rwa [Polynomial.map_map, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ)] at root
  · obtain ⟨W', stable, compl⟩ := ss W fun g => by
      have := hW (ι.autCongr g)
      rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
    exact ⟨W', fun σ => stable _, compl⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
