import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.PlacesDefs
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.BrauerNesbitt

noncomputable section

open NumberField

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ r w : ℕ} [Fact ℓ.Prime] {ρ ρ' : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem HasWeight.isDeRham_of_isSemisimplification (eleven : ArithmeticRepresentationsAreDeRham) (h : HasWeight ρ w) (ss : IsSemisimplification ρ ρ')
    (ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) : FontaineMazurTheory.IsDeRham (ρ'.comp ι.autCongr.symm.toMonoidHom) := by
  have weight := (h.of_isSemisimplification ss).autCongr ι
  have finite := Filter.eventually_cofinite.1 weight
  choose! P roots good using fun 𝔭 (out : 𝔭 ∉ finite.toFinset) => not_not.1 (mt finite.mem_toFinset.2 out)
  refine eleven k ℚ ℓ (algebraMap ℚ _) w r _ finite.toFinset (fun 𝔭 => (P 𝔭).map (Int.castRingHom ℚ))
    (ss.1.comp (continuous_autCongr_symm ι)) (fun 𝔭 out 𝔓 max lies => ?_) (fun 𝔭 _ n => ?_) (fun 𝔭 out e α root => ?_) fun W stable => ?_
  · obtain ⟨unr, frob⟩ := good 𝔭 out 𝔓 max lies
    refine ⟨unr, fun σ hσ => (frob σ hσ).trans ?_⟩
    rw [Polynomial.map_map]
    exact congrArg (P 𝔭).map (RingHom.ext_int _ _)
  · rw [Polynomial.coeff_map]
    exact isIntegral_algebraMap
  · refine roots 𝔭 out α ?_
    rwa [Polynomial.map_map, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ)] at root
  · obtain ⟨W', stable', compl⟩ := ss.2.2 W fun g v hv => by
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using stable (ι.autCongr g) v hv
    exact ⟨W', fun σ => stable' _, compl⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
