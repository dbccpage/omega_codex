import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Conjugacy
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Twists

noncomputable section

open Filter PeriodRingTheory Topology FontaineMazurTheory FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Traces.Galois

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

variable (F) in
theorem range_inclusion : (inclusion CharactersWithLocalConditions.Qb F).range = CharactersWithLocalConditions.Gal F :=
  Subgroup.ext fun g => ⟨fun ⟨h, e⟩ => e ▸ h.commutes, fun h => mem_range_inclusion h⟩

variable (R) in
theorem matrixOf_apply (g : Gal(CharactersWithLocalConditions.Qb/F)) : matrixOf R (inclusion CharactersWithLocalConditions.Qb F g) = (R g).val :=
  (AlgEquiv.restrictScalars_injective ℚ).extend_apply _ _ g

variable (R) in
theorem isExtended_matrixOf : Above.IsExtended (CharactersWithLocalConditions.Gal F) (matrixOf R) := by
  rw [← range_inclusion]
  refine ⟨fun _ no => Function.extend_apply' _ _ _ no, (matrixOf_apply R 1).trans (by simp), ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← map_mul, matrixOf_apply, matrixOf_apply, matrixOf_apply, map_mul, Units.val_mul]

variable (F e) in
theorem eventually_mem : ∀ᶠ g in 𝓝 1, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal F :=
  (F.fixingSubgroup_isOpen.preimage (continuous_restrict e)).mem_nhds ((CharactersWithLocalConditions.Gal F).comap (Periods.restrict e)).one_mem

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
