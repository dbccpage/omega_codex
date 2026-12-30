import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingDefs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.FiniteSubgroups
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.KernelAndImage
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.FrobeniusEndomorphism
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.EndomorphismRing
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GraphsAndIsogenies
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms

theorem isogeny : StIsogeny := by
  intro k _ _ _ C A q ℓ hℓ hq hfin hsurj
  have hk : (ℓ : k) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have h1 : IsFinite (KernelAndImage.kerι q ≫ C.X.hom) :=
    finite_subgroup count k C ℓ _ _ hℓ hk ((subgroup_law k C).2 A q hq)
      (hfin.subset fun y (hy : _ ∧ _) => ⟨hy.2, (KernelAndImage.comp_eq_one_iff q y).2 hy.1⟩).to_subtype
  rw [KernelAndImage.kerι_comp_hom] at h1
  have h2 : IsFinite q.left := finite_hom k C A q hq h1
  obtain ⟨I, q', i, hq', hi, hs, hc, rfl⟩ := image k C A q hq
  have h3 : IsFinite (q'.left ≫ i.left) := h2
  have h4 : IsFinite q'.left := IsFinite.of_comp q'.left i.left
  obtain ⟨ψ, m, hψ, hm, -, hψq⟩ :=
    quasi_inverse (graph image injective_closed product lift_point) k C I q' hq' h4 hs
  obtain ⟨π, n, hπ, hn, hiπ⟩ := retraction_closed k A I i hi hc
  have h5 : π ≫ i = 𝟙 A.X ^ n := torsion_dense k A ℓ _ _ hℓ hk fun z hz => by
    obtain ⟨y, rfl⟩ := hsurj z hz
    rw [MonObj.comp_pow, Category.comp_id, Category.assoc, Category.assoc, ← Category.assoc i, hiπ, MonObj.pow_comp,
      Category.id_comp, MonObj.comp_pow, MonObj.comp_pow]
  refine ⟨π ≫ ψ, n * m, inferInstance, Nat.mul_pos hn hm, ?_⟩
  rw [Category.assoc, ← Category.assoc ψ, hψq, MonObj.pow_comp, Category.id_comp, MonObj.comp_pow, h5, pow_mul]

end AbelianMotives.ClassicalResults₂.Rosati
