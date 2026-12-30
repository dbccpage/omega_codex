import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GaloisConjugacy
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace WeightedShifting.ComplexConjugationCM
variable {L : Fld} [NumberField L] [IsCMField L] {c : G}

theorem isComplexConj_apply (hc : AutomorphicRepresentationsGL.IsCx c) (x : L) :
    c (x : Qb) = ((NumberField.IsCMField.complexConj (↥L) x : L) : Qb) := by
  obtain ⟨j, hj⟩ := hc
  apply j.injective
  rw [hj]
  have := NumberField.IsCMField.complexEmbedding_complexConj (↥L) (j.comp (algebraMap L Qb)) x
  simp only [RingHom.coe_comp, Function.comp_apply, IntermediateField.algebraMap_apply] at this
  exact this.symm

theorem isComplexConj_mul_self (hc : AutomorphicRepresentationsGL.IsCx c) : c * c = 1 := by
  obtain ⟨j, hj⟩ := hc
  exact AlgEquiv.ext fun x => j.injective (by simp [hj])

theorem isComplexConj_inv (hc : AutomorphicRepresentationsGL.IsCx c) : c⁻¹ = c := (inv_eq_of_mul_eq_one_right (isComplexConj_mul_self hc))

theorem isComplexConj_apply_apply (hc : AutomorphicRepresentationsGL.IsCx c) (z : Qb) : c (c z) = z := by
  rw [← AlgEquiv.mul_apply, isComplexConj_mul_self hc]; rfl

theorem isComplexConj_apply_mem (hc : AutomorphicRepresentationsGL.IsCx c) {x : Qb} (hx : x ∈ (L : IntermediateField ℚ Qb)) : c x ∈ L := by
  have := isComplexConj_apply (L := L) hc ⟨x, hx⟩
  rw [this]; exact Subtype.prop _

theorem conj_mem (hc : AutomorphicRepresentationsGL.IsCx c) {g : G} (hg : g ∈ Gal L) : c * g * c ∈ Gal L := by
  refine mem_Gal.2 fun x hx => ?_
  simp only [AlgEquiv.mul_apply]
  rw [mem_Gal.1 hg _ (isComplexConj_apply_mem hc hx), isComplexConj_apply_apply hc]

end WeightedShifting.ComplexConjugationCM
end
end
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace WeightedShifting.FrobeniusConjugation
open WeightedShifting.ComplexConjugationCM
variable {L : Fld} [NumberField L] [IsCMField L] {c : G}

abbrev ringOfIntegersConjEquiv (L : Fld) [NumberField L] [IsCMField L] : 𝓞 L ≃+* 𝓞 L :=
  (IsCMField.ringOfIntegersComplexConj (↥L)).toRingEquiv

theorem smul_alg (hc : AutomorphicRepresentationsGL.IsCx c) (a : 𝓞 L) :
    c • algebraMap (𝓞 L) Zb a = algebraMap (𝓞 L) Zb (ringOfIntegersConjEquiv L a) := by
  apply RingOfIntegers.ext
  have e : ∀ b : 𝓞 L, ((algebraMap (𝓞 L) Zb b : Zb) : Qb) = (((b : L)) : Qb) := fun b => rfl
  show c ((algebraMap (𝓞 L) Zb a : Zb) : Qb) = _
  rw [e, e, isComplexConj_apply hc]
  rfl

theorem under_complexConj_smul₂ (hc : AutomorphicRepresentationsGL.IsCx c) (P : Ideal Zb) :
    (c • P).under (𝓞 L) = (P.under (𝓞 L)).comap (ringOfIntegersConjEquiv L).toRingHom := by
  ext a
  simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, isComplexConj_inv hc, smul_alg hc]
  rfl

theorem liesOver_complexConj_smul (hc : AutomorphicRepresentationsGL.IsCx c) {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} (h : TameTaylorWilesSystems.Ov w P) :
    TameTaylorWilesSystems.Ov (AutomorphyLiftingStatement.conjPlace L w) (c • P) := by
  refine ⟨AutomorphicRepresentationsGL.max_smul c h.1, ?_⟩
  rw [under_complexConj_smul₂ hc, h.2]
  rfl

theorem card_quotient_under_complexConj_smul (hc : AutomorphicRepresentationsGL.IsCx c) (P : Ideal Zb) :
    Nat.card (𝓞 L ⧸ (c • P).under (𝓞 L)) = Nat.card (𝓞 L ⧸ P.under (𝓞 L)) := by
  rw [under_complexConj_smul₂ hc]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (ringOfIntegersConjEquiv L)
    (Ideal.map_comap_of_surjective (ringOfIntegersConjEquiv L) (ringOfIntegersConjEquiv L).surjective _).symm).toEquiv

theorem conj_mem_inertia_smul (hc : AutomorphicRepresentationsGL.IsCx c) {P : Ideal Zb} {g : G} (hg : g ∈ Ine P) : c * g * c ∈ Ine (c • P) := by
  show ∀ x : Zb, (c * g * c) • x - x ∈ c • P
  intro x
  have h := Ideal.smul_mem_pointwise_smul c _ P ((hg : ∀ y : Zb, g • y - y ∈ P) (c • x))
  have e : c • (g • (c • x) - c • x) = (c * g * c) • x - x := by
    simp only [smul_sub, smul_smul, mul_assoc, isComplexConj_mul_self hc, one_smul]
  rwa [e] at h

theorem isFrobenius_complexConj_conj (hc : AutomorphicRepresentationsGL.IsCx c) {P : Ideal Zb} {φ : G} (h : IsFrob L P φ) : IsFrob L (c • P) (c * φ * c) := by
  refine ⟨conj_mem hc h.1, fun x => ?_⟩
  rw [card_quotient_under_complexConj_smul hc P]
  have h1 := Ideal.smul_mem_pointwise_smul c _ P (h.2 (c • x))
  have e : c • (φ • (c • x) - (c • x) ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L))) =
      (c * φ * c) • x - x ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) := by
    simp only [smul_sub, smul_pow', smul_smul, mul_assoc, isComplexConj_mul_self hc, one_smul]
  rwa [e] at h1

omit [IsCMField ↥L] in
theorem frob_rel {m : ℕ} {A : Type} [CommRing A] {r : Rep m A} (hom : IsHom (Gal L) r) {w : TameTaylorWilesSystems.Pl L}
    {P P' : Ideal Zb} {φ φ' : G} (o : TameTaylorWilesSystems.Ov w P) (o' : TameTaylorWilesSystems.Ov w P') (hu : Unram L P' r) (f : IsFrob L P φ)
    (f' : IsFrob L P' φ') : ∃ s ∈ Gal L, r φ' = r s * r φ * r s⁻¹ := by
  obtain ⟨s, hs, rfl⟩ := (TameTaylorWilesSystems.TaylorWilesLevels.galConj L).1 w P P' o o'
  have f₂ : IsFrob L (s • P) (s * φ * s⁻¹) := by simpa using ClassFieldsTheory.A.frob_conj f (inv_mem hs)
  have hx := ((TameTaylorWilesSystems.TaylorWilesLevels.galConj L).2 _ _ _ o'.1 f₂ f').2
  set x := (s * φ * s⁻¹)⁻¹ * φ' with hxd
  have hF : x ∈ Gal L := mul_mem (inv_mem f₂.1) f'.1
  have e : φ' = s * φ * s⁻¹ * x := by rw [hxd]; group
  have hi : r x = 1 := hu _ (Subgroup.mem_inf.2 ⟨hx, hF⟩)
  refine ⟨s, hs, ?_⟩
  rw [e, hom _ (mul_mem (mul_mem hs f.1) (inv_mem hs)) _ hF, hi, mul_one,
    hom _ (mul_mem hs f.1) _ (inv_mem hs), hom _ hs _ f.1]

end WeightedShifting.FrobeniusConjugation
end
end
