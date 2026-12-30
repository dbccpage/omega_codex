import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

theorem cone (hc : LCoords) : PuncturedConeMap := by
  intro W _ n x hx
  have h1 (i : Fin (n + 1)) : ∃ y : Spec (.of (Localization.Away (x i))) ⟶ PP ℤ n,
      IsCoords y (algebraMap W (Localization.Away (x i)) ∘ x) := by
    obtain ⟨y, -, hy⟩ := (hc ℤ (Localization.Away (x i)) n).2.2.1 (Int.castRingHom _) (algebraMap W _ ∘ x)
      ⟨i, IsLocalization.Away.algebraMap_isUnit (x i)⟩
    exact ⟨y, hy⟩
  choose y hy using h1
  have h2 (i j : Fin (n + 1)) :
      pullback.fst (sp (algebraMap W (Localization.Away (x i)))) (sp (algebraMap W (Localization.Away (x j)))) ≫ y i =
        pullback.snd _ _ ≫ y j := by
    rw [← cancel_epi (pullbackSpecIso W (Localization.Away (x i)) (Localization.Away (x j))).inv,
      pullbackSpecIso_inv_fst_assoc, pullbackSpecIso_inv_snd_assoc]
    refine ((hc ℤ _ n).2.2.2 _ _ _ _ ((hc ℤ _ n).2.1 _ _ _ _ (hy i)) ((hc ℤ _ n).2.1 _ _ _ _ (hy j))
      (specZIsTerminal.hom_ext _ _)).2 ⟨1, funext fun l => ?_⟩
    rw [Units.val_one, one_smul]
    exact RingHom.congr_fun Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (x l)
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of W) x hx).openCover
  refine ⟨𝒰.glueMorphisms y h2, fun S _ _ φ => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, IsUnit (φ (x i)) := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hx.ge (Submodule.mem_top (x := (1 : W))))
    have : IsUnit (∑ i, φ (a i) * φ (x i)) := by
      simp only [← map_mul, ← map_sum, ha, map_one, isUnit_one]
    obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum this
    exact ⟨i, (IsUnit.mul_iff.mp hi).2⟩
  obtain ⟨χ, rfl⟩ : ∃ χ : Localization.Away (x i) →+* S, χ.comp (algebraMap W _) = φ :=
    ⟨IsLocalization.Away.lift (x i) hi, IsLocalization.Away.lift_comp (x i) hi⟩
  have h3 : sp (algebraMap W (Localization.Away (x i))) ≫ 𝒰.glueMorphisms y h2 = y i := 𝒰.ι_glueMorphisms y h2 i
  have h4 : sp (χ.comp (algebraMap W _)) = sp χ ≫ sp (algebraMap W (Localization.Away (x i))) := by
    rw [← Spec.map_comp]; rfl
  rw [h4, Category.assoc, h3]
  exact (hc ℤ _ n).2.1 _ χ _ _ (hy i)

end AbelianMotives.ClassicalResults₂.VersalFamily
