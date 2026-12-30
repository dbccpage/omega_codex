import Gln.Results.AllFields.AbelianVarieties.BaseChangeCohomology

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry MonObj Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.AbelGeometry.Limit
open MainClauses.AbelianCuspForms (AbelianVariety Coord Tate GaloisGroup specAlong)

variable {F : Type} [Field F] [NumberField F] {ℓ : ℕ} [Fact ℓ.Prime]

def toCoord {A : AbelianVariety F} (T : Tate ℓ A) : Coord ℓ T.N (specAlong (algebraMap F (AlgebraicClosure F)) ⟶ A.X) := ⟨T.p, T.ker, T.range⟩

variable (F ℓ) in
theorem exists_dual (l : St_level) (k : St_kill) :
    ∃ b : ∀ (A : AbelianVariety F) (T : Tate ℓ A), Module.Basis (Fin T.N) ℚ_[ℓ] ((EtaleCohomologyTheory.W ℓ).H (UnitarySimilitudeShimura.bc A.X.hom (algebraMap F (AlgebraicClosure F))) 1),
    (∀ A T (σ : GaloisGroup F), LinearMap.toMatrix (b A T) (b A T)
      ((EtaleCohomologyTheory.W ℓ).pull (UnitarySimilitudeShimura.galMap A.X.hom (algebraMap F _) (σ : AlgebraicClosure F →+* AlgebraicClosure F)) 1) = (T.ρ σ⁻¹).valᵀ) ∧
    ∀ (A B : AbelianVariety F) (S : Tate ℓ A) (T : Tate ℓ B) (φ : A.X ⟶ B.X), IsMonHom φ → ∃ M : Matrix (Fin T.N) (Fin S.N) ℚ_[ℓ], (∀ x, T.p (.ofAdd (M *ᵥ x)) = S.p (.ofAdd x) ≫ φ) ∧
      LinearMap.toMatrix (b B T) (b A S) ((EtaleCohomologyTheory.W ℓ).pull (UnitarySimilitudeShimura.bcMap (algebraMap F (AlgebraicClosure F)) φ.left (Over.w φ)) 1) = Mᵀ := by
  have H := exists_basis_baseChange (algebraMap F (AlgebraicClosure F)) ℓ l k
  revert H
  generalize EtaleCohomologyTheory.W ℓ = V
  rintro ⟨b, hb⟩
  refine ⟨fun A T => b A T.N (toCoord T), fun A T σ => ?_, fun A B S T φ hφ => ?_⟩
  · have fix : (σ : AlgebraicClosure F →+* AlgebraicClosure F).comp (algebraMap F _) = algebraMap F _ := RingHom.ext σ.commutes
    refine hb A A T.N T.N (toCoord T) (toCoord T) (𝟙 A.X) _ (Spec.map (CommRingCat.ofHom (σ : AlgebraicClosure F →+* AlgebraicClosure F))) (T.ρ σ⁻¹).val inferInstance
      ?_ ?_ (fun x y h => ?_) fun x => ?_
    · rw [ReciprocityAllWeights.EtaleCohomologyOfVarieties.galMap_eq_along fix]
      exact (ReciprocityAllWeights.EtaleCohomologyOfVarieties.Functor.along_fst _ fix).trans (Category.comp_id _).symm
    · rw [ReciprocityAllWeights.EtaleCohomologyOfVarieties.galMap_eq_along fix]
      exact ReciprocityAllWeights.EtaleCohomologyOfVarieties.Functor.along_snd _ fix
    · have h' : T.p (.ofAdd x) = T.p (.ofAdd y) := h
      have h1 := T.gal σ⁻¹ x
      rw [h', ← T.gal σ⁻¹ y] at h1
      exact Over.OverMorphism.ext h1
    · have h := T.gal σ ((T.ρ σ⁻¹).val *ᵥ x)
      rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_mulVec] at h
      exact (Category.comp_id _).trans h
  · obtain ⟨M, hM, -⟩ := (MainClauses.AbelianCuspForms.induced F ℓ A B S T φ hφ).1
    refine ⟨M, hM, hb A B S.N T.N (toCoord S) (toCoord T) φ _ (𝟙 _) M hφ ?_ ?_ (fun x y h => ?_) fun x => ?_⟩
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
    · exact (hM x).trans ((congrArg (· ≫ φ) h).trans (hM y).symm)
    · exact (congrArg (fun z : B.BarPt => z.left) (hM x)).symm.trans (Category.id_comp _).symm

end MainClauses.ArithmeticGeometry.AbelGeometry.Limit
