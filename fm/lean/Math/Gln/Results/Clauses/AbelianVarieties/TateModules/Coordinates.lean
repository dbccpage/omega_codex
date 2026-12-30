import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory NumberField Matrix

namespace TateModuleCoordinates

def toModule {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {A : AbelianVariety K} (T : Tate ℓ A) :
    TateModule A (toRep T.ρ) where
  point a := T.p (.ofAdd a)
  point_add a b := by rw [ofAdd_add, map_mul]
  range P := by
    rw [← T.range]
    exact ⟨fun ⟨a, h⟩ => ⟨_, h⟩, fun ⟨a, h⟩ => ⟨a.toAdd, h⟩⟩
  kernel := ⟨T.N, Pi.basisFun _ _, fun a => by simpa using T.ker a⟩
  galois σ a := Over.OverMorphism.ext (T.gal σ a)

def matrices {G k V : Type} [Group G] [Field k] [AddCommGroup V] [Module k V] {n : ℕ} (ρ : Representation k G V)
    (b : Module.Basis (Fin n) k V) : G →* GL (Fin n) k :=
  ((LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom.toMonoidHom.comp ρ).toHomUnits

lemma matrices_mulVec {G k V : Type} [Group G] [Field k] [AddCommGroup V] [Module k V] {n : ℕ} (ρ : Representation k G V)
    (b : Module.Basis (Fin n) k V) (g : G) (a : V) : b.equivFun (ρ g a) = (matrices ρ b g).val *ᵥ b.equivFun a :=
  (LinearMap.toMatrix_mulVec_repr b b (ρ g) a).symm

lemma geometricallyIntegral_pullback {K : Type} [Field K] {X Y : Scheme} (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [GeometricallyIntegral f] [LocallyOfFiniteType f] [GeometricallyIntegral g] :
    GeometricallyIntegral (pullback.fst f g ≫ f) := by
  refine ⟨fun L _ y Z _ _ h => ?_⟩
  have : AlgebraicGeometry.IsIntegral (pullback f y) := GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback f y) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f y)
  have : AlgebraicGeometry.IsIntegral (pullback (pullback.fst f g) (pullback.fst f y)) := inferInstance
  exact .of_isIso (pullbackRightPullbackFstIso f y (pullback.fst f g) ≪≫ h.isoPullback.symm).hom

def prod {K : Type} [Field K] (A B : AbelianVariety K) : AbelianVariety K where
  X := A.X ⊗ B.X
  isProper := inferInstanceAs (IsProper (pullback.fst A.X.hom B.X.hom ≫ A.X.hom))
  geomIntegral := geometricallyIntegral_pullback A.X.hom B.X.hom

lemma product_maps {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C] (M N : C) [MonObj M] [MonObj N] :
    ∃ (i : M ⟶ M ⊗ N) (j : N ⟶ M ⊗ N) (p : M ⊗ N ⟶ M) (q : M ⊗ N ⟶ N),
      IsMonHom i ∧ IsMonHom j ∧ IsMonHom p ∧ IsMonHom q ∧ i ≫ p = 𝟙 _ ∧ j ≫ q = 𝟙 _ ∧ i ≫ q = 1 ∧ j ≫ p = 1 ∧
        (p ≫ i) * (q ≫ j) = 𝟙 (M ⊗ N) := by
  have h₁ : IsMonHom (1 : M ⟶ N) := inferInstanceAs (IsMonHom (toUnit M ≫ η[N]))
  have h₂ : IsMonHom (1 : N ⟶ M) := inferInstanceAs (IsMonHom (toUnit N ≫ η[M]))
  refine ⟨lift (𝟙 M) 1, lift 1 (𝟙 N), fst M N, snd M N, inferInstance, inferInstance, inferInstance, inferInstance,
    lift_fst _ _, lift_snd _ _, lift_snd _ _, lift_fst _ _, ?_⟩
  ext
  · rw [MonObj.mul_comp]; simp
  · rw [MonObj.mul_comp]; simp

end TateModuleCoordinates

theorem coordinates : St_coordinates := by
  intro K _ _ ℓ _ A
  refine ⟨fun T => ⟨TateModuleCoordinates.toModule T, fun _ => rfl⟩, fun V _ _ ρ S => ?_⟩
  obtain ⟨n, b, hb⟩ := S.kernel
  refine ⟨{ N := n
            ρ := TateModuleCoordinates.matrices ρ b
            p := MonoidHom.mk' (fun x => S.point (b.equivFun.symm x.toAdd)) fun x y => by
              rw [toAdd_mul, map_add, S.point_add]
            ker := fun x => ?_
            range := fun y => ?_
            gal := fun σ x => ?_ }, b.equivFun, fun a => ?_, TateModuleCoordinates.matrices_mulVec ρ b⟩
  · obtain ⟨a, rfl⟩ := b.equivFun.surjective x
    simpa using hb a
  · rw [← S.range]
    exact ⟨fun ⟨x, h⟩ => ⟨_, h⟩, fun ⟨a, h⟩ => ⟨.ofAdd (b.equivFun a), by simpa using h⟩⟩
  · obtain ⟨a, rfl⟩ := b.equivFun.surjective x
    rw [← TateModuleCoordinates.matrices_mulVec]
    simp only [MonoidHom.mk'_apply, toAdd_ofAdd, LinearEquiv.symm_apply_apply]
    exact congrArg Over.Hom.left (S.galois σ a)
  · simp only [MonoidHom.mk'_apply, toAdd_ofAdd, LinearEquiv.symm_apply_apply]

theorem product : St_product := fun _ _ A B => ⟨TateModuleCoordinates.prod A B, TateModuleCoordinates.product_maps A.X B.X⟩

end MainClauses.AbelianCuspForms
