import Gln.Results.AllFields.TensorMotives.MorphismLemmas

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

attribute [local irreducible] Variety.Coh Variety.one Variety.integral Variety.Product.cross Motive.π Motive.ρ Motive.Hom.app gal χ

namespace Realisation

section

variable {R G : Type} [CommRing R] [Monoid G]

theorem exists_iso {A B : Rep.{0} R G} {V : Type} [AddCommGroup V] [Module R V] {i : A.V →ₗ[R] V} {j : B.V →ₗ[R] V} {σ : G → V →ₗ[R] V} (hi : Function.Injective i)
    (hj : Function.Injective j) (e : i.range = j.range) (a : ∀ g, i ∘ₗ A.ρ g = σ g ∘ₗ i) (b : ∀ g x, j (B.ρ g x) = σ g (j x)) : ∃ u : A ≅ B, ∀ x, j (u.hom.hom x) = i x := by
  obtain ⟨u, h⟩ : ∃ u : A.V ≃ₗ[R] B.V, ∀ x, j (u x) = i x :=
    ⟨.ofInjective i hi ≪≫ₗ .ofEq _ _ e ≪≫ₗ (LinearEquiv.ofInjective j hj).symm, fun x => LinearEquiv.ofInjective_symm_apply j (h := hj) ⟨i x, e.le ⟨x, rfl⟩⟩⟩
  exact ⟨Rep.mkIso (.mk u fun g => LinearMap.ext fun x => hj (((h _).trans (LinearMap.congr_fun (a g) x)).trans ((b g _).trans (congrArg _ (h x))).symm)), h⟩

def core {C : Type*} [Category C] [MonoidalCategory C] {F : C ⥤ Rep.{0} R G} (e : 𝟙_ (Rep.{0} R G) ≅ F.obj (𝟙_ C)) (n : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (left : ∀ X Y Z (f : X ⟶ Y) x z, (n Y Z).hom.hom ((F.map f).hom x ⊗ₜ z) = (F.map (f ▷ Z)).hom ((n X Z).hom.hom (x ⊗ₜ z)))
    (right : ∀ X Y Z (f : X ⟶ Y) z x, (n Z Y).hom.hom (z ⊗ₜ (F.map f).hom x) = (F.map (Z ◁ f)).hom ((n Z X).hom.hom (z ⊗ₜ x)))
    (assoc : ∀ X Y Z x y z, (F.map (α_ X Y Z).hom).hom ((n _ Z).hom.hom ((n X Y).hom.hom (x ⊗ₜ y) ⊗ₜ z)) = (n X _).hom.hom (x ⊗ₜ (n Y Z).hom.hom (y ⊗ₜ z)))
    (l : ∀ X (a : R) (x : (F.obj X).V), a • x = (F.map (λ_ X).hom).hom ((n _ X).hom.hom (e.hom.hom a ⊗ₜ x)))
    (r : ∀ X (x : (F.obj X).V) (a : R), a • x = (F.map (ρ_ X).hom).hom ((n X _).hom.hom (x ⊗ₜ e.hom.hom a))) : F.CoreMonoidal where
  εIso := e
  μIso := n
  μIso_hom_natural_left f Z := Rep.hom_ext (Representation.IntertwiningMap.ext (ext' (left _ _ Z f)))
  μIso_hom_natural_right Z f := Rep.hom_ext (Representation.IntertwiningMap.ext (ext' (right _ _ Z f)))
  associativity X Y Z := Rep.hom_ext (Representation.IntertwiningMap.ext (ext_threefold (assoc X Y Z)))
  left_unitality X := Rep.hom_ext (Representation.IntertwiningMap.ext (ext' (l X)))
  right_unitality X := Rep.hom_ext (Representation.IntertwiningMap.ext (ext' (r X)))

end

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] (K : TensorMotiveProperties k E) (v : Place E)

def total (M : Motive k E) : Representation (PadicAlgCl v.ℓ) Gal(CharactersWithLocalConditions.Qb/k) (M.X.Coh v) where
  toFun := M.ρ v
  map_one' := by rw [K.basic.ρ, (K.basic.χ v).1, (K.basic.gal _ v).1, one_zpow, one_smul, Module.End.one_eq_id]
  map_mul' a b := by simp only [K.basic.ρ, ((K.basic.χ v).2 a b).2, (K.basic.gal _ v).2, mul_zpow, smul_mul_smul_comm, ← Module.End.mul_eq_comp]

variable [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]
  {φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N} {Q : ∀ M N : Motive k E, (M ⊗ N).X.Product M.X N.X} (P : Pinned φ Q)
include K P

def functor : Motive k E ⥤ Rep.{0} (PadicAlgCl v.ℓ) Gal(CharactersWithLocalConditions.Qb/k) where
  obj M := Rep.of ((total K v M).subrepresentation (LinearMap.range (M.π v)) fun g _ ⟨x, e⟩ => ⟨M.ρ v g x, by rw [← e, ← P.id, K.app_ρ]; rfl⟩)
  map u := Rep.ofHom ⟨((φ _ _ u).app v).restrict fun x _ => ⟨_, K.π_app _ x⟩, fun g => LinearMap.ext fun x => Subtype.ext (K.app_ρ _ g x.1)⟩
  map_id M := Rep.hom_injective (DFunLike.ext _ _ fun ⟨_, x, e⟩ => Subtype.ext ((LinearMap.congr_fun (P.id M v) _).trans (by subst e; exact K.π_π M x)))
  map_comp u w := Rep.hom_injective (DFunLike.ext _ _ fun x => Subtype.ext (P.comp_apply u w x.1))

theorem exists_functor : ∃ (F : Motive k E ⥤ Rep.{0} (PadicAlgCl v.ℓ) Gal(CharactersWithLocalConditions.Qb/k)) (ι : ∀ M, (F.obj M).V →ₗ[PadicAlgCl v.ℓ] M.X.Coh v), F.Additive ∧
    (∀ M, Function.Injective (ι M)) ∧ (∀ M, (ι M).range = LinearMap.range (M.π v)) ∧ (∀ M g x, ι M ((F.obj M).ρ g x) = M.ρ v g (ι M x)) ∧
    ∀ M N (u : M ⟶ N) x, ι N ((F.map u).hom x) = (φ M N u).app v (ι M x) :=
  ⟨functor K v P, fun M => (LinearMap.range (M.π v)).subtype, ⟨Rep.hom_injective (DFunLike.ext _ _ fun x => Subtype.ext (LinearMap.congr_fun (P.app_add _ _) x.1))⟩,
    fun _ => Subtype.val_injective, fun _ => Submodule.range_subtype _, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

variable {v} {F : Motive k E → Rep.{0} (PadicAlgCl v.ℓ) Gal(CharactersWithLocalConditions.Qb/k)} {ι : ∀ M, (F M).V →ₗ[PadicAlgCl v.ℓ] M.X.Coh v} (inj : ∀ M, Function.Injective (ι M))
  (range : ∀ M, (ι M).range = LinearMap.range (M.π v)) (act : ∀ M g x, ι M ((F M).ρ g x) = M.ρ v g (ι M x))
include inj range act

theorem exists_unit : ∃ e : 𝟙_ (Rep.{0} (PadicAlgCl v.ℓ) Gal(CharactersWithLocalConditions.Qb/k)) ≅ F (𝟙_ (Motive k E)), ∀ a : PadicAlgCl v.ℓ, ι _ (e.hom.hom a) = a • Variety.one _ v := by
  obtain ⟨one, span⟩ := (K.examples.scalars _ P.unit.1 P.unit.2.1).1 v
  refine exists_iso (A := Rep.trivial _ _ (PadicAlgCl v.ℓ)) (i := LinearMap.toSpanSingleton (PadicAlgCl v.ℓ) _ (Variety.one _ v)) (fun a b e => ?_) (inj _) ?_ (fun g => LinearMap.ext_ring ?_) (act _)
  · simpa [one] using congrArg (Variety.integral _ v) e
  · rw [range, P.unit.2.2.2, LinearMap.range_id]
    exact LinearMap.range_eq_top.2 fun x => ⟨_, (span x).symm⟩
  · simp [K.basic.ρ, P.unit.2.2.1, K.ring.galois_one]

theorem exists_tensor (M N : Motive k E) : ∃ n : F M ⊗ F N ≅ F (M ⊗ N), ∀ x y, ι _ (n.hom.hom (x ⊗ₜ y)) = (Q M N).cross v (ι M x) (ι N y) := by
  have b := K.products.kunneth (Q M N) v
  refine (exists_iso (A := F M ⊗ F N) (i := TensorProduct.lift ((Q M N).cross v) ∘ₗ map (ι M) (ι N)) (b.1.comp (map_injective_of_flat_flat _ _ (inj M) (inj N))) (inj _) ?_
    (fun g => ext' fun x y => ?_) (act _)).imp fun n h x y => h _
  · refine (LinearMap.range_comp _ _).trans ?_
    rw [range_map, range, range, range, ← range_map, ← LinearMap.range_comp, ← LinearMap.range_comp_of_range_eq_top ((M ⊗ N).π v) (LinearMap.range_eq_top.2 b.2)]
    exact congrArg _ (ext' fun x y => (P.tensor_π x y).symm)
  · show (Q M N).cross v (ι M ((F M).ρ g x)) (ι N ((F N).ρ g y)) = (M ⊗ N).ρ v g ((Q M N).cross v (ι M x) (ι N y))
    simp only [act, K.basic.ρ, P.tensor_m, LinearMap.smul_apply, map_smul, K.gal_cross, smul_smul, zpow_add₀ ((K.basic.χ v).2 g g).1, mul_comm]

end Realisation

open Realisation in
theorem functors {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]
    {φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N} {Q : ∀ M N : Motive k E, (M ⊗ N).X.Product M.X N.X} (K : TensorMotiveProperties k E) (P : Pinned φ Q) : Functors φ Q := by
  intro v
  obtain ⟨F, ι, add, inj, range, act, map⟩ := exists_functor K v P
  obtain ⟨e, he⟩ := exists_unit K P inj range act
  choose n hn using exists_tensor K P inj range act
  have fix (M x) : M.π v (ι M x) = ι M x := ((range M).le ⟨x, rfl⟩).elim fun y h => by rw [← h, K.π_π]
  refine ⟨F, (core e n ?_ ?_ ?_ ?_ ?_).toMonoidal, ι, add, fun M => ⟨have := K.ring.finite M.X v; .of_injective _ (inj M), inj M, range M, act M⟩, map,
    (he 1).trans (one_smul _ _), hn⟩ <;> intros <;> apply inj <;>
  simp only [map, hn, he, fix, map_smul, LinearMap.smul_apply, P.whiskerLeft, P.whiskerRight, P.associator, P.left, P.right]

end MainClauses.ArithmeticGeometry.Chow.Tensor
