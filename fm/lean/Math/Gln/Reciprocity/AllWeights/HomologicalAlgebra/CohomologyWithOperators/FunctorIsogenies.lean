import Mathlib

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.CoefA

variable {C : Type 1} [Category.{0} C] {R : Type} [CommRing R]

theorem exists_inv {F F' : C ⥤ ModuleCat.{0} R} (u : F ⟶ F') (a : R) (inj : ∀ c x, (u.app c).hom x = 0 → a • x = 0)
    (surj : ∀ c y, ∃ x, (u.app c).hom x = a • y) : ∃ r : F' ⟶ F, u ≫ r = (a * a) • 𝟙 F ∧ r ≫ u = (a * a) • 𝟙 F' := by
  choose s hs using surj
  have key : ∀ c x y, (u.app c).hom x = a • y → a • s c y = a • x := fun c x y hx => by
    rw [← sub_eq_zero, ← smul_sub]
    exact inj c _ (by rw [map_sub, hs, hx, sub_self])
  let r : ∀ c, F'.obj c →ₗ[R] F.obj c := fun c =>
    { toFun y := a • s c y
      map_add' y z := by
        rw [← smul_add]
        exact key _ _ _ (by rw [map_add, hs, hs, smul_add])
      map_smul' b y := by
        rw [RingHom.id_apply, smul_comm b]
        exact key _ _ _ (by rw [map_smul, hs, smul_comm]) }
  refine ⟨⟨fun c => ModuleCat.ofHom (r c), fun c c' f => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)⟩,
    NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)),
    NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun y => ?_))⟩
  · change a • s c' ((F'.map f).hom y) = (F.map f).hom (a • s c y)
    have n : (u.app c').hom ((F.map f).hom (s c y)) = (F'.map f).hom ((u.app c).hom (s c y)) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (u.naturality f)) (s c y)
    rw [map_smul]
    exact key _ _ _ (by rw [n, hs, map_smul])
  · change a • s c ((u.app c).hom x) = (a * a) • x
    rw [mul_smul]
    exact key _ _ _ (map_smul _ _ _)
  · change (u.app c).hom (a • s c y) = (a * a) • y
    rw [map_smul, hs, mul_smul]

theorem sum_eq {ι : Type} [Fintype ι] {F F' : C ⥤ ModuleCat.{0} R} (φ : ι → (F ⟶ F')) (r : ι → (F' ⟶ F)) (a : R)
    (h : ∀ c x, ∑ j, (r j).app c ((φ j).app c x) = a • x) : ∑ j, φ j ≫ r j = a • 𝟙 F :=
  NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun y => by
    rw [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    exact h c y))

theorem isEquivalence_mapElements {h h' : C ⥤ Type} (f : h ⟶ h') (bij : ∀ c, Function.Bijective (f.app c)) :
    (NatTrans.mapElements f).IsEquivalence where
  faithful := ⟨fun e => Functor.Elements.hom_ext (congrArg Functor.Elements.Hom.hom e :)⟩
  full := ⟨fun {c c'} a => ⟨⟨a.1, (bij c'.1).1 ((f.naturality_apply a.1 c.2).trans a.2)⟩, rfl⟩⟩
  essSurj := ⟨fun c => by
    obtain @⟨c, y⟩ := c
    obtain ⟨x, rfl⟩ := (bij c).2 y
    exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.CoefA
