import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Module.Submodule.Defs

namespace RamanujanBound.Lift
open CategoryTheory

variable {A B R : Type} [SmallCategory A] [Preadditive A] [SmallCategory B] [Preadditive B] [Ring R] (J : A ⥤ B) (T : A ⥤ ModuleCat.{0} R)

def kanSub (E : B) : Submodule R (∀ S : A, (E ⟶ J.obj S) →+ T.obj S) where
  carrier := {x | ∀ {S S'} (f) (g : S ⟶ S'), x S' (f ≫ J.map g) = T.map g (x S f)}
  zero_mem' := by simp
  add_mem' a b _ _ f g := by simp [a f g, b f g]
  smul_mem' c _ a _ _ f g := by simp [a f g]

theorem exists_total [J.Full] [J.Faithful] [J.Additive] [T.Additive] : ∃ U : B ⥤ ModuleCat.{0} R, U.Additive ∧ Nonempty (T ≅ J ⋙ U) := by
  let U : B ⥤ ModuleCat.{0} R := {
    obj E := .of R (kanSub J T E)
    map u := ModuleCat.ofHom ⟨⟨fun x => ⟨fun S => .mk' (fun f => x.1 S (u ≫ f)) (by simp), fun f g => by simpa using x.2 (u ≫ f) g⟩,
      fun _ _ => rfl⟩, fun _ _ => rfl⟩
    map_id _ := by ext; simp
    map_comp _ _ := by ext x S f; exact congrArg (x.1 S) (Category.assoc ..) }
  have add {S S'} (f g : J.obj S ⟶ J.obj S') : J.preimage (f + g) = J.preimage f + J.preimage g := J.map_injective (by simp)
  let e (S : A) : T.obj S ≃ₗ[R] kanSub J T (J.obj S) := {
    toFun t := ⟨fun _ => .mk' (fun f => T.map (J.preimage f) t) (by simp [add]), fun f g => by simp⟩
    invFun x := x.1 S (𝟙 _)
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp
    left_inv _ := by simp
    right_inv x := by ext S' f; simpa using (x.2 (𝟙 _) (J.preimage f)).symm }
  refine ⟨U, ⟨by intros; dsimp only [U]; ext; simp; rfl⟩, ⟨NatIso.ofComponents (fun S => (e S).toModuleIso) fun g => ?_⟩⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun t => Subtype.ext (funext fun S => AddMonoidHom.ext fun f => ?_))
  change T.map (J.preimage f) (T.map g t) = T.map (J.preimage (J.map g ≫ f)) t
  simp

end RamanujanBound.Lift
