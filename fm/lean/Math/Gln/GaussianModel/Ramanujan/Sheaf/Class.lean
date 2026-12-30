import Gln.GaussianModel.Ramanujan.Sheaf.EulerCharacteristic
import Gln.GaussianModel.Ramanujan.Pairing.Class

namespace RamanujanBound
open CategoryTheory Variety
noncomputable section

variable {k : Type} [CommRing k] {X : Variety k} {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] {E : X.Sheaf C} {Γ Ω : Type} [Group Γ]
  [MeasurableSpace Ω] [MulAction Γ Ω] {π : X.Covering Γ} {𝒞 : Colours Ω} [𝒞.Invariant Γ] {x : X.Point} {V : X.Mod}

abbrev Variety.Covering.onClosure (z : x ∈ π.Z) (o : V.Over x) : π.Compact :=
  haveI := o.finite
  ⟨π.closure x z 1, V, (supp_subset_zeros fun a m => Module.mem_annihilator.2 (o.kills a m)).trans Covering.base_closure.ge⟩

namespace GrMod.Colouring
open Covering
variable [X.Projective] (c : E.Colouring π 𝒞)

open Classical in
def cls (x : X.Point) (V : X.Mod) (B : 𝒞) : ℝ := if h : x ∈ π.Z ∧ V.Over x then c.euler (onClosure h.1 h.2) B 0 else 0

theorem cls_eq (z : x ∈ π.Z) (o : V.Over x) (B) : c.cls x V B = c.euler (onClosure z o) B 0 := dite_eq_left ⟨z, o⟩

private theorem isMap_of_le {γ : Γ} {V W : π.Compact} (u : V.V →ₗ[X.A] W.V) (l : γ • V.piece ≤ W.piece) : V.IsMap γ W u :=
  Compact.isMap_of_supp u (by simpa [inf_of_le_left l] using V.supp_le)

theorem cls_twist (z : x ∈ π.Z) (o : V.Over x) (g B) : c.cls x (V.twist g) B = c.euler (onClosure z o) B g := by
  have t : (V.twist g).Over x := ⟨o.1, o.2⟩
  rw [c.cls_eq z t, c.euler_congr (V := onClosure z t) (W := onClosure z o) (u := .id) (g := g) B (fun _ _ => id)
    (isMap_of_le _ (one_smul Γ _).le) (.of_bijective Function.bijective_id), one_smul, zero_add]

theorem isClass (flat : X.FlatOn π.Z E.el) : π.IsClass c.cls where
  null z o n := funext fun B => (c.cls_eq z o B).trans (congrFun (c.euler_null (V := onClosure z o) B n) 0)
  sup z o d := by simp only [c.cls_eq z o, c.euler_sup _ d, Pi.add_apply]
  spec {x y V} B z l o := by
    have z' : y ∈ π.Z := le_trans (α := Ideal X.A) z l
    have o' : V.Over x := ⟨o.1, fun a m => o.2 a (l m)⟩
    rw [c.cls_eq z o', c.cls_eq z' o, c.euler_congr (V := onClosure z' o) (W := onClosure z o') (u := .id) (g := 0) (γ := π.move x y) B
      (fun _ _ h => by simpa) (isMap_of_le _ (by simpa)) (.of_bijective Function.bijective_id), add_zero]
  exact {x U V W} u v z o i e s := funext fun B => by
    have := o.finite
    have a : U.Over x := ⟨.of_injective _ i, fun a m w => i (by simp [o.kills a m])⟩
    have b : W.Over x := ⟨.of_surjective _ s, fun a m => s.forall.2 fun w => by rw [← map_smul, o.kills a m, map_zero]⟩
    rw [Pi.add_apply, c.cls_eq z o, c.cls_eq z a, c.cls_eq z b]
    exact congrFun (c.euler_add (U := onClosure z a) (V := onClosure z o) (W := onClosure z b) B flat (isMap_of_le _ (one_smul Γ _).le)
      (isMap_of_le _ (one_smul Γ _).le) (.of_injective i) (.of_exact e) (.of_surjective s)) 0

end GrMod.Colouring
end
end RamanujanBound
