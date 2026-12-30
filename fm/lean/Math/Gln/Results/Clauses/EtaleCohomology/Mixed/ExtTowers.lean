import Gln.Results.Clauses.EtaleCohomology.Mixed.AlgebraicSteps

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Abelian Opposite Function

namespace MainClauses.ArithmeticGeometry.Mixed

namespace ExtLeaf

attribute [local instance] ExactFunctorData.add ExactFunctorData.lex ExactFunctorData.auxiliaryDatum Act.lin

variable {ℓ : ℕ} [Fact ℓ.Prime] {C₀ C : Type 1} [Category.{1} C₀] [Category.{1} C] [Abelian C₀] [Abelian C]
  [Linear ℤ_[ℓ] C] {G : Type} (α : Act ℓ C₀ C G) [HasExt.{0} C₀] [HasExt.{0} C]

def act (g : G) {A B : C₀} {i : ℕ} (x : Ext.{0} (α.p.F.obj A) (α.p.F.obj B) i) : Ext.{0} (α.p.F.obj A) (α.p.F.obj B) i :=
  ((Ext.mk₀ ((α.e g).inv.app A)).comp (x.mapExactFunctor (α.σ g).F) (zero_add i)).comp (Ext.mk₀ ((α.e g).hom.app B)) (add_zero i)

theorem conj_comp {X X' Y Y' Z Z' : C} (a : X ⟶ X') (b : Y' ≅ Y) (c : Z' ⟶ Z) {i j k : ℕ} (x : Ext.{0} X' Y' i) (y : Ext.{0} Y' Z' j)
    (h : i + j = k) : ((Ext.mk₀ a).comp (x.comp y h) (zero_add k)).comp (Ext.mk₀ c) (add_zero k) =
      (((Ext.mk₀ a).comp x (zero_add i)).comp (Ext.mk₀ b.hom) (add_zero i)).comp
        (((Ext.mk₀ b.inv).comp y (zero_add j)).comp (Ext.mk₀ c) (add_zero j)) h := by
  rw [Ext.comp_assoc_of_second_deg_zero _ (Ext.mk₀ b.hom), Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ b.inv), Ext.mk₀_comp_mk₀_assoc,
    Iso.hom_inv_id, Ext.mk₀_id_comp, ← Ext.comp_assoc _ _ _ (zero_add i) h (by omega), Ext.comp_assoc_of_third_deg_zero]

omit [HasExt.{0} C₀] in
theorem act_comp (g : G) {A B D : C₀} {i j k : ℕ} (x : Ext.{0} (α.p.F.obj A) (α.p.F.obj B) i)
    (y : Ext.{0} (α.p.F.obj B) (α.p.F.obj D) j) (h : i + j = k) : act α g (x.comp y h) = (act α g x).comp (act α g y) h := by
  rw [act, Ext.mapExactFunctor_comp]
  exact conj_comp _ ((α.e g).app B) _ _ _ h

theorem act_map (g : G) {A B : C₀} {i : ℕ} (y : Ext.{0} A B i) : act α g (y.mapExactFunctor α.p.F) = y.mapExactFunctor α.p.F := by
  have h := Ext.mapExactFunctor_comp_mk₀_natTransApp y (α.e g).hom
  rw [Ext.comp_mapExactFunctor] at h
  simp only [act]
  erw [Ext.comp_assoc_of_third_deg_zero, h, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id_app]
  exact Ext.mk₀_id_comp _

theorem act_mk₀ (g : G) {A B : C₀} (f : A ⟶ B) : act α g (Ext.mk₀ (α.p.F.map f)) = Ext.mk₀ (α.p.F.map f) := by
  rw [← Ext.mapExactFunctor_mk₀, act_map]

omit [HasExt.{0} C₀] in
theorem ext_act (A : C₀) (B : ℕᵒᵖ ⥤ C₀) (i : ℕ) (g n) (x : Ext.{0} (α.p.F.obj A) (α.p.F.obj (B.obj (op n))) i) :
    (α.ext A B i).act g n x = act α g x := rfl

omit [HasExt.{0} C₀] in
theorem ext_red (A : C₀) (B : ℕᵒᵖ ⥤ C₀) (i : ℕ) {n m : ℕ} (h : m ≤ n) (x : Ext.{0} (α.p.F.obj A) (α.p.F.obj (B.obj (op n))) i) :
    (α.ext A B i).red h x = x.comp (Ext.mk₀ (α.p.F.map (B.map (homOfLE h).op))) (add_zero i) := rfl

theorem lawful (A : C₀) (B : ℕᵒᵖ ⥤ C₀) (i : ℕ) : (α.ext A B i).Lawful where
  refl n x := by
    refine (ext_red α A B i _ x).trans ?_
    have : (homOfLE (le_refl n)).op = 𝟙 (op n) := rfl
    rw [this, B.map_id, α.p.F.map_id]
    exact Ext.comp_mk₀_id _
  trans h h' x := by
    refine (Ext.comp_assoc_of_third_deg_zero x _ _ (add_zero i)).trans ?_
    rw [Ext.mk₀_comp_mk₀, ← α.p.F.map_comp, ← B.map_comp]
    rfl
  act g n m h x := by
    refine Eq.trans ?_ (act_comp α g x _ (add_zero i)).symm
    rw [act_mk₀]
    rfl

theorem pre {A' A : C₀} (B : ℕᵒᵖ ⥤ C₀) {j i k : ℕ} (y : Ext.{0} A' A j) (h : j + i = k) :
    (α.ext A B i).IsHom (α.ext A' B k) fun _ => (y.mapExactFunctor α.p.F).precompOfLinear ℤ_[ℓ] _ h where
  left := lawful α _ _ _
  right := lawful α _ _ _
  red h' x := Ext.comp_assoc_of_third_deg_zero _ x _ h
  act g n x := by
    refine Eq.trans ?_ (act_comp α g _ x h).symm
    rw [act_map]
    rfl

theorem post (A : C₀) {B B' : ℕᵒᵖ ⥤ C₀} {j i k : ℕ} (y : ∀ n, Ext.{0} (B.obj n) (B'.obj n) j) (h : i + j = k)
    (hy : ∀ n m (a : n ⟶ m), (y n).comp (Ext.mk₀ (B'.map a)) (add_zero j) = (Ext.mk₀ (B.map a)).comp (y m) (zero_add j)) :
    (α.ext A B i).IsHom (α.ext A B' k) fun n => ((y (op n)).mapExactFunctor α.p.F).postcompOfLinear ℤ_[ℓ] _ h where
  left := lawful α _ _ _
  right := lawful α _ _ _
  red h' x := by
    refine (Ext.comp_assoc_of_third_deg_zero x _ _ h).trans (Eq.trans ?_ (Ext.comp_assoc_of_second_deg_zero x _ _ h).symm)
    rw [← Ext.mapExactFunctor_mk₀ α.p.F, ← Ext.mapExactFunctor_mk₀ α.p.F, ← Ext.mapExactFunctor_comp, ← Ext.mapExactFunctor_comp, hy]
  act g n x := by
    refine Eq.trans ?_ (act_comp α g x _ h).symm
    rw [act_map]
    rfl

theorem hom_comp {A B D : Tower G ℓ} {u v} (hu : A.IsHom B u) (hv : B.IsHom D v) : A.IsHom D fun n => v n ∘ₗ u n where
  left := hu.left
  right := hv.right
  red h x := by simp only [LinearMap.comp_apply, hv.red, hu.red]
  act g n x := by simp only [LinearMap.comp_apply, hu.act, hv.act]

theorem pre_bijective {X X' Y : C} (a : X ≅ X') (i : ℕ) : Bijective fun x : Ext.{0} X' Y i => (Ext.mk₀ a.hom).comp x (zero_add i) :=
  bijective_iff_has_inverse.2 ⟨fun x => (Ext.mk₀ a.inv).comp x (zero_add i), fun x => by simp, fun x => by simp⟩

theorem post_bijective {X Y Y' : C} (a : Y ≅ Y') (i : ℕ) : Bijective fun x : Ext.{0} X Y i => x.comp (Ext.mk₀ a.hom) (add_zero i) :=
  bijective_iff_has_inverse.2 ⟨fun x => x.comp (Ext.mk₀ a.inv) (add_zero i), fun x => by simp, fun x => by simp⟩

theorem iso {A' A : C₀} {B B' : ℕᵒᵖ ⥤ C₀} (i : ℕ) (a : A ≅ A') (b : B ≅ B') : (α.ext A B i).Iso (α.ext A' B' i) := by
  refine ⟨_, hom_comp (pre α B (Ext.mk₀ a.inv) (zero_add i)) (post α A' (fun n => Ext.mk₀ (b.hom.app n)) (add_zero i) ?_), fun n => ?_⟩
  · intro n m f
    rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, b.hom.naturality]
  · simp only [Ext.mapExactFunctor_mk₀]
    exact (post_bijective (α.p.F.mapIso (b.app (op n))) i).comp (pre_bijective (α.p.F.mapIso a.symm) i)

end ExtLeaf

theorem extLaws : St_Ext := fun α _ _ =>
  ⟨ExtLeaf.lawful α, fun B _ _ _ => ExtLeaf.pre α B, fun A _ _ _ _ _ => ExtLeaf.post α A, ExtLeaf.iso α⟩

end MainClauses.ArithmeticGeometry.Mixed
