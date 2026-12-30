import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Tactic

namespace RamanujanBound
open CategoryTheory
noncomputable section

variable {G B σ : Type} [AddCommGroup G] [Ring B] [SetLike σ B]

structure GrMod (𝒜 : G → σ) (C : Type*) [Category C] [Preadditive C] where
  obj : G → C
  act (a b : G) : B →+ (obj a ⟶ obj b)
  act_of_ne {g a b : G} {x : B} : x ∈ 𝒜 g → g + a ≠ b → act a b x = 0
  act_one (a : G) : act a a 1 = 𝟙 _
  act_mul {g a b : G} {x : B} (c : G) (y : B) : x ∈ 𝒜 g → g + a = b → act a c (y * x) = act a b x ≫ act b c y

namespace GrMod
attribute [simp] act_one
variable {𝒜 : G → σ} {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D] {E F H : GrMod 𝒜 C}

@[ext] structure Hom (E F : GrMod 𝒜 C) where
  app (a : G) : E.obj a ⟶ F.obj a
  comm (a b : G) (x : B) : E.act a b x ≫ app b = app a ≫ F.act a b x := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

instance instCategory : Category (GrMod 𝒜 C) where
  Hom := Hom
  id E := { app _ := 𝟙 _ }
  comp f g := { app a := f.app a ≫ g.app a }

@[ext] theorem hom_ext {f g : E ⟶ F} (h : ∀ a, f.app a = g.app a) : f = g := Hom.ext (funext h)
@[simp] theorem id_app (E : GrMod 𝒜 C) (a) : Hom.app (𝟙 E) a = 𝟙 _ := rfl
@[simp, reassoc] theorem comp_app (f : E ⟶ F) (g : F ⟶ H) (a) : (f ≫ g).app a = f.app a ≫ g.app a := rfl
theorem congr_app {f g : E ⟶ F} (h : f = g) (a) : f.app a = g.app a := h ▸ rfl

instance : Zero (E ⟶ F) := ⟨{ app _ := 0 }⟩
instance : Add (E ⟶ F) := ⟨fun f g => { app a := f.app a + g.app a }⟩
instance : Neg (E ⟶ F) := ⟨fun f => { app a := -f.app a }⟩
instance : Sub (E ⟶ F) := ⟨fun f g => { app a := f.app a - g.app a }⟩
instance : SMul ℕ (E ⟶ F) := ⟨fun n f => { app a := n • f.app a }⟩
instance : SMul ℤ (E ⟶ F) := ⟨fun n f => { app a := n • f.app a }⟩

instance : AddCommGroup (E ⟶ F) :=
  Function.Injective.addCommGroup (fun f : E ⟶ F => f.app) (fun _ _ => Hom.ext) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

@[simp] theorem zero_app (a) : (0 : E ⟶ F).app a = 0 := rfl
@[simp] theorem add_app (f g : E ⟶ F) (a) : (f + g).app a = f.app a + g.app a := rfl
@[simp] theorem neg_app (f : E ⟶ F) (a) : (-f).app a = -f.app a := rfl
@[simp] theorem sub_app (f g : E ⟶ F) (a) : (f - g).app a = f.app a - g.app a := rfl
@[simp] theorem nsmul_app (n : ℕ) (f : E ⟶ F) (a) : (n • f).app a = n • f.app a := rfl
@[simp] theorem zsmul_app (n : ℤ) (f : E ⟶ F) (a) : (n • f).app a = n • f.app a := rfl

instance instPreadditive : Preadditive (GrMod 𝒜 C) where

@[simps] abbrev eval (𝒜 : G → σ) (C : Type*) [Category C] [Preadditive C] (a : G) : GrMod 𝒜 C ⥤ C where
  obj E := E.obj a
  map f := f.app a

instance (a) : (eval 𝒜 C a).Additive where

@[simp] theorem sum_app {ι : Type*} (s : Finset ι) (f : ι → (E ⟶ F)) (a) : (∑ i ∈ s, f i).app a = ∑ i ∈ s, (f i).app a :=
  (eval 𝒜 C a).map_sum ..

instance (priority := 90) {K : Type*} [Field K] [Linear K C] : Module K (E ⟶ F) where
  smul c f := { app a := c • f.app a }
  one_smul _ := hom_ext fun _ => one_smul K _
  mul_smul c d f := hom_ext fun a => mul_smul c d (f.app a)
  smul_zero c := hom_ext fun _ => smul_zero c
  smul_add c f g := hom_ext fun a => smul_add c (f.app a) (g.app a)
  add_smul c d f := hom_ext fun a => add_smul c d (f.app a)
  zero_smul f := hom_ext fun a => zero_smul K (f.app a)

@[simp] theorem smul_app {K : Type*} [Field K] [Linear K C] (c : K) (f : E ⟶ F) (a) : (c • f).app a = c • f.app a := rfl

instance instLinear {K : Type*} [Field K] [Linear K C] : Linear K (GrMod 𝒜 C) where

@[simps] def isoMk (e : ∀ a, E.obj a ≅ F.obj a) (h : ∀ a b x, E.act a b x ≫ (e b).hom = (e a).hom ≫ F.act a b x := by cat_disch) : E ≅ F where
  hom := ⟨fun a => (e a).hom, h⟩
  inv := ⟨fun a => (e a).inv, fun a b x => by rw [Iso.eq_inv_comp, ← reassoc_of% h]; simp⟩

abbrev map (E : GrMod 𝒜 C) (T : C ⥤ D) [T.Additive] : GrMod 𝒜 D where
  obj a := T.obj (E.obj a)
  act a b := T.mapAddHom.comp (E.act a b)
  act_of_ne hx h := by simp [E.act_of_ne hx h]
  act_one := by simp
  act_mul c y hx h := by simp [E.act_mul c y hx h]

theorem map_act (E : GrMod 𝒜 C) (T : C ⥤ D) [T.Additive] (a b x) : (E.map T).act a b x = T.map (E.act a b x) := rfl

variable (𝒜) in
abbrev mapCoefficientsFunctor (T : C ⥤ D) [T.Additive] : GrMod 𝒜 C ⥤ GrMod 𝒜 D where
  obj E := E.map T
  map f := ⟨fun a => T.map (f.app a), fun a b x => (T.map_comp ..).symm.trans ((T.congr_map (f.comm a b x)).trans (T.map_comp ..))⟩

instance (T : C ⥤ D) [T.Additive] : (mapCoefficientsFunctor 𝒜 T).Additive where

abbrev twist (E : GrMod 𝒜 C) (g : G) : GrMod 𝒜 C where
  obj a := E.obj (a + g)
  act a b := E.act _ _
  act_of_ne hx h := E.act_of_ne hx (by simpa [← add_assoc])
  act_one := by simp
  act_mul c y hx h := E.act_mul _ y hx (by simpa [← add_assoc])

variable (𝒜 C) in
abbrev twistF (g : G) : GrMod 𝒜 C ⥤ GrMod 𝒜 C where
  obj E := E.twist g
  map f := ⟨fun a => f.app _, fun a b x => f.comm ..⟩

instance (g) : (twistF 𝒜 C g).Additive where

def IsLinear (E : GrMod 𝒜 C) (k : Type*) [CommSemiring k] [Algebra k B] [Linear k C] : Prop :=
  ∀ (a b : G) (c : k) (x : B), E.act a b (c • x) = c • E.act a b x

variable [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜]

abbrev mk' (obj : G → C) (act : ∀ a b (x : B), x ∈ 𝒜 (b - a) → (obj a ⟶ obj b))
    (add : ∀ a b x y hx hy, act a b (x + y) (add_mem hx hy) = act a b x hx + act a b y hy) (one : ∀ a h, act a a 1 h = 𝟙 _)
    (mul : ∀ a b c x y hx hy h, act a c (y * x) h = act a b x hx ≫ act b c y hy) : GrMod 𝒜 C where
  obj := obj
  act a b := .mk' (fun x => act a b (DirectSum.decompose 𝒜 x (b - a)) (SetLike.coe_mem _)) fun x y => by simp [← add]
  act_of_ne {g a b x} hx h := by
    simpa [DirectSum.decompose_of_mem_ne 𝒜 hx (mt eq_sub_iff_add_eq.1 h)] using add a b 0 0 (zero_mem _) (zero_mem _)
  act_one a := by
    simp only [AddMonoidHom.mk'_apply, DirectSum.decompose_of_mem_same 𝒜 (sub_self a ▸ SetLike.one_mem_graded 𝒜), one]
  act_mul {g a b x} c y hx h := by
    obtain rfl := eq_sub_of_add_eq h
    have := DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (a := y) (i := c - b) hx
    rw [sub_add_sub_cancel] at this
    simp only [AddMonoidHom.mk'_apply, this, DirectSum.decompose_of_mem_same 𝒜 hx]; exact mul ..

theorem mk'_act {obj : G → C} {act add one mul} {a b : G} {x : B} (hx : x ∈ 𝒜 (b - a)) :
    (mk' (𝒜 := 𝒜) obj act add one mul).act a b x = act a b x hx := by
  simp only [AddMonoidHom.mk'_apply, DirectSum.decompose_of_mem_same 𝒜 hx]

theorem ext_degree {M : Type*} [AddCommGroup M] (𝒜 : G → σ) [GradedRing 𝒜] (a b : G) {f f' : B →+ M}
    (ne : ∀ g, ∀ x ∈ 𝒜 g, g + a ≠ b → f x = f' x) (h : ∀ x ∈ 𝒜 (b - a), f x = f' x) (x : B) : f x = f' x := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous g x =>
    by_cases e : g + a = b
    · exact h _ (eq_sub_of_add_eq e ▸ x.2)
    · exact ne _ _ x.2 e

@[simps] def homMk (app : ∀ a, E.obj a ⟶ F.obj a) (h : ∀ a b, ∀ x ∈ 𝒜 (b - a), E.act a b x ≫ app b = app a ≫ F.act a b x) : E ⟶ F :=
  ⟨app, fun a b => ext_degree 𝒜 a b (f := (Preadditive.rightComp _ (app b)).comp (E.act a b))
    (f' := (Preadditive.leftComp _ (app a)).comp (F.act a b)) (fun g x hx e => by simp [E.act_of_ne hx e, F.act_of_ne hx e]) (h a b)⟩

theorem act_decompose (E : GrMod 𝒜 C) (a b : G) (x : B) : E.act a b (DirectSum.decompose 𝒜 x (b - a)) = E.act a b x :=
  ext_degree 𝒜 a b (f := (E.act a b).comp (GradedRing.proj 𝒜 (b - a)))
    (fun g x hx e => by simp [E.act_of_ne hx e, DirectSum.decompose_of_mem_ne 𝒜 hx (mt eq_sub_iff_add_eq.1 e)])
    (fun x hx => by simp [DirectSum.decompose_of_mem_same 𝒜 hx]) x

@[reassoc] theorem act_comp (E : GrMod 𝒜 C) {a b : G} {x : B} (hx : x ∈ 𝒜 (b - a)) (c : G) (y : B) :
    E.act a b x ≫ E.act b c y = E.act a c (y * x) := (E.act_mul c y hx (sub_add_cancel ..)).symm

@[reassoc] theorem act_comp' (E : GrMod 𝒜 C) {b c : G} {y : B} (hy : y ∈ 𝒜 (c - b)) (a : G) (x : B) :
    E.act a b x ≫ E.act b c y = E.act a c (y * x) :=
  ext_degree 𝒜 a b (f := (Preadditive.rightComp _ (E.act b c y)).comp (E.act a b)) (f' := (E.act a c).comp (.mulLeft y))
    (fun g x hx e => by simp [E.act_of_ne hx e, E.act_of_ne (a := a) (b := c) (SetLike.mul_mem_graded hy hx) (by grind)])
    (fun x hx => E.act_comp hx c y) x

section
variable {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'}
  [GradedRing 𝒜'] (d : G' →+ G) (φ : B' →+* B) (hφ : ∀ g, ∀ x ∈ 𝒜' g, φ x ∈ 𝒜 (d g))

abbrev restrict (E : GrMod 𝒜 C) : GrMod 𝒜' C :=
  mk' (fun a => E.obj (d a)) (fun a b x _ => E.act _ _ (φ x)) (by simp) (by simp) fun a b c x y hx _ _ => by
    rw [map_mul, E.act_comp (map_sub d b a ▸ hφ _ _ hx)]

theorem restrict_act (E : GrMod 𝒜 C) {a b : G'} {x : B'} (hx : x ∈ 𝒜' (b - a)) :
    (E.restrict d φ hφ).act a b x = E.act (d a) (d b) (φ x) := by
  simp only [AddMonoidHom.mk'_apply, DirectSum.decompose_of_mem_same 𝒜' hx]

variable (C) in
abbrev restrictF : GrMod 𝒜 C ⥤ GrMod 𝒜' C where
  obj E := E.restrict d φ hφ
  map f := ⟨fun a => f.app _, fun a b x => f.comm ..⟩

instance : (restrictF C d φ hφ).Additive where
end

end GrMod
end
end RamanujanBound
