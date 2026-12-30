import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.TorsionModules
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.TensorProduct

noncomputable section

namespace SteinbergForms.Lifting.Nets
open CategoryTheory Limits RamanujanBound Finset Degrees Function

variable {ι ι₁ ι₂ κ κ₁ κ₂ : Type} [Fintype κ] [DecidableEq κ] [DecidableEq κ₁] [DecidableEq κ₂] {n : ℕ} {A : Nets κ n} {A₁ : Nets κ₁ n} {A₂ : Nets κ₂ n}
  {C D : Type*} [Category* C] [Category* D]

abbrev TorsCat (S : ι → A.Parts) (C : Type*) [Category* C] [Preadditive C] := (Tors (C := C) S).FullSubcategory

@[reducible] def TorsCat.map (S : ι → A.Parts) [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] : TorsCat S C ⥤ TorsCat S D :=
  (Tors S).lift ((Tors S).ι ⋙ Mod.mapFunctor _ F) fun N => N.2.map F

instance (S : ι → A.Parts) [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] : (TorsCat.map S F).Additive :=
  ⟨ObjectProperty.hom_ext _ (Mod.mapFunctor _ F).map_add⟩

structure IsNearlyExact [Abelian C] [SemiLength C] [Abelian D] [SemiLength D] {S : ι → A.Parts} (W : ℕ) (Φ : TorsCat S C ⥤ D) : Prop where
  len_le (N) : len (Φ.obj N) ≤ W * A.size W N.obj
  short {M N P : TorsCat S C} {u : M ⟶ N} {v : N ⟶ P} : Mod.IsShort u.hom v.hom → shortError (Φ.map u) (Φ.map v) ≤ W * (A.defect W M.obj + A.defect W P.obj)

structure IsTower [Abelian C] [SemiLength C] [Abelian D] [SemiLength D] {S : ι → A.Parts} (ν : Sides ι κ) (W : ℕ) (Φ : TorsCat S C ⥤ D) : Prop
    extends IsNearlyExact W Φ where
  side {N : TorsCat S C} {p : ι → Bool} : (∀ i, N.obj.Kills ((S i).ideal (p i))) → |len (Φ.obj N) - ν p fun a => len (N.obj.obj a)| ≤ W * A.defect W N.obj

structure Splitting (S₁ : ι₁ → A₁.Parts) (S₂ : ι₂ → A₂.Parts) (S : ι → A.Parts) (d₁ : (κ₁ → ℕ) →+ κ → ℕ) (d₂ : (κ₂ → ℕ) →+ κ → ℕ) (σ₁ : ι₁ → ι)
    (σ₂ : ι₂ → ι) where
  left : A₁.Hom A d₁ 1
  right : A₂.Hom A d₂ 1
  comm (s t) : Commute (left.φ s) (right.φ t)
  keeps₁ (i) : left.Keeps (S₁ i) (S (σ₁ i))
  keeps₂ (i) : right.Keeps (S₂ i) (S (σ₂ i))

namespace Splitting
variable {S₁ : ι₁ → A₁.Parts} {S₂ : ι₂ → A₂.Parts} {S : ι → A.Parts} {d₁ : (κ₁ → ℕ) →+ κ → ℕ} {d₂ : (κ₂ → ℕ) →+ κ → ℕ} {σ₁ : ι₁ → ι} {σ₂ : ι₂ → ι}
  (s : Splitting S₁ S₂ S d₁ d₂ σ₁ σ₂) [Preadditive C] (N : TorsCat S C)

@[reducible] def slice (b : κ₂ → ℕ) : TorsCat S C ⥤ TorsCat S₁ C where
  obj N := ⟨(s.left.res (d₂ b)).obj N.obj, fun i => (s.keeps₁ i).torsion (N.2 _) _⟩
  map u := ObjectProperty.homMk ((s.left.res _).map u.hom)

theorem mem {b c t} (h : t ∈ A₂.hom b c) (a) : s.right.φ t ∈ A.hom (d₂ b + a) (d₂ c + a) := by simpa only [add_comm a] using s.right.mem_hom a h

abbrev curry : A₂.Mod (TorsCat S₁ C) :=
  .ofPartial (fun b => (s.slice b).obj N) (fun _ _ t h => ObjectProperty.homMk ⟨fun _ => N.obj.act _ _ (s.right.φ t), fun m =>
      N.obj.act_comm (s.comm ..) (s.left.mem_hom _ m) (s.mem h _) (s.mem h _) (s.left.mem_hom _ m)⟩)
    (fun _ => ObjectProperty.hom_ext _ (Mod.hom_ext fun _ => (congrArg (N.obj.act _ _) s.right.φ.map_one).trans (N.obj.act_one _)))
    (fun h k => ObjectProperty.hom_ext _ (Mod.hom_ext fun _ => (congrArg (N.obj.act _ _) (s.right.φ.map_add ..)).trans (N.obj.act_add (s.mem h _) (s.mem k _))))
    fun h k => ObjectProperty.hom_ext _ (Mod.hom_ext fun _ => (congrArg (N.obj.act _ _) (s.right.φ.map_mul ..)).trans (N.obj.act_mul (s.mem h _) (s.mem k _)))

theorem curry_act {b c t} (h : t ∈ A₂.hom b c) (a) : ((s.curry N).act b c t).hom.app a = N.obj.act _ _ (s.right.φ t) := by simp [h]

abbrev curryMap {M N : TorsCat S C} (u : M ⟶ N) : s.curry M ⟶ s.curry N :=
  ⟨fun b => (s.slice b).map u, fun h => ObjectProperty.hom_ext _ (Mod.hom_ext fun a =>
    (s.curry_act M h a =≫ _).trans ((u.hom.comm (s.mem h _)).trans (_ ≫= s.curry_act N h a).symm))⟩

def curryIso [Preadditive D] (F : C ⥤ D) [F.Additive] : s.curry ((TorsCat.map S F).obj N) ≅ (s.curry N).map (TorsCat.map S₁ F) :=
  Mod.isoMk (fun _ => .refl _) fun {b c t} h =>
    have : (s.curry ((TorsCat.map S F).obj N)).act b c t = (TorsCat.map S₁ F).map ((s.curry N).act b c t) :=
      ObjectProperty.hom_ext _ <| Mod.hom_ext fun a => (s.curry_act _ h a).trans (congrArg F.map (s.curry_act N h a)).symm
    (Category.comp_id _).trans (this.trans (Category.id_comp _).symm)

theorem curry_zero {b c t} (h : t ∈ A₂.hom b c) (z : ∀ a, ((s.right.res a).obj N.obj).act b c t = 0) : (s.curry N).act b c t = 0 :=
  ObjectProperty.hom_ext _ (Mod.hom_ext fun a => (s.curry_act N h a).trans (show N.obj.act (d₂ b + d₁ a) (d₂ c + d₁ a) _ = 0 by
    rw [add_comm (d₂ b), add_comm (d₂ c)]; exact z _))

theorem tors_curry : Tors S₂ (s.curry N) := fun i => ((s.keeps₂ i).depth (N.2 _)).imp fun k z b => s.curry_zero N ((S₂ i).pow_hom k b) fun _ => z _

end Splitting

def pi.splitting [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {A : ι → Nets κ n} (S : ∀ i, (A i).Parts)
    {f : ι₁ → ι} {g : ι₂ → ι} (h : Injective (Sum.elim f g)) : Splitting (fun i => pi.parts (A := fun i => A (f i)) (S (f i)))
      (fun i => pi.parts (A := fun i => A (g i)) (S (g i))) (fun i => pi.parts (S i)) (pi.push f) (pi.push g) f g :=
  have p : Injective f := h.comp Sum.inl_injective
  have q : Injective g := h.comp Sum.inr_injective
  ⟨pi.hom A p, pi.hom A q, pi.hom_comm A p q fun _ _ => h.ne Sum.inl_ne_inr, fun _ => pi.hom_keeps A p _, fun _ => pi.hom_keeps A q _⟩

end SteinbergForms.Lifting.Nets
