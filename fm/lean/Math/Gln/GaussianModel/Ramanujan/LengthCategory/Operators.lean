import Gln.GaussianModel.Ramanujan.LengthCategory.Product

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits

structure Ops (𝔅 : Type*) (C : Type*) [Category C] where
  obj : C
  e : 𝔅 → (obj ⟶ obj)

namespace Ops
variable {𝔅 C J A : Type*} [Category C] [Category J] [Category A] {U V W : Ops 𝔅 C}

@[ext] structure Hom (U V : Ops 𝔅 C) where
  f : U.obj ⟶ V.obj
  comm (B : 𝔅) : U.e B ≫ f = f ≫ V.e B

attribute [reassoc] Hom.comm

instance instCategory : Category (Ops 𝔅 C) where
  Hom := Hom
  id U := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.f ≫ g.f, fun B => by rw [f.comm_assoc, g.comm, Category.assoc]⟩

@[ext] theorem hom_ext {f g : U ⟶ V} (h : f.f = g.f) : f = g := Hom.ext h
@[simp] theorem id_f (U : Ops 𝔅 C) : Hom.f (𝟙 U) = 𝟙 U.obj := rfl
@[simp] theorem comp_f (f : U ⟶ V) (g : V ⟶ W) : (f ≫ g).f = f.f ≫ g.f := rfl

variable (𝔅 C) in
@[reducible] def forget : Ops 𝔅 C ⥤ C where
  obj := obj
  map := Hom.f

instance : (forget 𝔅 C).Faithful := ⟨fun h => hom_ext h⟩

@[simps] def isoMk (i : U.obj ≅ V.obj) (h : ∀ B, U.e B ≫ i.hom = i.hom ≫ V.e B) : U ≅ V where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, fun B => by simp [← cancel_mono i.hom, h]⟩

instance : (forget 𝔅 C).ReflectsIsomorphisms := ⟨fun f (_ : IsIso f.f) => (isoMk (asIso f.f) f.comm).isIso_hom⟩

@[reducible] def lift (F : A ⥤ C) (e : 𝔅 → (F ⟶ F)) : A ⥤ Ops 𝔅 C where
  obj X := ⟨F.obj X, fun B => (e B).app X⟩
  map f := ⟨F.map f, fun B => ((e B).naturality f).symm⟩

section
variable {F : J ⥤ Ops 𝔅 C}

variable (F) in
@[simps] def nat (B : 𝔅) : F ⋙ forget 𝔅 C ⟶ F ⋙ forget 𝔅 C := ⟨fun j => (F.obj j).e B, fun _ _ f => ((F.map f).comm B).symm⟩

def isLimit {c : Cone F} (h : IsLimit ((forget 𝔅 C).mapCone c)) : IsLimit c :=
  .ofFaithful _ h (fun s => ⟨h.lift ((forget 𝔅 C).mapCone s), fun B => h.hom_ext fun j => by
    have k (l : s.pt.obj ⟶ c.pt.obj) (p : c.pt ⟶ F.obj j) (q : s.pt ⟶ F.obj j) (w : l ≫ p.f = q.f) :
      (s.pt.e B ≫ l) ≫ p.f = (l ≫ c.pt.e B) ≫ p.f := by rw [Category.assoc, Category.assoc, w, p.comm, q.comm, reassoc_of% w]
    exact k _ (c.π.app j) (s.π.app j) (h.fac ((forget 𝔅 C).mapCone s) j)⟩) fun _ => rfl

def isColimit {c : Cocone F} (h : IsColimit ((forget 𝔅 C).mapCocone c)) : IsColimit c :=
  .ofFaithful _ h (fun s => ⟨h.desc ((forget 𝔅 C).mapCocone s), fun B => h.hom_ext fun j => by
    have k (l : c.pt.obj ⟶ s.pt.obj) (p : F.obj j ⟶ c.pt) (q : F.obj j ⟶ s.pt) (w : p.f ≫ l = q.f) :
      p.f ≫ c.pt.e B ≫ l = p.f ≫ l ≫ s.pt.e B := by rw [← p.comm_assoc, w, reassoc_of% w, q.comm]
    exact k _ (c.ι.app j) (s.ι.app j) (h.fac ((forget 𝔅 C).mapCocone s) j)⟩) fun _ => rfl

instance : ReflectsLimitsOfShape J (forget 𝔅 C) := ⟨⟨fun h => ⟨isLimit h⟩⟩⟩
instance : ReflectsColimitsOfShape J (forget 𝔅 C) := ⟨⟨fun h => ⟨isColimit h⟩⟩⟩

variable (F)

def limitCone [HasLimitsOfShape J C] : LimitCone F :=
  ⟨⟨⟨limit (F ⋙ forget 𝔅 C), fun B => limMap (nat F B)⟩, fun j => ⟨limit.π (F ⋙ forget 𝔅 C) j, fun B => limMap_π (nat F B) j⟩,
    fun _ _ f => hom_ext ((limit.cone (F ⋙ forget 𝔅 C)).π.naturality f)⟩, isLimit (limit.isLimit (F ⋙ forget 𝔅 C))⟩

def colimitCocone [HasColimitsOfShape J C] : ColimitCocone F :=
  ⟨⟨⟨colimit (F ⋙ forget 𝔅 C), fun B => colimMap (nat F B)⟩, fun j => ⟨colimit.ι (F ⋙ forget 𝔅 C) j, fun B => (ι_colimMap (nat F B) j).symm⟩,
    fun _ _ f => hom_ext ((colimit.cocone (F ⋙ forget 𝔅 C)).ι.naturality f)⟩, isColimit (colimit.isColimit (F ⋙ forget 𝔅 C))⟩

instance [HasLimitsOfShape J C] : HasLimitsOfShape J (Ops 𝔅 C) := ⟨fun F => .mk (limitCone F)⟩
instance [HasColimitsOfShape J C] : HasColimitsOfShape J (Ops 𝔅 C) := ⟨fun F => .mk (colimitCocone F)⟩

instance preservesLimits [HasLimitsOfShape J C] : PreservesLimitsOfShape J (forget 𝔅 C) :=
  ⟨fun {F} => preservesLimit_of_preserves_limit_cone (limitCone F).isLimit (limit.isLimit (F ⋙ forget 𝔅 C))⟩

instance preservesColimits [HasColimitsOfShape J C] : PreservesColimitsOfShape J (forget 𝔅 C) :=
  ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone (colimitCocone F).isColimit (colimit.isColimit (F ⋙ forget 𝔅 C))⟩
end

variable [Abelian C] {R : Type*} [Semiring R] [Linear R C]

instance : HasFiniteLimits (Ops 𝔅 C) := ⟨fun _ => inferInstance⟩
instance : HasFiniteColimits (Ops 𝔅 C) := ⟨fun _ => inferInstance⟩
instance : PreservesFiniteLimits (forget 𝔅 C) := ⟨fun _ _ _ => preservesLimits⟩
instance : PreservesFiniteColimits (forget 𝔅 C) := ⟨fun _ _ _ => preservesColimits⟩

instance : Zero (U ⟶ V) := ⟨0, by simp⟩
instance : Add (U ⟶ V) := ⟨fun f g => ⟨f.f + g.f, by simp [Hom.comm]⟩⟩
instance : Neg (U ⟶ V) := ⟨fun f => ⟨-f.f, by simp [Hom.comm]⟩⟩
instance : Sub (U ⟶ V) := ⟨fun f g => ⟨f.f - g.f, by simp [Hom.comm]⟩⟩
instance : SMul R (U ⟶ V) := ⟨fun r f => ⟨r • f.f, by simp [Hom.comm]⟩⟩

@[simp] theorem zero_f : (0 : U ⟶ V).f = 0 := rfl
@[simp] theorem add_f (f g : U ⟶ V) : (f + g).f = f.f + g.f := rfl
@[simp] theorem neg_f (f : U ⟶ V) : (-f).f = -f.f := rfl
@[simp] theorem sub_f (f g : U ⟶ V) : (f - g).f = f.f - g.f := rfl
@[simp] theorem smul_f (r : R) (f : U ⟶ V) : (r • f).f = r • f.f := rfl

instance preadditive : Preadditive (Ops 𝔅 C) where
  homGroup U V := Function.Injective.addCommGroup (fun f : U ⟶ V => f.f) (fun _ _ => hom_ext) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance : (forget 𝔅 C).Additive := ⟨rfl⟩

instance : Abelian (Ops 𝔅 C) where
  toPreadditive := preadditive
  __ := abelianOfFunctors (fun _ : Unit => forget 𝔅 C) fun f h => have := h (); isIso_of_reflects_iso f (forget 𝔅 C)

instance instLinear : Linear R (Ops 𝔅 C) where
  homModule U V := Function.Injective.module R (forget 𝔅 C).mapAddHom (fun _ _ => hom_ext) fun _ _ => rfl

instance : (forget 𝔅 C).Linear R := ⟨fun _ _ => rfl⟩
instance (f : U ⟶ V) [Mono f] : Mono f.f := (forget 𝔅 C).map_mono f
instance (f : U ⟶ V) [Epi f] : Epi f.f := (forget 𝔅 C).map_epi f

theorem exact_iff (S : ShortComplex (Ops 𝔅 C)) : S.Exact ↔ (S.map (forget 𝔅 C)).Exact := (S.exact_map_iff_of_faithful _).symm

theorem shortExact_iff (S : ShortComplex (Ops 𝔅 C)) : S.ShortExact ↔ (S.map (forget 𝔅 C)).ShortExact :=
  ⟨(·.map_of_exact _), fun h => .mk' ((exact_iff S).2 h.exact) ((forget 𝔅 C).mono_of_mono_map h.mono_f) ((forget 𝔅 C).epi_of_epi_map h.epi_g)⟩

instance [Preadditive A] (F : A ⥤ C) [F.Additive] (e : 𝔅 → (F ⟶ F)) : (lift F e).Additive := ⟨hom_ext F.map_add⟩

instance [SemiLength C] : SemiLength (Ops 𝔅 C) := .comap (forget 𝔅 C)
instance [Length C] : Length (Ops 𝔅 C) := ⟨fun {U} h => (IsZero.iff_id_eq_zero _).2 (hom_ext ((isZero_of_len (X := U.obj) h).eq_of_src ..))⟩
theorem len_eq [SemiLength C] (U : Ops 𝔅 C) : len U = len U.obj := rfl
instance [SemiLength C] : Scales (forget 𝔅 C) 1 := ⟨fun _ => (one_mul _).symm⟩
theorem rank_eq [SemiLength C] (f : U ⟶ V) : rank f = rank f.f := (rank_map_eq_len (forget 𝔅 C) f).symm

end Ops
end RamanujanBound
