import Gln.GaussianModel.Ramanujan.Sheaf.Defs
import Gln.GaussianModel.Ramanujan.LengthCategory.Product

namespace RamanujanBound.GrMod
open CategoryTheory Limits
noncomputable section
universe v u

variable {G B σ : Type} [AddCommGroup G] [Ring B] [SetLike σ B] {𝒜 : G → σ} {C D J A : Type*} [Category C] [Category D] [Category J] [Category A]

section
variable [Preadditive C] {E F : GrMod 𝒜 C} {K : J ⥤ GrMod 𝒜 C}

instance (f : E ⟶ F) [IsIso f] (a) : IsIso (f.app a) := (eval 𝒜 C a).map_isIso f

theorem isIso_iff (f : E ⟶ F) : IsIso f ↔ ∀ a, IsIso (f.app a) :=
  ⟨fun _ _ => inferInstance, fun _ => (isoMk (fun a => asIso (f.app a)) f.comm).isIso_hom⟩

theorem isZero_iff : IsZero E ↔ ∀ a, IsZero (E.obj a) := by simp [IsZero.iff_id_eq_zero, GrMod.hom_ext_iff]

@[simp] theorem inv_app (f : E ⟶ F) [IsIso f] (a) : (inv f).app a = inv (f.app a) := (eval 𝒜 C a).map_inv f
@[reassoc (attr := simp)] theorem hom_inv_app (e : E ≅ F) (a) : e.hom.app a ≫ e.inv.app a = 𝟙 _ := congr_app e.hom_inv_id a
@[reassoc (attr := simp)] theorem inv_hom_app (e : E ≅ F) (a) : e.inv.app a ≫ e.hom.app a = 𝟙 _ := congr_app e.inv_hom_id a

variable (K) in
abbrev flip : GrMod 𝒜 (J ⥤ C) where
  obj a := K ⋙ eval 𝒜 C a
  act a b := .mk' (fun x => ⟨fun j => (K.obj j).act a b x, fun _ _ f => ((K.map f).comm ..).symm⟩) fun x y => by ext; simp
  act_of_ne hx h := by ext j; exact (K.obj j).act_of_ne hx h
  act_one a := by ext j; exact (K.obj j).act_one a
  act_mul c y hx h := by ext j; exact (K.obj j).act_mul c y hx h

abbrev unflip (E : GrMod 𝒜 (J ⥤ C)) : J ⥤ GrMod 𝒜 C where
  obj j := E.map ((evaluation J C).obj j)
  map f := ⟨fun a => (E.obj a).map f, fun a b x => ((E.act a b x).naturality f).symm⟩

def isLimit {c : Cone K} (h : ∀ a, IsLimit ((eval 𝒜 C a).mapCone c)) : IsLimit c where
  lift s := ⟨fun a => (h a).lift ((eval 𝒜 C a).mapCone s), fun a b x => (h b).hom_ext fun j => by
    have k (l : ∀ a, s.pt.obj a ⟶ c.pt.obj a) (p : c.pt ⟶ K.obj j) (q : s.pt ⟶ K.obj j) (w : ∀ a, l a ≫ p.app a = q.app a) :
      (s.pt.act a b x ≫ l b) ≫ p.app b = (l a ≫ c.pt.act a b x) ≫ p.app b := by
      rw [Category.assoc, Category.assoc, p.comm, w, reassoc_of% w, q.comm]
    exact k (fun a => (h a).lift ((eval 𝒜 C a).mapCone s)) (c.π.app j) (s.π.app j) fun a => (h a).fac ((eval 𝒜 C a).mapCone s) j⟩
  fac s j := hom_ext fun a => (h a).fac ((eval 𝒜 C a).mapCone s) j
  uniq s m w := hom_ext fun a => (h a).uniq ((eval 𝒜 C a).mapCone s) _ fun j => congr_app (w j) a

def isColimit {c : Cocone K} (h : ∀ a, IsColimit ((eval 𝒜 C a).mapCocone c)) : IsColimit c where
  desc s := ⟨fun a => (h a).desc ((eval 𝒜 C a).mapCocone s), fun a b x => (h a).hom_ext fun j => by
    have k (l : ∀ a, c.pt.obj a ⟶ s.pt.obj a) (p : K.obj j ⟶ c.pt) (q : K.obj j ⟶ s.pt) (w : ∀ a, p.app a ≫ l a = q.app a) :
      p.app a ≫ c.pt.act a b x ≫ l b = p.app a ≫ l a ≫ s.pt.act a b x := by rw [← p.comm_assoc, w, reassoc_of% w, q.comm]
    exact k (fun a => (h a).desc ((eval 𝒜 C a).mapCocone s)) (c.ι.app j) (s.ι.app j) fun a => (h a).fac ((eval 𝒜 C a).mapCocone s) j⟩
  fac s j := hom_ext fun a => (h a).fac ((eval 𝒜 C a).mapCocone s) j
  uniq s m w := hom_ext fun a => (h a).uniq ((eval 𝒜 C a).mapCocone s) _ fun j => congr_app (w j) a

variable (K) in
def limitCone [HasLimitsOfShape J C] : LimitCone K :=
  haveI : (lim (J := J) (C := C)).Additive := ⟨limit.hom_ext fun j => by simp [lim]⟩
  ⟨⟨(flip K).map lim, fun j => ⟨fun a => limit.π (K ⋙ eval 𝒜 C a) j, fun a b x => limMap_π ((flip K).act a b x) j⟩,
    fun _ _ f => hom_ext fun a => (limit.cone (K ⋙ eval 𝒜 C a)).π.naturality f⟩, isLimit fun a => limit.isLimit (K ⋙ eval 𝒜 C a)⟩

variable (K) in
def colimitCocone [HasColimitsOfShape J C] : ColimitCocone K :=
  haveI : (colim (J := J) (C := C)).Additive := ⟨colimit.hom_ext fun j => by simp [colim]⟩
  ⟨⟨(flip K).map colim, fun j => ⟨fun a => colimit.ι (K ⋙ eval 𝒜 C a) j, fun a b x => (ι_colimMap ((flip K).act a b x) j).symm⟩,
    fun _ _ f => hom_ext fun a => (colimit.cocone (K ⋙ eval 𝒜 C a)).ι.naturality f⟩, isColimit fun a => colimit.isColimit (K ⋙ eval 𝒜 C a)⟩

instance [HasLimitsOfShape J C] : HasLimitsOfShape J (GrMod 𝒜 C) := ⟨fun K => .mk (limitCone K)⟩
instance [HasColimitsOfShape J C] : HasColimitsOfShape J (GrMod 𝒜 C) := ⟨fun K => .mk (colimitCocone K)⟩
instance [HasLimitsOfSize.{v, u} C] : HasLimitsOfSize.{v, u} (GrMod 𝒜 C) where
instance [HasColimitsOfSize.{v, u} C] : HasColimitsOfSize.{v, u} (GrMod 𝒜 C) where

instance preservesLimits [HasLimitsOfShape J C] (a) : PreservesLimitsOfShape J (eval 𝒜 C a) :=
  ⟨fun {K} => preservesLimit_of_preserves_limit_cone (limitCone K).isLimit (limit.isLimit (K ⋙ eval 𝒜 C a))⟩

instance preservesColimits [HasColimitsOfShape J C] (a) : PreservesColimitsOfShape J (eval 𝒜 C a) :=
  ⟨fun {K} => preservesColimit_of_preserves_colimit_cocone (colimitCocone K).isColimit (colimit.isColimit (K ⋙ eval 𝒜 C a))⟩

theorem preservesFiniteLimits (T : A ⥤ GrMod 𝒜 C) (h : ∀ a, PreservesFiniteLimits (T ⋙ eval 𝒜 C a)) : PreservesFiniteLimits T :=
  ⟨fun _ _ _ => ⟨⟨fun l => ⟨isLimit fun a => isLimitOfPreserves (T ⋙ eval 𝒜 C a) l⟩⟩⟩⟩

theorem preservesFiniteColimits (T : A ⥤ GrMod 𝒜 C) (h : ∀ a, PreservesFiniteColimits (T ⋙ eval 𝒜 C a)) : PreservesFiniteColimits T :=
  ⟨fun _ _ _ => ⟨⟨fun l => ⟨isColimit fun a => isColimitOfPreserves (T ⋙ eval 𝒜 C a) l⟩⟩⟩⟩

variable [Preadditive D] {T T' : C ⥤ D} [T.Additive] [T'.Additive]

@[simps] def mapNat (E : GrMod 𝒜 C) (τ : T ⟶ T') : E.map T ⟶ E.map T' := ⟨fun a => τ.app _, fun a b x => τ.naturality _⟩

variable (𝒜) in
@[simps] def mapFNat (τ : T ⟶ T') : mapCoefficientsFunctor 𝒜 T ⟶ mapCoefficientsFunctor 𝒜 T' := ⟨fun E => E.mapNat τ, fun _ _ _ => hom_ext fun _ => τ.naturality _⟩
end

variable [Abelian C] [Abelian D] {E F : GrMod 𝒜 C}

instance : HasFiniteLimits (GrMod 𝒜 C) := ⟨fun _ => inferInstance⟩
instance : HasFiniteColimits (GrMod 𝒜 C) := ⟨fun _ => inferInstance⟩
instance (a) : PreservesFiniteLimits (eval 𝒜 C a) := ⟨fun _ _ _ => preservesLimits a⟩
instance (a) : PreservesFiniteColimits (eval 𝒜 C a) := ⟨fun _ _ _ => preservesColimits a⟩

instance : Abelian (GrMod 𝒜 C) where
  toPreadditive := instPreadditive
  __ := abelianOfFunctors (eval 𝒜 C) fun f => (isIso_iff f).2

instance (f : E ⟶ F) [Mono f] (a) : Mono (f.app a) := (eval 𝒜 C a).map_mono f
instance (f : E ⟶ F) [Epi f] (a) : Epi (f.app a) := (eval 𝒜 C a).map_epi f

theorem mono_iff (f : E ⟶ F) : Mono f ↔ ∀ a, Mono (f.app a) :=
  ⟨fun _ _ => inferInstance, fun _ => ⟨fun _ _ h => hom_ext fun a => (cancel_mono _).1 (congr_app h a)⟩⟩

theorem epi_iff (f : E ⟶ F) : Epi f ↔ ∀ a, Epi (f.app a) :=
  ⟨fun _ _ => inferInstance, fun _ => ⟨fun _ _ h => hom_ext fun a => (cancel_epi _).1 (congr_app h a)⟩⟩

theorem exact_iff (S : ShortComplex (GrMod 𝒜 C)) : S.Exact ↔ ∀ a, (S.map (eval 𝒜 C a)).Exact := by
  simp only [ShortComplex.exact_iff_isZero_homology, isZero_iff, (S.mapHomologyIso _).isZero_iff]

theorem shortExact_iff (S : ShortComplex (GrMod 𝒜 C)) : S.ShortExact ↔ ∀ a, (S.map (eval 𝒜 C a)).ShortExact :=
  ⟨fun h _ => h.map_of_exact _, fun h =>
    .mk' ((exact_iff S).2 fun a => (h a).exact) ((mono_iff _).2 fun a => (h a).mono_f) ((epi_iff _).2 fun a => (h a).epi_g)⟩

instance (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] : PreservesFiniteLimits (mapCoefficientsFunctor 𝒜 T) :=
  preservesFiniteLimits _ fun a => comp_preservesFiniteLimits (eval 𝒜 C a) T

instance (T : C ⥤ D) [T.Additive] [PreservesFiniteColimits T] : PreservesFiniteColimits (mapCoefficientsFunctor 𝒜 T) :=
  preservesFiniteColimits _ fun a => comp_preservesFiniteColimits (eval 𝒜 C a) T

instance (T : C ⥤ D) [T.Additive] [T.Faithful] : (mapCoefficientsFunctor 𝒜 T).Faithful := ⟨fun h => hom_ext fun a => T.map_injective (congr_app h a)⟩

instance (g) : PreservesFiniteLimits (twistF 𝒜 C g) := preservesFiniteLimits _ fun a => (inferInstance : PreservesFiniteLimits (eval 𝒜 C (a + g)))

instance (g) : PreservesFiniteColimits (twistF 𝒜 C g) :=
  preservesFiniteColimits _ fun a => (inferInstance : PreservesFiniteColimits (eval 𝒜 C (a + g)))

variable [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜] {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B']
  [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜'] (d : G' →+ G) (φ : B' →+* B) (hφ : ∀ g, ∀ x ∈ 𝒜' g, φ x ∈ 𝒜 (d g))

instance : PreservesFiniteLimits (restrictF C d φ hφ) := preservesFiniteLimits _ fun a => (inferInstance : PreservesFiniteLimits (eval 𝒜 C (d a)))

instance : PreservesFiniteColimits (restrictF C d φ hφ) :=
  preservesFiniteColimits _ fun a => (inferInstance : PreservesFiniteColimits (eval 𝒜 C (d a)))

end
end RamanujanBound.GrMod
