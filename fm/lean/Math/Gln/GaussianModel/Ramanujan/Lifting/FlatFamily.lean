import Gln.GaussianModel.Ramanujan.Lifting.DeFinetti

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits
open scoped PowerSeries

variable {k : Type} [Field k]

variable (k) in
abbrev ϖ : k⟦X⟧ := PowerSeries.X

instance (C : Cat k⟦X⟧) : Linear k C where
  homModule _ _ := .compHom _ (algebraMap k k⟦X⟧)
  smul_comp _ _ _ c := Linear.smul_comp _ _ _ (algebraMap k k⟦X⟧ c)
  comp_smul _ _ _ f c := Linear.comp_smul _ _ _ f (algebraMap k k⟦X⟧ c)

abbrev Cat.toLen (C : Cat k⟦X⟧) : LenCat k := .of C

abbrev IsLen.functor {T C : Cat k⟦X⟧} {F : T ⥤ C} {c : ℝ} (h : IsLen F c) : LenFunctor k T.toLen C.toLen c :=
  ⟨F, h.additive, ⟨fun f _ => h.linear.map_smul f _⟩, h.preserves.1, h.preserves.2, ⟨h.len_obj⟩⟩

def Thin {T : Cat k⟦X⟧} (U : T) : Prop := ϖ k • 𝟙 U = 0

theorem Thin.map {T C : Cat k⟦X⟧} {U : T} (h : Thin U) (F : T ⥤ C) [F.Additive] [F.Linear k⟦X⟧] : Thin (F.obj U) := by
  simpa [Thin] using F.congr_map h

theorem Thin.smul {T : Cat k⟦X⟧} {U V : T} (h : Thin U) (a : k⟦X⟧) (f : U ⟶ V) : a • f = algebraMap k k⟦X⟧ a.constantCoeff • f := by
  have : ϖ k • f = 0 := by simpa using h =≫ f
  conv_lhs => rw [a.eq_shift_mul_X_add_const, add_smul, mul_smul, this, smul_zero, zero_add]
  rfl

def Tors (C : LenCat k) : Cat k⟦X⟧ := .of (Act k (ϖ k) C)

namespace Tors
variable {C D : LenCat k} {U V : Tors C}

theorem exists_pow (U : Tors C) : ∃ d : ℕ, ϖ k ^ d • 𝟙 U = 0 := Act.exists_pow U

@[elab_as_elim] theorem induction {P : Tors C → Prop} (base : ∀ U, Thin U → P U)
    (step : ∀ {U V W} (f : U ⟶ V) (g : V ⟶ W), Short f g → P U → P W → P V) (U : Tors C) : P U :=
  torsion_induction (ϖ k) base (fun _ h => step _ _ (short_of h)) (exists_pow U)

variable (C) in
def forget : LenFunctor k (Tors C) C 1 :=
  ⟨Act.forget k (ϖ k) C, ⟨rfl⟩, ⟨fun f c => Act.scalar_f c f⟩, (inferInstance : PreservesFiniteLimits (Act.forget k (ϖ k) C)),
    (inferInstance : PreservesFiniteColimits (Act.forget k (ϖ k) C)), ⟨fun _ => (one_mul _).symm⟩⟩

def triv₀ : C ⥤ Act k (ϖ k) C where
  obj W := ⟨⟨W, fun a => a.constantCoeff • 𝟙 W⟩, by simp, by simp [add_smul], by simp [smul_smul, mul_comm], 1, by simp⟩
  map f := ObjectProperty.homMk ⟨f, by simp⟩

variable (C) in
def triv : LenFunctor k C (Tors C) 1 :=
  haveI : PreservesFiniteLimits (triv₀ ⋙ Act.forget k (ϖ k) C) := (LenFunctor.id k C).leftExact
  haveI : PreservesFiniteColimits (triv₀ ⋙ Act.forget k (ϖ k) C) := (LenFunctor.id k C).rightExact
  ⟨triv₀, ⟨rfl⟩, ⟨fun f c => Act.hom_ext (Act.scalar_f c (triv₀.map f)).symm⟩,
    preservesFiniteLimits_of_reflects_of_preserves triv₀ (Act.forget k (ϖ k) C),
    preservesFiniteColimits_of_reflects_of_preserves triv₀ (Act.forget k (ϖ k) C), ⟨fun _ => (one_mul _).symm⟩⟩

def trivIso (h : Thin U) : (triv C).obj ((forget C).obj U) ≅ U :=
  (isAct k (ϖ k) C).isoMk <| Ops.isoMk (.refl U.obj.obj) fun a =>
    (Category.comp_id _).trans <| .symm <| (Category.id_comp _).trans <| (Category.comp_id _).symm.trans <|
      (congrArg (·.hom.f) (h.smul a (𝟙 U))).trans (Act.scalar_f _ (𝟙 U))

theorem trivIso_comm (h : Thin U) (h' : Thin V) (f : U ⟶ V) : (triv C).map ((forget C).map f) ≫ (trivIso h').hom = (trivIso h).hom ≫ f :=
  Act.hom_ext ((Category.comp_id f.hom.f).trans (Category.id_comp _).symm)

end Tors

variable (C : ℕ → LenCat k)

def isLinear : ObjectProperty (∀ n, Tors (C n) ⥤ Tors (C (n + 1))) := fun F => ∀ n, (F n).Additive ∧ (F n).Linear k⟦X⟧

instance : (isLinear C).IsClosedUnderSubobjects where
  prop_of_mono f _ h n := by
    obtain ⟨_, _⟩ := h n
    have : Mono (f n) := (Pi.eval _ n).map_mono f
    refine ⟨⟨fun {_ Y _ _} => ?_⟩, ⟨fun {_ Y} _ _ => ?_⟩⟩ <;> simp [← cancel_mono ((f n).app Y)]

instance : (isLinear C).IsClosedUnderQuotients where
  prop_of_epi f _ h n := by
    obtain ⟨_, _⟩ := h n
    have : Epi (f n) := (Pi.eval _ n).map_epi f
    refine ⟨⟨fun {X _ _ _} => ?_⟩, ⟨fun {X _} _ _ => ?_⟩⟩ <;> simp [← cancel_epi ((f n).app X), ← NatTrans.naturality]

instance : (isLinear C).ContainsZero := ⟨_, isZero_zero _, fun n =>
  have z := ((Pi.eval _ n).map_isZero (isZero_zero (∀ n, Tors (C n) ⥤ Tors (C (n + 1))))).obj
  ⟨⟨(z _).eq_of_src ..⟩, ⟨fun _ _ => (z _).eq_of_src ..⟩⟩⟩

instance : (isLinear C).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    refine (isLinear C).prop_of_iso (biprod.isoProd _ _ ≪≫ (p.isLimit.conePointsIsoOfNatIso (limit.isLimit _) (diagramIsoPair _)).symm) fun n => ?_
    have h := fun j => p.prop_diag_obj j n
    exact linear_of_total (congrFun (biprod.total (X := p.diag.obj ⟨.left⟩) (Y := p.diag.obj ⟨.right⟩)) n) (h _).1 (h _).2 (h _).1 (h _).2

instance : (isLinear C).IsClosedUnderFiniteProducts := .mk'
instance : Abelian (isLinear C).FullSubcategory := inferInstance

def Fam : Type := (isLinear C).FullSubcategory

instance : SmallCategory (Fam C) := inferInstanceAs (SmallCategory (isLinear C).FullSubcategory)
instance : Abelian (Fam C) := inferInstanceAs (Abelian (isLinear C).FullSubcategory)
instance : Linear k⟦X⟧ (Fam C) := inferInstanceAs (Linear k⟦X⟧ (isLinear C).FullSubcategory)

namespace Fam
variable {C} {n : ℕ} {A B D Q : Fam C} {f : A ⟶ B} {g : B ⟶ D}

def level (n : ℕ) : Fam C ⥤ Tors (C n) ⥤ Tors (C (n + 1)) := (isLinear C).ι ⋙ Pi.eval _ n

instance : (level (C := C) n).Additive := ⟨rfl⟩
instance : (level (C := C) n).Linear k⟦X⟧ := ⟨fun _ _ => rfl⟩
instance : ((level n).obj A).Additive := (A.2 n).1
instance : ((level n).obj A).Linear k⟦X⟧ := (A.2 n).2

@[reducible] def ev (U : Tors (C n)) : Fam C ⥤ Tors (C (n + 1)) where
  obj A := ((level n).obj A).obj U
  map f := ((level n).map f).app U

variable (U : Tors (C n))

instance : (ev U).Additive := ⟨rfl⟩
instance : (ev U).Linear k⟦X⟧ := ⟨fun _ _ => rfl⟩
instance : PreservesFiniteLimits (ev U) :=
  have : PreservesFiniteLimits (level (C := C) n) := comp_preservesFiniteLimits (isLinear C).ι (Pi.eval _ n)
  comp_preservesFiniteLimits (level n) ((evaluation _ _).obj U)
instance : PreservesFiniteColimits (ev U) :=
  have : PreservesFiniteColimits (level (C := C) n) := comp_preservesFiniteColimits (isLinear C).ι (Pi.eval _ n)
  comp_preservesFiniteColimits (level n) ((evaluation _ _).obj U)

abbrev val : Fam C ⥤ C (n + 1) := ev U ⋙ (Tors.forget _).toFunctor

instance : PreservesFiniteLimits (val U) := comp_preservesFiniteLimits ..
instance : PreservesFiniteColimits (val U) := comp_preservesFiniteColimits ..

variable {U} in
theorem val_smul (h : Thin U) (a : k⟦X⟧) (f : A ⟶ B) : (val U).map (a • f) = a.constantCoeff • (val U).map f := by
  rw [Functor.comp_map, (ev U).map_smul, (h.map ((level n).obj A)).smul]; exact (Tors.forget _).linear.map_smul ..

theorem joint : Joint fun x : Σ n, Tors (C n) => ev x.2 :=
  fun e => (isLinear C).hom_ext (funext fun n => NatTrans.ext (funext fun U => e ⟨n, U⟩))

theorem hom_ext {f g : A ⟶ B} (h : ∀ n (U : Tors (C n)), (val U).map f = (val U).map g) : f = g :=
  joint fun x => (Tors.forget _).map_injective (h _ x.2)

def Flat : ObjectProperty (Fam C) := fun A =>
  ∀ ⦃n⦄ ⦃U V W : Tors (C n)⦄ ⦃u : U ⟶ V⦄ ⦃v : V ⟶ W⦄, Short u v → Short (((level n).obj A).map u) (((level n).obj A).map v)

theorem flat₁ (s : Short f g) (b : Flat B) (d : Flat D) : Flat A := fun n _ _ _ _ _ h =>
  nine₁ (α := (level n).map f) (β := (level n).map g) (fun U => s.map (ev U)) (b h) (d h)

theorem flat₂ (s : Short f g) (a : Flat A) (d : Flat D) : Flat B := fun n _ _ _ _ _ h =>
  short₂ (α := (level n).map f) (β := (level n).map g) (fun U => s.map (ev U)) (by rw [← Functor.map_comp, h.zero, Functor.map_zero]) (a h) (d h)

theorem flat₃ (s : Short f g) (a : Flat A) (b : Flat B) : Flat D := fun n _ _ _ _ _ h =>
  nine₃ (α := (level n).map f) (β := (level n).map g) (fun U => s.map (ev U)) (a h) (b h)

theorem flat_zero (h : IsZero A) : Flat A := fun _ U V W _ _ _ =>
  ⟨((ev U).map_isZero h).mono _, ⟨((ev U).map_isZero h).eq_of_src .., ShortComplex.exact_of_isZero_X₂ _ ((ev V).map_isZero h)⟩,
    ((ev W).map_isZero h).epi _⟩

instance : (Flat (C := C)).ContainsZero := ⟨_, isZero_zero _, flat_zero (isZero_zero _)⟩
instance : (Flat (C := C)).IsClosedUnderExtensions := ⟨fun s => flat₂ (short_of s)⟩

instance : (Flat (C := C)).IsClosedUnderIsomorphisms := ⟨fun e a n _ _ _ _ _ h =>
  (a h).of_iso (((level n).map e.hom).app _) (((level n).map e.hom).app _) (((level n).map e.hom).app _) (by simp) (by simp)⟩

instance : (Flat (C := C)).IsClosedUnderBinaryProducts where
  limitsOfShape_le _ := fun ⟨p⟩ => Flat.prop_of_iso (biprod.isoProd _ _ ≪≫ (p.isLimit.conePointsIsoOfNatIso (limit.isLimit _) (diagramIsoPair _)).symm)
    (Flat.prop_biprod (p.prop_diag_obj _) (p.prop_diag_obj _))

attribute [local instance] Abelian.hasFiniteBiproducts in
theorem flat_sum {ι : Type} [Finite ι] {A : ι → Fam C} (h : ∀ i, Flat (A i)) : Flat (⨁ A) :=
  have : (Flat (C := C)).IsClosedUnderFiniteProducts := .mk'
  Flat.prop_of_isLimit (biproduct.isLimit A) fun _ => h _

theorem flat_coker {p : D ⟶ Q} (e : Exact f g) (e' : Exact g p) (hp : Epi p) (a : Flat A) (b : Flat B) (d : Flat D) : Flat Q := by
  obtain ⟨I, q, i, _, _, rfl⟩ : ∃ (I : _) (q : B ⟶ I) (i : I ⟶ D), Epi q ∧ Mono i ∧ q ≫ i = g := ⟨_, _, _, inferInstance, inferInstance, image.fac g⟩
  replace e : Exact f q := (exact_congr (𝟙 _) i).1 (by simpa)
  refine flat₃ ⟨‹_›, (exact_congr q (𝟙 _)).1 (by simpa), hp⟩ (fun n U V W u v h => ?_) d
  have o := fun U : Tors (C n) => epi_iff_elementMap.1 ((ev U).map_epi q)
  have x := fun U : Tors (C n) => exact_iff_elementMap.1 (e.map (ev U))
  have := (d h).mono
  have := (b h).epi
  have := (ev U).map_mono i
  have := (ev W).map_epi q
  dsimp only at *
  refine ⟨mono_of_mono_fac (((level n).map i).naturality u), exact_iff_elementMap.2 fun y => ⟨fun z => ?_, ?_⟩,
    epi_of_epi_fac (((level n).map q).naturality v).symm⟩
  · obtain ⟨y, rfl⟩ := o _ y
    obtain ⟨w, hw⟩ := (x _ _).1 ((el_naturality ..).trans z)
    obtain ⟨w, rfl⟩ := epi_iff_elementMap.1 (a h).epi w
    obtain ⟨t, ht⟩ := (exact_iff_elementMap.1 (b h).exact (y - el (((level n).map f).app V) w)).1 (by rw [map_sub, ← el_naturality, hw, sub_self])
    exact ⟨el (((level n).map q).app U) t, by rw [← el_naturality, ht, map_sub, (x _ _).2 ⟨w, rfl⟩, sub_zero]⟩
  · rintro ⟨y, rfl⟩
    rw [← elementMap_comp₃, ← Functor.map_comp, h.zero, Functor.map_zero, elementMap_zero₂]

private def nat {U V : Tors (C n)} (u : U ⟶ V) : (Flat (C := C)).ι ⋙ ev U ⟶ Flat.ι ⋙ ev V :=
  ⟨fun A => ((level n).obj A.obj).map u, fun _ _ f => (((level n).map f.hom).naturality u).symm⟩

theorem mono_of_thin (a : Flat A) (b : Flat B) (h : ∀ n (U : Tors (C n)), Thin U → Mono ((val U).map f)) : Mono f :=
  Joint.mono joint fun ⟨n, U⟩ => Tors.induction (P := fun U => Mono ((ev U).map f)) (fun U t => (Tors.forget _).mono_of_mono_map (h n U t))
    (fun u v s => mono₂ (α := nat u) (β := nat v) (X := ⟨A, a⟩) (Y := ⟨B, b⟩) (f := ObjectProperty.homMk f) (·.2 s)) U

theorem exact_of_thin (a : Flat A) (b : Flat B) (d : Flat D) (w : f ≫ g = 0)
    (h : ∀ n (U : Tors (C n)), Thin U → Exact ((val U).map f) ((val U).map g)) : Exact f g :=
  have z {n} (U : Tors (C n)) : (ev U).map f ≫ (ev U).map g = 0 := by rw [← Functor.map_comp, w, Functor.map_zero]
  Joint.exact joint fun ⟨n, U⟩ => Tors.induction (P := fun U => Exact ((ev U).map f) ((ev U).map g))
    (fun U t => ⟨z U, (Tors.forget _).reflects_exact_of_faithful _ (h n U t).2⟩)
    (fun u v s => exact₂ (α := nat u) (β := nat v) (X := ⟨A, a⟩) (Y := ⟨B, b⟩) (Z := ⟨D, d⟩) (f := ObjectProperty.homMk f)
      (g := ObjectProperty.homMk g) (·.2 s) (z _)) U

end Fam

end RamanujanBound.Lift
