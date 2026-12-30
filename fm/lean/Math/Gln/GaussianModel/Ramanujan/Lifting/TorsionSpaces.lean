import Gln.GaussianModel.Ramanujan.Lifting.NineLemma
import Gln.GaussianModel.Ramanujan.LengthCategory.Operators
import Gln.GaussianModel.Ramanujan.LengthCategory.Product

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits

structure Cat (Λ : Type) [CommRing Λ] : Type 1 where of ::
  carrier : Type
  [category : SmallCategory carrier]
  [abelian : Abelian carrier]
  [linear : Linear Λ carrier]
  [length : Length carrier]

attribute [instance] Cat.category Cat.abelian Cat.linear Cat.length

instance {Λ : Type} [CommRing Λ] : CoeSort (Cat Λ) Type := ⟨Cat.carrier⟩

variable (k : Type) {Λ : Type} [CommRing k] [CommRing Λ] [Algebra k Λ] (ϖ : Λ) {C D A : Type} [SmallCategory C] [Abelian C] [Linear k C]
  [SmallCategory D] [Abelian D] [Linear k D] [SmallCategory A]

structure IsAct (U : Ops Λ C) : Prop where
  scalar (c : k) : U.e (algebraMap k Λ c) = c • 𝟙 _
  add (a b : Λ) : U.e (a + b) = U.e a + U.e b
  mul (a b : Λ) : U.e (a * b) = U.e a ≫ U.e b
  nil : ∃ d : ℕ, U.e (ϖ ^ d) = 0

variable (C) in
def isAct : ObjectProperty (Ops Λ C) := IsAct k ϖ

instance : (isAct k ϖ C).IsClosedUnderSubobjects where
  prop_of_mono f _ h := by
    refine ⟨fun c => ?_, fun a b => ?_, fun a b => ?_, h.nil.imp fun d e => ?_⟩ <;>
      simp [← cancel_mono f.f, f.comm, f.comm_assoc, h.scalar, h.add, h.mul, *]

instance : (isAct k ϖ C).IsClosedUnderQuotients where
  prop_of_epi f _ h := by
    refine ⟨fun c => ?_, fun a b => ?_, fun a b => ?_, h.nil.imp fun d e => ?_⟩ <;> rw [← cancel_epi f.f]
    · rw [← f.comm, h.scalar]; simp
    · simp only [Preadditive.comp_add, ← f.comm, h.add, Preadditive.add_comp]
    · rw [← f.comm, ← f.comm_assoc, ← f.comm, h.mul, Category.assoc]
    · rw [← f.comm, e]; simp

instance : (isAct k ϖ C).ContainsZero :=
  have z := (Ops.forget Λ C).map_isZero (isZero_zero _)
  ⟨_, isZero_zero _, fun _ => z.eq_of_src .., fun _ _ => z.eq_of_src .., fun _ _ => z.eq_of_src .., 0, z.eq_of_src ..⟩

instance : (isAct k ϖ C).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨p⟩
    have := Fintype.ofFinite J
    have h := p.prop_diag_obj
    have e {f g : X.obj ⟶ X.obj} (w : ∀ j, f ≫ (p.π.app j).f = g ≫ (p.π.app j).f) : f = g :=
      (isLimitOfPreserves (Ops.forget Λ C) p.isLimit).hom_ext w
    have c (j) (a : Λ) : X.e a ≫ (p.π.app j).f = (p.π.app j).f ≫ (p.diag.obj j).e a := (p.π.app j).comm a
    choose d hd using fun j => (h j).nil
    refine ⟨fun a => e fun j => ?_, fun a b => e fun j => ?_, fun a b => e fun j => ?_, ∑ j, d j, e fun j => ?_⟩
    · rw [c, (h j).scalar]; simp
    · rw [Preadditive.add_comp, c, c, c, (h j).add]; simp
    · rw [Category.assoc, c, c, reassoc_of% c, (h j).mul]
    · obtain ⟨x, hx⟩ := pow_dvd_pow ϖ (Finset.single_le_sum (f := d) (by simp) (Finset.mem_univ j))
      rw [c, hx, (h j).mul, hd]; simp⟩

variable (C) in
abbrev Act := (isAct k ϖ C).FullSubcategory

namespace Act
variable {k ϖ} {U V W : Act k ϖ C}

variable (k ϖ C) in
@[reducible] def forget : Act k ϖ C ⥤ C where
  obj U := U.obj.obj
  map f := f.hom.f

@[ext] theorem hom_ext {f g : U ⟶ V} (h : f.hom.f = g.hom.f) : f = g := ObjectProperty.hom_ext _ (Ops.hom_ext h)

instance : (forget k ϖ C).Faithful := ⟨hom_ext⟩
instance : (forget k ϖ C).ReflectsIsomorphisms := (inferInstance : ((isAct k ϖ C).ι ⋙ Ops.forget Λ C).ReflectsIsomorphisms)
instance : (forget k ϖ C).Additive := ⟨rfl⟩
instance : PreservesFiniteLimits (forget k ϖ C) := comp_preservesFiniteLimits (isAct k ϖ C).ι (Ops.forget Λ C)
instance : PreservesFiniteColimits (forget k ϖ C) := comp_preservesFiniteColimits (isAct k ϖ C).ι (Ops.forget Λ C)

instance [Length C] : Length (Act k ϖ C) where
  toSemiLength := .comap (forget k ϖ C)
  isZero_of_len {U} h := (IsZero.iff_id_eq_zero _).2 (hom_ext ((isZero_of_len (X := U.obj.obj) h).eq_of_src ..))

instance [Length C] : Scales (forget k ϖ C) 1 := ⟨fun _ => (one_mul _).symm⟩

theorem e_one (U : Act k ϖ C) : U.obj.e 1 = 𝟙 _ := by simpa using U.2.scalar 1
theorem e_zero (U : Act k ϖ C) : U.obj.e 0 = 0 := by simpa using U.2.scalar 0

instance : SMul Λ (U ⟶ V) :=
  ⟨fun a f => ObjectProperty.homMk ⟨U.obj.e a ≫ f.hom.f, fun b => by
    rw [Category.assoc, ← f.hom.comm, ← reassoc_of% U.2.mul, ← reassoc_of% U.2.mul, mul_comm]⟩⟩

theorem smul_f (a : Λ) (f : U ⟶ V) : (a • f).hom.f = U.obj.e a ≫ f.hom.f := rfl

instance (priority := high) instLinear : Linear Λ (Act k ϖ C) where
  homModule U V := .ofMinimalAxioms (fun a f g => hom_ext (Preadditive.comp_add ..))
    (fun a b f => hom_ext (by rw [smul_f, U.2.add]; exact Preadditive.add_comp ..))
    (fun a b f => hom_ext (by simp only [smul_f, U.2.mul, Category.assoc])) fun f => hom_ext (by rw [smul_f, e_one, Category.id_comp])
  smul_comp _ _ _ _ _ _ := hom_ext (Category.assoc ..)
  comp_smul _ _ _ f _ _ := hom_ext (f.hom.comm_assoc ..).symm

theorem exists_pow (U : Act k ϖ C) : ∃ d : ℕ, ϖ ^ d • 𝟙 U = 0 := U.2.nil.imp fun d h => hom_ext (by rw [smul_f, h]; exact zero_comp)

theorem scalar_f (c : k) (f : U ⟶ V) : (algebraMap k Λ c • f).hom.f = c • f.hom.f := by rw [smul_f, U.2.scalar]; simp

section
variable [Preadditive A] [Linear Λ A] (F : A ⥤ C) [F.Additive] (s : ∀ X (c : k), F.map (algebraMap k Λ c • 𝟙 X) = c • 𝟙 _)
  (n : ∀ X : A, ∃ d : ℕ, ϖ ^ d • 𝟙 X = 0)

@[reducible] def lift : A ⥤ Act k ϖ C where
  obj X := ⟨⟨F.obj X, fun a => F.map (a • 𝟙 X)⟩, s X, by simp [add_smul], by simp [← F.map_comp, smul_smul, mul_comm],
    (n X).imp fun d h => by simp [h]⟩
  map f := ObjectProperty.homMk ⟨F.map f, by simp [← F.map_comp]⟩

instance : (lift F s n).Additive := ⟨hom_ext F.map_add⟩
instance : (lift F s n).Linear Λ := ⟨fun f a => hom_ext (by rw [smul_f]; simp [← F.map_comp])⟩

instance [h : PreservesFiniteLimits F] : PreservesFiniteLimits (lift F s n) :=
  have : PreservesFiniteLimits (lift F s n ⋙ forget k ϖ C) := h
  have : ReflectsFiniteLimits (forget k ϖ C) := reflectsFiniteLimits_of_reflectsIsomorphisms _
  preservesFiniteLimits_of_reflects_of_preserves _ (forget k ϖ C)

instance [h : PreservesFiniteColimits F] : PreservesFiniteColimits (lift F s n) :=
  have : PreservesFiniteColimits (lift F s n ⋙ forget k ϖ C) := h
  preservesFiniteColimits_of_reflects_of_preserves _ (forget k ϖ C)

end

variable (ϖ) in
abbrev map (F : C ⥤ D) [F.Additive] [F.Linear k] : Act k ϖ C ⥤ Act k ϖ D :=
  lift (forget k ϖ C ⋙ F) (fun X c => by simp [scalar_f]) exists_pow

end Act

theorem torsion_induction {T : Type*} [Category T] [Abelian T] [Linear Λ T] {P : T → Prop} (base : ∀ U, ϖ • 𝟙 U = 0 → P U)
    (step : ∀ S : ShortComplex T, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂) {U : T} (h : ∃ d : ℕ, ϖ ^ d • 𝟙 U = 0) : P U := by
  obtain ⟨d, h⟩ := h
  induction d generalizing U with
  | zero => exact base _ (by simp_all)
  | succ d ih =>
    refine step _ (shortExact_kernel (factorThruImage (ϖ • 𝟙 U))) (base _ ?_) (ih ?_)
    · rw [← cancel_mono (kernel.ι _)]
      simpa using kernel.condition_assoc (factorThruImage (ϖ • 𝟙 U)) (image.ι _)
    · rw [← cancel_mono (image.ι (ϖ • 𝟙 U)), ← cancel_epi (factorThruImage (ϖ • 𝟙 U))]
      simpa [pow_succ, mul_smul] using h

end RamanujanBound.Lift
