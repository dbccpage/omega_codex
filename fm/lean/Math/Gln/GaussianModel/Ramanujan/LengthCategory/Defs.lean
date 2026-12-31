import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.BooleanSubalgebra

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits

section
variable (C : Type*) [Category C] [Abelian C]

def IsAdditive {C : Type*} [Category C] [Abelian C] (ν : C → ℝ) : Prop :=
  ∀ S : ShortComplex C, S.ShortExact → ν S.X₂ = ν S.X₁ + ν S.X₃

class SemiLength where
  len : C → ℝ
  len_nonneg (X : C) : 0 ≤ len X
  len_add (S : ShortComplex C) : S.ShortExact → len S.X₂ = len S.X₁ + len S.X₃

export SemiLength (len len_nonneg len_add)
attribute [simp] len_nonneg

class Length extends SemiLength C where
  isZero_of_len {X : C} : len X = 0 → IsZero X

export Length (isZero_of_len)
end

structure LenCat (K : Type) [Field K] : Type 1 where of ::
  carrier : Type
  [category : SmallCategory carrier]
  [abelian : Abelian carrier]
  [linear : Linear K carrier]
  [length : Length carrier]

attribute [instance] LenCat.category LenCat.abelian LenCat.linear LenCat.length
attribute [coe] LenCat.carrier
instance {K : Type} [Field K] : CoeSort (LenCat K) Type := ⟨LenCat.carrier⟩

variable {C D E : Type*} [Category C] [Abelian C] [SemiLength C] [Category D] [Abelian D] [SemiLength D]
  [Category E] [Abelian E] [SemiLength E]

def rank {X Y : C} (f : X ⟶ Y) : ℝ := len (image f)

class Scales (F : C ⥤ D) (c : outParam ℝ) : Prop where
  len_obj (X : C) : len (F.obj X) = c * len X

theorem len_obj (F : C ⥤ D) {c : ℝ} [Scales F c] (X : C) : len (F.obj X) = c * len X := Scales.len_obj X

structure LenFunctor (K : Type*) [Semiring K] (C D : Type*) [Category C] [Abelian C] [SemiLength C] [Linear K C]
    [Category D] [Abelian D] [SemiLength D] [Linear K D] (c : ℝ) extends C ⥤ D where
  additive : toFunctor.Additive := by infer_instance
  linear : toFunctor.Linear K := by infer_instance
  leftExact : PreservesFiniteLimits toFunctor := by infer_instance
  rightExact : PreservesFiniteColimits toFunctor := by infer_instance
  scales : Scales toFunctor c := by infer_instance

namespace LenFunctor
attribute [instance] additive linear leftExact rightExact scales
variable {K : Type*} [Semiring K] [Linear K C] [Linear K D] [Linear K E] {c d e : ℝ}

protected abbrev id (K : Type*) [Semiring K] (C : Type*) [Category C] [Abelian C] [SemiLength C] [Linear K C] : LenFunctor K C C 1 where
  toFunctor := 𝟭 C
  scales := ⟨fun _ => (one_mul _).symm⟩

abbrev comp (F : LenFunctor K C D c) (G : LenFunctor K D E d) (h : c * d = e) : LenFunctor K C E e where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  leftExact := comp_preservesFiniteLimits ..
  rightExact := comp_preservesFiniteColimits ..
  scales := ⟨fun X => by rw [Functor.comp_obj, len_obj G.toFunctor, len_obj F.toFunctor, ← h]; ring⟩

abbrev trans (F : LenFunctor K C D c) (G : LenFunctor K D E 1) : LenFunctor K C E c := F.comp G (mul_one c)

end LenFunctor

structure Colours (Ω : Type) [MeasurableSpace Ω] where
  sets : BooleanSubalgebra (Set Ω)
  measurable : ∀ B ∈ sets, MeasurableSet B
  μ : MeasureTheory.Measure Ω
  [prob : MeasureTheory.IsProbabilityMeasure μ]

attribute [instance] Colours.prob
variable {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω} {Γ : Type*} [Group Γ] [MulAction Γ Ω]

namespace Colours
open Pointwise
instance : CoeSort (Colours Ω) Type := ⟨fun 𝒞 => 𝒞.sets⟩

def mass (𝒞 : Colours Ω) (B : 𝒞) : ℝ := 𝒞.μ.real B

class Invariant (𝒞 : Colours Ω) (Γ : Type*) [Group Γ] [MulAction Γ Ω] : Prop where
  smul_mem (γ : Γ) : ∀ B ∈ 𝒞.sets, γ • B ∈ 𝒞.sets
  measure_smul (γ : Γ) : ∀ B ∈ 𝒞.sets, 𝒞.μ (γ • B) = 𝒞.μ B

instance [𝒞.Invariant Γ] : MulAction Γ 𝒞 where
  smul γ B := ⟨γ • B.1, Invariant.smul_mem γ _ B.2⟩
  one_smul B := Subtype.ext (one_smul Γ B.1)
  mul_smul γ δ B := Subtype.ext (mul_smul γ δ B.1)

@[simp] theorem coe_smul [𝒞.Invariant Γ] (γ : Γ) (B : 𝒞) : ((γ • B : 𝒞) : Set Ω) = γ • (B : Set Ω) := rfl

@[simp] theorem mass_smul [𝒞.Invariant Γ] (γ : Γ) (B : 𝒞) : 𝒞.mass (γ • B) = 𝒞.mass B :=
  congrArg ENNReal.toReal (Invariant.measure_smul γ _ B.2)

end Colours

structure SetRules {𝔅 : Type*} [BooleanAlgebra 𝔅] {C : Type*} [Category C] [Preadditive C] {X : C} (e : 𝔅 → (X ⟶ X)) : Prop where
  top : e ⊤ = 𝟙 X
  inf (A B : 𝔅) : e (A ⊓ B) = e A ≫ e B
  sup {A B : 𝔅} : Disjoint A B → e (A ⊔ B) = e A + e B

structure Coloured (𝒞 : Colours Ω) (C : Type*) [Category C] [Abelian C] [SemiLength C] where
  obj : C
  e : 𝒞 → (obj ⟶ obj)
  rules : SetRules e
  bounded : ∃ c, ∀ B, rank (e B) ≤ c * 𝒞.mass B

namespace Coloured

def density (U : Coloured 𝒞 C) : ℝ := sInf {c | ∀ B, rank (U.e B) ≤ c * 𝒞.mass B}

def IsMap [𝒞.Invariant Γ] (γ : Γ) (U V : Coloured 𝒞 C) (f : U.obj ⟶ V.obj) : Prop := ∀ B, U.e B ≫ f = f ≫ V.e (γ • B)

@[ext] structure Hom (U V : Coloured 𝒞 C) where
  f : U.obj ⟶ V.obj
  comm (B : 𝒞) : U.e B ≫ f = f ≫ V.e B

attribute [reassoc] Hom.comm

instance instCategory : Category (Coloured 𝒞 C) where
  Hom := Hom
  id U := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.f ≫ g.f, fun B => by rw [f.comm_assoc, g.comm, Category.assoc]⟩

@[ext] theorem hom_ext {U V : Coloured 𝒞 C} {f g : U ⟶ V} (h : f.f = g.f) : f = g := Hom.ext h
@[simp] theorem id_f (U : Coloured 𝒞 C) : Hom.f (𝟙 U) = 𝟙 U.obj := rfl
@[simp] theorem comp_f {U V W : Coloured 𝒞 C} (f : U ⟶ V) (g : V ⟶ W) : (f ≫ g).f = f.f ≫ g.f := rfl

end Coloured
end RamanujanBound
