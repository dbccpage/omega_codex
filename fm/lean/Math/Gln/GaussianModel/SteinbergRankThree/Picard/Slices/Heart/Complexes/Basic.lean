import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Ranks.Defs
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Divisors.RealRankCategories
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes
open CategoryTheory Limits

export Maass.Varieties.Printed.Divisors.Hall (Ranked ran)
export Maass.Varieties.Printed.Divisors.Hall.Ranked (rank)

variable {ι 𝒜 : Type}

variable (ι) in
structure Deg where
  val : ι → ℕ

@[ext] structure Deg.Hom (a b : Deg ι) where
  exp : ι → Fin 2 → ℕ
  deg (k) : a.val k + (exp k 0 + exp k 1) = b.val k

instance : SmallCategory (Deg ι) where
  Hom := Deg.Hom
  id _ := ⟨0, by simp⟩
  comp f g := ⟨f.exp + g.exp, fun k => by have := f.deg k; have := g.deg k; simp only [Pi.add_apply]; omega⟩
  id_comp _ := Deg.Hom.ext (zero_add _)
  comp_id _ := Deg.Hom.ext (add_zero _)
  assoc _ _ _ := Deg.Hom.ext (add_assoc ..)

namespace Deg

@[ext] theorem hom_ext {a b : Deg ι} {f g : a ⟶ b} (h : f.exp = g.exp) : f = g := Hom.ext h
@[simp] theorem id_exp (a : Deg ι) : Hom.exp (𝟙 a) = 0 := rfl
@[simp] theorem comp_exp {a b c : Deg ι} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).exp = f.exp + g.exp := rfl

@[reducible] def add (a : ι → ℕ) : Deg ι ⥤ Deg ι where
  obj n := ⟨n.val + a⟩
  map f := ⟨f.exp, fun k => by have := f.deg k; simp only [Pi.add_apply]; omega⟩

@[simps] def x [DecidableEq ι] {a b : ι → ℕ} {k : ι} (h : a + Pi.single k 1 = b) (c : Fin 2) : mk a ⟶ mk b :=
  ⟨Pi.single k (Pi.single c 1), fun j => by subst h; by_cases e : j = k <;> fin_cases c <;> simp [e]⟩

end Deg

variable (ι) in
abbrev Cube := ObjectProperty.FullSubcategory fun a : Deg ι => a.val ≤ 1

variable [SmallCategory 𝒜]

abbrev tw (a : ι → ℕ) : (Deg ι ⥤ 𝒜) ⥤ Deg ι ⥤ 𝒜 := (Functor.whiskeringLeft _ _ _).obj (Deg.add a)

abbrev res : (Deg ι ⥤ 𝒜) ⥤ Cube ι ⥤ 𝒜 := (Functor.whiskeringLeft _ _ _).obj (ObjectProperty.ι _)

@[simps] def var [DecidableEq ι] (k : ι) (c : Fin 2) : 𝟭 (Deg ι ⥤ 𝒜) ⟶ tw (Pi.single k 1) where
  app M := ⟨fun a => M.map (Deg.x (a := a.val) rfl c), fun _ _ _ =>
    (M.map_comp ..).symm.trans ((M.congr_map (Deg.hom_ext (add_comm ..))).trans (M.map_comp ..))⟩
  naturality _ _ f := by ext a; exact (f.naturality _).symm

def Reg [DecidableEq ι] (W : ι → ℕ) (M : Deg ι ⥤ 𝒜) : Prop := ∀ ⦃k a b c⦄ (e : a + Pi.single k 1 = b) (f : b + Pi.single k 1 = c), c ≤ W →
  BicartesianSq (M.map (Deg.x e 0)) (M.map (Deg.x e 1)) (M.map (Deg.x f 1)) (M.map (Deg.x f 0))

variable [Abelian 𝒜]

def Near [DecidableEq ι] [Ranked 𝒜] (W : ι → ℕ) (η : ℝ) (M : Deg ι ⥤ 𝒜) : Prop := ∀ ⦃k a b c⦄ (e : a + Pi.single k 1 = b) (f : b + Pi.single k 1 = c), c ≤ W →
  rank (M.obj ⟨a⟩) + 2 * rank (M.obj ⟨b⟩) + rank (M.obj ⟨c⟩) ≤
    2 * ran (biprod.lift (M.map (Deg.x e 0)) (M.map (Deg.x e 1))) + 2 * ran (biprod.desc (M.map (Deg.x f 1)) (-M.map (Deg.x f 0))) + η

instance instAdditiveFunctorObjWhiskeringLeft {B C : Type} [SmallCategory B] [SmallCategory C] (F : B ⥤ C) : ((Functor.whiskeringLeft _ _ 𝒜).obj F).Additive where

instance : HasDerivedCategory.{0} (Cube ι ⥤ 𝒜) := .standard _

variable (ι 𝒜) in
abbrev ModuleCochainComplex₂ := CochainComplex (Deg ι ⥤ 𝒜) ℤ

variable (ι 𝒜) in
abbrev Der : Type := DerivedCategory (Cube ι ⥤ 𝒜)

abbrev piece (a : ι → ℕ) : ModuleCochainComplex₂ ι 𝒜 ⥤ CochainComplex 𝒜 ℤ := ((evaluation (Deg ι) 𝒜).obj ⟨a⟩).mapHomologicalComplex _

abbrev twist (a : ι → ℕ) : ModuleCochainComplex₂ ι 𝒜 ⥤ ModuleCochainComplex₂ ι 𝒜 := (tw a).mapHomologicalComplex _

abbrev single : (Deg ι ⥤ 𝒜) ⥤ ModuleCochainComplex₂ ι 𝒜 := HomologicalComplex.single _ _ 0

def loc : ModuleCochainComplex₂ ι 𝒜 ⥤ Der ι 𝒜 := res.mapHomologicalComplex _ ⋙ DerivedCategory.Q

instance : (loc (ι := ι) (𝒜 := 𝒜)).Additive := by unfold loc; infer_instance

end SteinbergRankThree.Picard.Slices.Cubes
