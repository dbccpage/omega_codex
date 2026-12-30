import Gln.GaussianModel.Ramanujan.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Center.Preadditive

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {G' B' σ' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike σ' B'] [AddSubgroupClass σ' B'] {𝒜' : G' → σ'} [GradedRing 𝒜']

variable (𝒜) in
structure Axes (r : ℕ) where
  h : G
  x : Fin (r + 1) → B
  mem (i) : x i ∈ 𝒜 h
  central (i) (y : B) : Commute (x i) y
  strong (g : G) (i) : ∃ n : ℕ, x i ^ n ∈ Ideal.span (⋃ m : ℤ, (𝒜 (g + m • h) : Set B))

variable (𝒜) in
abbrev GradedComplex (R : Type) [Ring R] := CochainComplex (GrMod 𝒜 (ModuleCat.{0} R)) ℤ

variable (𝒜) in
abbrev GradedHomotopyCategory (R : Type) [Ring R] := HomotopyCategory (GrMod 𝒜 (ModuleCat.{0} R)) (.up ℤ)

namespace Axes
open GrMod
variable {r : ℕ} {C : Type*} [Category C] [Preadditive C] {a b c : G}

structure Hom (𝔸' : Axes 𝒜' r) (𝔸 : Axes 𝒜 r) where
  deg : G' →+ G
  ring : B' →+* B
  mem (g) : ∀ x ∈ 𝒜' g, ring x ∈ 𝒜 (deg g)
  deg_h : deg 𝔸'.h = 𝔸.h
  ring_x (i) : ring (𝔸'.x i) = 𝔸.x i

abbrev Hom.res {𝔸' : Axes 𝒜' r} {𝔸 : Axes 𝒜 r} (φ : Hom 𝔸' 𝔸) (R : Type) [Ring R] := restrictF (ModuleCat.{0} R) φ.deg φ.ring φ.mem

abbrev cen (𝔸 : Axes 𝒜 r) (i : Fin (r + 1)) : Subring.center B := ⟨𝔸.x i, Subring.mem_center_iff.2 fun y => (𝔸.central i y).symm⟩

def NoZero (𝔸 : Axes 𝒜 r) (s : Set B) : Prop := ∀ i, ∃ n : ℕ, 𝔸.x i ^ n ∈ Ideal.span s

def Inverts (g : G) (y : B) : ObjectProperty (GrMod 𝒜 C) := fun M => ∀ a b, g + a = b → IsIso (M.act a b y)

section
omit [DecidableEq G] [AddSubgroupClass σ B] [GradedRing 𝒜]

@[reassoc] theorem one_comp_act (M : GrMod 𝒜 C) (h : a = b) (x : B) : M.act a b 1 ≫ M.act b c x = M.act a c x := by subst h; simp

@[reassoc] theorem act_comp_one (M : GrMod 𝒜 C) (h : b = c) (x : B) : M.act a b x ≫ M.act b c 1 = M.act a c x := by subst h; simp

@[simps] def castIso (M : GrMod 𝒜 C) (h : a = b) : M.obj a ≅ M.obj b :=
  ⟨M.act a b 1, M.act b a 1, by subst h; simp, by subst h; simp⟩
end

variable (𝒜 C)

@[simps!] def twistMultiplication (x : Subring.center B) (a b : G) : twistF 𝒜 C a ⟶ twistF 𝒜 C b where
  app M := homMk (fun c => M.act (c + a) (c + b) x) fun c d y h =>
    (M.act_comp (by simpa) _ _).trans (.trans (by rw [Subring.mem_center_iff.1 x.2]) (M.act_comp' (by simpa) _ _).symm)
  naturality _ _ f := hom_ext fun _ => (f.comm ..).symm

@[simps!] def toTwistF (x : Subring.center B) (g : G) : 𝟭 _ ⟶ twistF 𝒜 C g where
  app M := homMk (fun c => M.act c (c + g) x) fun c d y h =>
    (M.act_comp h _ _).trans (.trans (by rw [Subring.mem_center_iff.1 x.2]) (M.act_comp' (by simpa) _ _).symm)
  naturality _ _ f := hom_ext fun _ => (f.comm ..).symm

@[simps!] def centerF (x : Subring.center B) : 𝟭 (GrMod 𝒜 C) ⟶ 𝟭 _ where
  app M := homMk (fun c => M.act c c x) fun c d y h =>
    (M.act_comp h _ _).trans (.trans (by rw [Subring.mem_center_iff.1 x.2]) (M.act_comp' h _ _).symm)
  naturality _ _ f := hom_ext fun _ => (f.comm ..).symm

@[simps!] def twistZeroF : twistF 𝒜 C 0 ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => isoMk (fun c => castIso M (add_zero c)) fun c d x =>
    (act_comp_one M (add_zero d) x).trans (one_comp_act M (add_zero c) x).symm) fun f => hom_ext fun _ => (f.comm ..).symm

@[simps!] def twistAddF (a b c : G) (h : a + b = c) : twistF 𝒜 C a ⋙ twistF 𝒜 C b ≅ twistF 𝒜 C c :=
  have e (d : G) : d + b + a = d + c := by grind
  NatIso.ofComponents (fun M => isoMk (fun d => castIso M (e d)) fun c d x =>
    (act_comp_one M (e d) x).trans (one_comp_act M (e c) x).symm) fun f => hom_ext fun _ => (f.comm ..).symm

variable (R : Type) [Ring R]

abbrev twistComplex (g : G) : GradedComplex 𝒜 R ⥤ GradedComplex 𝒜 R := (twistF 𝒜 _ g).mapHomologicalComplex _

abbrev part (a : G) : GradedComplex 𝒜 R ⥤ CochainComplex (ModuleCat.{0} R) ℤ := (eval 𝒜 _ a).mapHomologicalComplex _

abbrev PartCohomology (a : G) (j : ℤ) : GradedComplex 𝒜 R ⥤ ModuleCat.{0} R := part 𝒜 R a ⋙ HomologicalComplex.homologyFunctor _ _ j

variable {𝒜}

def nilp (y : B) : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R)) := fun M => ∀ a (m : M.obj a), ∃ n : ℕ, ∀ b, M.act a b (y ^ n) m = 0

def torsion (𝔸 : Axes 𝒜 r) (R : Type) [Ring R] : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R)) := fun M => ∀ i, nilp R (𝔸.x i) M

end Axes
end RamanujanBound
