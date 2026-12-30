import Mathlib

noncomputable section
namespace RamanujanBound
open CategoryTheory

structure Variety (k : Type) [CommRing k] where
  G : Type
  A : Type
  [group : AddCommGroup G]
  [dec : DecidableEq G]
  [torsionFree : IsAddTorsionFree G]
  [ring : CommRing A]
  [algebra : Algebra k A]
  deg : G → Submodule k A
  [graded : GradedAlgebra deg]
  irr : Ideal A
  irr_fg : irr.FG
  irr_homog : irr.IsHomogeneous deg

attribute [instance] Variety.group Variety.dec Variety.torsionFree Variety.ring Variety.algebra Variety.graded

namespace Variety
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] (X : Variety k)

class Homog (I : Ideal X.A) : Prop where
  out : I.IsHomogeneous X.deg

instance : X.Homog X.irr := ⟨X.irr_homog⟩

@[ext] structure Form where
  deg : X.G
  val : X.A
  mem : val ∈ X.deg deg

structure Mod where
  carrier : Type
  [group : AddCommGroup carrier]
  [module : Module X.A carrier]
  [base : Module k carrier]
  [tower : IsScalarTower k X.A carrier]
  deg : X.G → Submodule k carrier
  internal : DirectSum.IsInternal deg
  smul_mem {g h : X.G} {a : X.A} {m : carrier} : a ∈ X.deg g → m ∈ deg h → a • m ∈ deg (g + h)

attribute [instance] Mod.group Mod.module Mod.base Mod.tower
attribute [coe] Mod.carrier
instance : CoeSort X.Mod Type := ⟨Mod.carrier⟩

abbrev O : X.Mod where
  carrier := X.A
  deg := X.deg
  internal := DirectSum.Decomposition.isInternal _
  smul_mem a b := SetLike.mul_mem_graded a b

namespace Mod
variable {X} {M N P : X.Mod}

instance : DirectSum.Decomposition M.deg := M.internal.chooseDecomposition
instance : SetLike.GradedSMul X.deg M.deg := ⟨fun _ _ _ _ => M.smul_mem⟩

class Homog (M : X.Mod) (S : Submodule X.A M) : Prop where
  out : S.IsHomogeneous M.deg

structure Hom (M N : X.Mod) where
  hom : M →ₗ[X.A] N
  map_mem {g : X.G} {m : M} : m ∈ M.deg g → hom m ∈ N.deg g

instance instCategory : Category X.Mod where
  Hom := Hom
  id _ := ⟨.id, id⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun h => g.map_mem (f.map_mem h)⟩

instance : CoeFun (M ⟶ N) fun _ => M → N := ⟨fun f => f.hom⟩

theorem hom_injective : Function.Injective (Hom.hom : (M ⟶ N) → _) := by rintro ⟨⟩ ⟨⟩ h; congr
@[ext] theorem hom_ext {f g : M ⟶ N} (h : ∀ m, f m = g m) : f = g := hom_injective (LinearMap.ext h)
@[simp] theorem hom_id : (𝟙 M : M ⟶ M).hom = .id := rfl
@[simp] theorem hom_comp (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = g.hom ∘ₗ f.hom := rfl

abbrev ofHom (M N : X.Mod) (f : M →ₗ[X.A] N) (h : ∀ g, ∀ m ∈ M.deg g, f m ∈ N.deg g) : M ⟶ N := ⟨f, h _ _⟩

end Mod

@[ext] structure Point where
  ideal : Ideal X.A
  [isPrime : ideal.IsPrime]
  [homog : X.Homog ideal]
  relevant : ¬ X.irr ≤ ideal

attribute [instance] Point.isPrime Point.homog

variable {X} in
abbrev Point.toSpec (x : X.Point) : PrimeSpectrum X.A := ⟨x.ideal, x.isPrime⟩

instance : PartialOrder X.Point := .lift Point.ideal fun _ _ => Point.ext
instance : TopologicalSpace X.Point := .induced Point.toSpec inferInstance

variable {X} in
theorem Point.le_def {x y : X.Point} : x ≤ y ↔ x.ideal ≤ y.ideal := .rfl

def zeros (I : Ideal X.A) : Set X.Point := {x | I ≤ x.ideal}

@[simp] theorem mem_zeros {I : Ideal X.A} {x : X.Point} : x ∈ X.zeros I ↔ I ≤ x.ideal := .rfl

variable {X} in
def Point.dim (x : X.Point) : ℕ := (Order.coheight x).toNat

def dim : ℕ := ⨆ x : X.Point, x.dim

section
variable (M : Type*) [AddCommGroup M] [Module X.A M]

def torsion : Submodule X.A M where
  carrier := {m | ∀ a ∈ X.irr, ∃ n : ℕ, a ^ n • m = 0}
  zero_mem' _ _ := ⟨0, smul_zero _⟩
  add_mem' h h' a ha := by
    obtain ⟨i, hi⟩ := h a ha
    obtain ⟨j, hj⟩ := h' a ha
    exact ⟨i + j, by rw [smul_add, pow_add, mul_smul, mul_smul, hj, smul_comm, hi]; simp⟩
  smul_mem' c _ h a ha := (h a ha).imp fun _ e => by rw [smul_comm, e, smul_zero]

def Null : Prop := ∀ m : M, m ∈ X.torsion M

def Coherent : Prop := ∃ S : Submodule X.A M, S.FG ∧ X.Null (M ⧸ S)

def supp : Set X.Point := Point.toSpec ⁻¹' Module.support X.A M

end

variable {X} in
def Point.cone (x : X.Point) : AddSubmonoid X.G where
  carrier := {g | ∃ a ∈ X.deg g, a ∉ x.ideal}
  zero_mem' := ⟨1, SetLike.one_mem_graded _, x.ideal.one_notMem⟩
  add_mem' := fun ⟨a, h, n⟩ ⟨b, h', n'⟩ => ⟨a * b, SetLike.mul_mem_graded h h', x.isPrime.mul_notMem n n'⟩

def Generated (g : X.G) : Prop := ∀ x : X.Point, g ∈ x.cone

def Ample (h : X.G) : Prop := ∀ (x : X.Point) (g : X.G), ∀ᶠ n : ℕ in Filter.atTop, g + n • h ∈ x.cone

structure Polarises (h : X.G) : Prop where
  ample : X.Ample h
  irrelevant {n : ℕ} {a : X.A} : 0 < n → a ∈ X.deg (n • h) → a ∈ X.irr.radical

class Projective : Prop where
  noetherian : IsNoetherianRing k
  finiteType : Algebra.FiniteType k X.A
  fg_zero : (X.deg 0).FG
  fg_group : AddGroup.FG X.G
  exists_polarises : ∃ h, X.Polarises h

attribute [instance] Projective.finiteType Projective.fg_group

instance [X.Projective] : IsNoetherianRing X.A :=
  have := Projective.noetherian X
  Algebra.FiniteType.isNoetherianRing k X.A

class Integral : Prop where
  out : ∃ η : X.Point, η.ideal ≤ X.torsion X.A

def SmoothAlong (I : Ideal X.A) : Prop := ∀ x ∈ X.zeros I, Algebra.IsSmoothAt k x.ideal

@[ext] structure Map (Y : Variety k') (X : Variety k) where
  ring : X.A →+* Y.A
  deg : X.G →+ Y.G
  map_mem {g : X.G} {a : X.A} : a ∈ X.deg g → ring a ∈ Y.deg (deg g)
  irr_le : Y.irr ≤ (X.irr.map ring).radical

namespace Map
variable {X} {Y : Variety k'} {W : Variety k''}

class Linear [Algebra k k'] (f : Map Y X) : Prop where
  commutes (c : k) : f.ring (algebraMap k X.A c) = algebraMap k' Y.A (algebraMap k k' c)

variable (X) in
@[simps] protected def id : Map X X := ⟨.id _, .id _, id, by rw [Ideal.map_id]; exact Ideal.le_radical⟩

@[simps] def comp (f : Map Y X) (g : Map W Y) : Map W X where
  ring := g.ring.comp f.ring
  deg := g.deg.comp f.deg
  map_mem h := g.map_mem (f.map_mem h)
  irr_le := g.irr_le.trans <| Ideal.radical_le_radical_iff.2 <| (Ideal.map_mono f.irr_le).trans <| by
    rw [← Ideal.map_map]; exact Ideal.map_radical_le _

instance : (Map.id X).Linear := ⟨fun _ => rfl⟩

instance [Algebra k k'] {Y : Variety k} {W : Variety k'} (f : Map Y X) (g : Map W Y) [f.Linear] [g.Linear] : (f.comp g).Linear :=
  ⟨fun c => by simp [Linear.commutes]⟩

@[simps] def form (f : Map Y X) (s : X.Form) : Y.Form := ⟨f.deg s.deg, f.ring s.val, f.map_mem s.mem⟩

theorem irr_not_le (f : Map Y X) (y : Y.Point) : ¬ X.irr ≤ y.ideal.comap f.ring := fun h =>
  y.relevant (f.irr_le.trans (y.isPrime.radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 h)))

end Map
end Variety
end RamanujanBound
