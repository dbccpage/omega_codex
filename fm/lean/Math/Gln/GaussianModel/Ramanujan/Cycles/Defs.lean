import Gln.GaussianModel.Ramanujan.Cycles.Devissage
import Gln.GaussianModel.Ramanujan.Variety.Cohomology

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X : Variety k} {Y : Variety k'} {W : Variety k''} {Γ M : Type} [Group Γ]
  [AddCommGroup M] [Module ℂ M] {B : Type*} [AddCommGroup B] [Module ℂ B]

namespace Covering
variable (C : X.Covering Γ) (ρ : Representation ℂ Γ M)

class Smooth : Prop where
  out : X.SmoothAlong C.I

def dom (c : X.Point → M) : Set X.Point := {x | x ∈ C.Z ∧ ∀ y, x ≤ y → c x = ρ (C.move x y) (c y)}

def spread (x : X.Point) (m : M) (y : X.Point) : M := ρ (C.move x y)⁻¹ m

inductive Relation : ((X.Point × X.Mod) →₀ M) → Prop
  | junk {x V} (m) : ¬ (x ∈ C.Z ∧ Mod.Over V x) → Relation (.single (x, V) m)
  | null {x} {V : X.Mod} (m) : X.Null V → Relation (.single (x, V) m)
  | exact {x} {U V W : X.Mod} (f : U ⟶ V) (g : V ⟶ W) (m) : V.Over x → Injective f → Exact f g → Surjective g →
    Relation (.single (x, V) m - (.single (x, U) m + .single (x, W) m))
  | spec {x y} {V : X.Mod} (m) : x ∈ C.Z → x ≤ y → V.Over y → Relation (.single (x, V) (ρ (C.move x y) m) - .single (y, V) m)

def Test : Type 1 := ((X.Point × X.Mod) →₀ M) ⧸ Submodule.span ℂ {r | C.Relation ρ r}

instance : AddCommGroup (C.Test ρ) := inferInstanceAs (AddCommGroup (_ ⧸ Submodule.span ℂ {r | C.Relation ρ r}))
instance : Module ℂ (C.Test ρ) := inferInstanceAs (Module ℂ (_ ⧸ Submodule.span ℂ {r | C.Relation ρ r}))

def symbol (x : X.Point) (V : X.Mod) : M →ₗ[ℂ] C.Test ρ := Submodule.mkQ _ ∘ₗ Finsupp.lsingle (x, V)

def gen (x : X.Point) : M →ₗ[ℂ] C.Test ρ := C.symbol ρ x x.sheaf

@[irreducible] def of (c : X.Point → M) : X.Mod → C.Test ρ :=
  Classical.epsilon fun L => IsAdditive (C.dom ρ c) L ∧ ∀ x ∈ C.dom ρ c, ∀ V : X.Mod, V.Over x → L V = C.symbol ρ x V (c x)

structure IsRule (l : (X.Point → M) → X.Mod → B) : Prop where
  additive (c) : IsAdditive (C.dom ρ c) (l c)
  linear {V : X.Mod} {c c' c''} (a b : ℂ) : V.IsCoherentSupportedIn (C.dom ρ c) → V.IsCoherentSupportedIn (C.dom ρ c') → (∀ x ∈ X.supp V, c'' x = a • c x + b • c' x) →
    l c'' V = a • l c V + b • l c' V

def below (j : ℕ) : Submodule ℂ (C.Test ρ) := .span ℂ {t | ∃ c V, Mod.IsCoherentSupportedIn V (C.dom ρ c) ∧ (∀ x ∈ X.supp V, x.dim < j) ∧ C.of ρ c V = t}

@[ext] structure Hom (D : Y.Covering Γ) (C : X.Covering Γ) extends Map Y X where
  mem_Z {y} : y ∈ D.Z ↔ toMap.pt y ∈ C.Z
  move_eq {y z} : y ∈ D.Z → y ≤ z → D.move y z = C.move (toMap.pt y) (toMap.pt z)

abbrev hom (f : Map Y X) : (C.comap f).Hom C := ⟨f, f.le_pt.symm, fun _ _ => rfl⟩

protected abbrev Hom.id : C.Hom C := ⟨.id X, by simp only [Map.pt_id, implies_true], by simp⟩

variable {C} in
abbrev Hom.comp {D : Y.Covering Γ} {E : W.Covering Γ} (f : D.Hom C) (g : E.Hom D) : E.Hom C := 
  ⟨f.toMap.comp g.toMap, by intro y; rw [g.mem_Z, f.mem_Z, Map.pt_comp], fun h l => by
    rw [g.move_eq h l, f.move_eq (g.mem_Z.1 h) (g.pt_mono l), Map.pt_comp, Map.pt_comp]⟩

variable (X Γ) in
@[simps] protected def trivial (I : Ideal X.A) [X.Homog I] : X.Covering Γ := ⟨I, fun _ _ => 1, by simp⟩

end Covering

namespace Test
variable {C : X.Covering Γ} {ρ : Representation ℂ Γ M}

@[irreducible] def lift (l : X.Point → X.Mod → M → B) : C.Test ρ →ₗ[ℂ] B :=
  Classical.epsilon fun φ => ∀ x ∈ C.Z, ∀ V : X.Mod, V.Over x → ∀ m, φ (C.symbol ρ x V m) = l x V m

def extend (l : (X.Point → M) → X.Mod → B) : C.Test ρ →ₗ[ℂ] B := lift fun x V m => l (C.spread ρ x m) V

def twist (g : X.G) : Module.End ℂ (C.Test ρ) := extend fun c V => C.of ρ c (V.twist g)

def times (N : X.Mod) : Module.End ℂ (C.Test ρ) := extend fun c V => C.of ρ c (V.tensor N)

def todd (g : X.G) : Module.End ℂ (C.Test ρ) := ∑ i ∈ Finset.range (X.dim + 1), (i + 1 : ℂ)⁻¹ • (1 - twist (-g)) ^ i

def chern (g : X.G) : Module.End ℂ (C.Test ρ) := todd g * (1 - twist (-g))

def degree (φ : X.Point → M →ₗ[ℂ] B) : C.Test ρ →ₗ[ℂ] B := lift fun x V m => V.euler 0 • φ x m

end Test
end RamanujanBound.Variety
