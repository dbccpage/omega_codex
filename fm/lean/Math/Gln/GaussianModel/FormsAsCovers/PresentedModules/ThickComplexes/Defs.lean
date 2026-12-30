import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.Defs

noncomputable section
namespace FormsAsCovers.Language.Thick
open CategoryTheory Limits RamanujanBound Finset Filter Topology GenericFibreTheory.Test
open FormsAsCovers.Shear.Good (Short)

variable {G B S : Type} [AddCommGroup G] [Module ℝ G] [Ring B] [SetLike S B] (𝒜 : G → S) (h : G)

structure Narrow where
  sec : ℝ → Set B
  mem {δ s} : s ∈ sec δ → s ∈ 𝒜 (δ • h)
  nonempty {δ} : 0 < δ → (sec δ).Nonempty
  mul {δ ε s t} : s ∈ sec δ → t ∈ sec ε → t * s ∈ sec (δ + ε)
  fresh {δ s} : s ∈ sec δ → ∀ T : Finset B, ∃ θ ∈ 𝒜 0, ∃ θ' ∈ 𝒜 0, θ * s * θ' ∈ sec δ ∧ ∀ x ∈ T, Commute (θ * s * θ') x

variable {𝒜 h} {C : Type*} [Category C] [Abelian C] [SemiLength C]

namespace Narrow
variable (N : Narrow 𝒜 h) (M : GrMod 𝒜 C) (a : G)

def InjectiveAt : Prop := ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ N.sec δ, len (M.obj a) ≤ rank (M.act a (a + δ • h) s) + ε

def OntoAt : Prop := ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ N.sec δ, len (M.obj a) ≤ rank (M.act (a - δ • h) a s) + ε

def ThickAt : Prop := N.InjectiveAt M a ∧ N.OntoAt M a

def IsThick : Prop := ∀ a, ∀ᶠ t : ℝ in cocountable, N.ThickAt M (a + t • h)

end Narrow

variable [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] {r : ℕ} (𝔸 : Axes 𝒜 r) (g : G) (b : ℕ)

variable (h) in
def Factors : Prop := ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ (n : ℕ) (y : Fin n → Subring.center B), (∀ i, (y i).1 ∈ 𝒜 (δ • h)) ∧ ∀ j, 𝔸.x j ∈ Ideal.span (.range fun i => (y i).1)

structure IsRowTestOn (P : GrMod 𝒜 C → Prop) (L : ℝ) (t : GrMod 𝒜 C → ℝ) : Prop where
  nonneg : 0 ≤ L
  super {X Y Z : GrMod 𝒜 C} : P Y → Short X Y Z → t X + t Z ≤ t Y
  sub {X Y Z : GrMod 𝒜 C} : P Y → Short X Y Z → t Y ≤ t X + t Z + L * ∑ a ∈ Icc (-b : ℤ) b, (koszulHomologyLength 𝔸 g X a + koszulHomologyLength 𝔸 g Z a)
  sum {X Y : GrMod 𝒜 C} : P X → P Y → t (X ⊞ Y) = t X + t Y
  near {X Y : GrMod 𝒜 C} (f : X ⟶ Y) : P X → P Y → |t X - t Y| ≤ L * ∑ a ∈ Icc (-b : ℤ) b, isoError (f.app (deg 𝔸 g a))

end FormsAsCovers.Language.Thick
