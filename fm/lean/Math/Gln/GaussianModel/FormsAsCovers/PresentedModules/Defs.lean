import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.Defs

noncomputable section
namespace FormsAsCovers.Language
open CategoryTheory Limits RamanujanBound Finset GenericFibreTheory.Test
open FormsAsCovers.Shear.Good (Short)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} (𝔸 : Axes 𝒜 r) (g : G)
  {𝓜 C : Type*} [Category 𝓜] [Abelian 𝓜] [Category C] [Abelian C] [SemiLength C] (b : ℕ)

structure IsTestOn (L : ℝ) (V : 𝓜 ⥤ GrMod 𝒜 C) (t : 𝓜 → ℝ) : Prop where
  nonneg : 0 ≤ L
  super {X Y Z : 𝓜} : Short X Y Z → t X + t Z ≤ t Y
  sub {X Y Z : 𝓜} : Short X Y Z → t Y ≤ t X + t Z + L * ∑ a ∈ Icc (-b : ℤ) b, (koszulHomologyLength 𝔸 g (V.obj X) a + koszulHomologyLength 𝔸 g (V.obj Z) a)
  sum (X Y : 𝓜) : t (X ⊞ Y) = t X + t Y
  near {X Y : 𝓜} (f : X ⟶ Y) : |t X - t Y| ≤ L * ∑ a ∈ Icc (-b : ℤ) b, isoError ((V.map f).app (deg 𝔸 g a))
