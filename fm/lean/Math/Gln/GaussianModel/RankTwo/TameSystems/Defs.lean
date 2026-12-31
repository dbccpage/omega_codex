import Gln.GaussianModel.MaassForms.Variety.Classes
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
noncomputable section

def skewHt {L : Lin} [World L] {κ : Type} [Finite κ] (u v : ℝ) (A : L.Sub κ) : ℝ :=
  ⨅ B : {B : L.Sub κ // Bdl B}, ht B.1 + u * exc B.1 A + v * exc A B.1

namespace Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] (𝓕 : Varieties Ω (Fin 2))

@[irreducible] def OnSurface.dot : 𝓕.Cl →ₗ[ℝ] 𝓕.Cl →ₗ[ℝ] ℝ :=
  ((LinearMap.mul ℝ 𝓕.Chow).compl₁₂ (SymmetricAlgebra.ι ℝ 𝓕.Cl) (SymmetricAlgebra.ι ℝ 𝓕.Cl)).compr₂ 𝓕.inter
export OnSurface (dot)

theorem dot_apply (ξ η : 𝓕.Cl) : 𝓕.dot ξ η = 𝓕.inter (ξ * η) := by unfold dot; rfl

variable {𝓕} in
def NumLe (ξ η : 𝓕.Cl) : Prop := ∀ ⦃α⦄, Nef α → 𝓕.dot α ξ ≤ 𝓕.dot α η

@[inherit_doc] scoped infix:50 " ≼ " => NumLe

section Norm
variable (X : ∀ n, Sys (Ω n))

def tail (u : ℝ) : ℝ := ∑ i, (𝓕.deg X i - 𝓕.tilt X i u)

def skew (i : Fin 2) (u v : ℝ) : ℝ := 𝓕.lim fun n =>
  skewHt (u * 𝓕.unit n) (v * 𝓕.unit n) (((𝓕.term n).height i).emb ((X n).source ⊓ (X n).kernel)) / (X n).rank / 𝓕.unit n

def upper (i : Fin 2) (u : ℝ) : ℝ := 𝓕.deg X i - ⨆ v : ℕ, 𝓕.skew X i u v

def lower (i : Fin 2) (v : ℝ) : ℝ := 𝓕.deg X i - ⨆ u : ℕ, 𝓕.skew X i u v

def SquaresLe (f : ℝ → ℝ) (q : ℝ) : Prop := ∀ R, 0 ≤ R → 2 * ∫ u in (0)..R, f u ≤ q

structure NormLe (b : ℝ) : Prop where
  rational : 𝓕.Rational X
  nonneg : 0 ≤ b
  upper : SquaresLe (fun u => ∑ i, 𝓕.upper X i u) (b ^ 2)
  lower : SquaresLe (fun u => ∑ i, 𝓕.lower X i u) (b ^ 2)

structure UpperLe (b : ℝ) : Prop where
  rational : 𝓕.Rational X
  nonneg : 0 ≤ b
  le : SquaresLe (fun u => ∑ i, 𝓕.upper X i u) (b ^ 2)

structure LowerLe (b : ℝ) : Prop where
  rational : 𝓕.Rational X
  nonneg : 0 ≤ b
  le : SquaresLe (fun u => ∑ i, 𝓕.lower X i u) (b ^ 2)

def Tame : Prop := ∃ b, 𝓕.NormLe X b

end Norm

variable (X Y : ∀ n, (Ω n).Sub Unit)

abbrev quot (n) : Sys (Ω n) := sys ⊤ (Y n)

def corank : ℝ := 𝓕.lim fun n => 1 - rk (Y n)

def gap : ℝ := 𝓕.lim fun n => dist (X n) (Y n)

structure Subsheaf : Prop where
  field : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (Y n)
  rational : 0 < 𝓕.corank Y → 𝓕.Rational (quot Y)

def chern : 𝓕.Cl := 𝓕.corank Y • 𝓕.cls (quot Y)

def trunc (α : 𝓕.Cl) (τ : ℝ) (Y : ∀ n, (Ω n).Sub Unit) : ℝ := ⨅ X : {X // 𝓕.Subsheaf X}, 𝓕.dot α (𝓕.chern X.1) + τ * 𝓕.gap X.1 Y

def slack (α : 𝓕.Cl) (Y : ∀ n, (Ω n).Sub Unit) (τ : ℝ) : ℝ := 𝓕.dot α (𝓕.chern Y) - 𝓕.trunc α τ Y

end Varieties
end
end Maass
