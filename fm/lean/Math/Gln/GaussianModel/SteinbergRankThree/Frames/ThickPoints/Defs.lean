import Gln.GaussianModel.SteinbergRankThree.Frames.RationalField
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Defs

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ]

section
variable (v : S.Var)

@[irreducible] def floor (τ : ℝ) (A : Ω.Sub Unit) : Ω.Sub Unit := greatestMax (fun Y => v.const Y) fun Y => τ * rk Y - exc Y A

def Isolates (δ w : ℝ) (ψ β : Profile G) (Y A : Ω.Sub Unit) : Prop :=
  ∀ T ∈ v.frames, w ≤ T.width → ∀ U : Set Site, U.Countable → Disjoint T.sites U → On (T.sites ∪ U)ᶜ Y → On (T.sites ∪ U)ᶜ A →
    ∃ C D Y', v.const C ∧ v.const D ∧ v.field Y' ∧ On (T.sites ∪ U)ᶜ C ∧ On Uᶜ D ∧ On (T.sites ∪ U)ᶜ Y' ∧ D ≤ T.space ∧
      rk C ≤ exc ⊤ A ∧ exc ⊤ (C ⊔ A) ≤ δ * exc ⊤ A ∧ exc Y' Y ≤ δ * exc ⊤ A ∧
        exc D (T.K v.pt β ⊔ A ⊓ T.space) ≤ δ * exc ⊤ A * (T.unit * β.area) ∧
          exc (C ⊓ T.space) (D ⊔ Y' ⊓ T.space) ≤ (1 + δ) * exc ⊤ A * (T.unit * ψ.area)

def KeepsShares (δ : ℝ) (U : Set Site) (A C : Ω.Sub Unit) (σ : ℝ → Ω.Sub Unit) : Prop :=
  ∀ Y, v.const Y → On Uᶜ Y → |(∫ τ in 0..1, exc Y (σ τ)) - exc Y A * exc ⊤ C| ≤ δ * (exc ⊤ A * exc ⊤ C)

structure Matches (ε K : ℝ) (ψ : Profile G) (M : Ω.Sub Unit) (σ Z : ℝ → Ω.Sub Unit) : Prop where
  le : ∫ τ in 0..1, exc (σ (τ / K)) (v.shade ψ τ M) ≤ ε * exc ⊤ M
  ge : ∫ τ in 0..1, exc (v.shade ψ τ M) (σ (τ / K) ⊔ Z τ) ≤ ε * exc ⊤ M

end

namespace Symmetries
variable {v : S.Var} (R : v.Symmetries Φ) (s : Finset Φ) (ψ : Profile G)

def weight (Y A : Ω.Sub Unit) : ℝ := (∑ φ ∈ s, v.acts ((R.scaling φ).app ψ) (R.act φ Y) (R.act φ A)) / s.card

@[irreducible] def shade (τ : ℝ) (A : Ω.Sub Unit) : Ω.Sub Unit := greatestMax (fun Y => R.field Y) fun Y => τ * rk Y - R.weight s ψ Y A

structure IsShade (c : ℝ) (M : Ω.Sub Unit) (σ : ℝ → Ω.Sub Unit) : Prop where
  mem (τ) : R.field (σ τ)
  on {U} : On U M → ∀ τ, On U (σ τ)
  mono : Monotone σ
  top : σ 1 = ⊤
  integral : ∫ τ in 0..1, exc ⊤ (σ τ) = exc ⊤ M
  stable {τ Y} : 0 ≤ τ → R.field Y → c * (v.acts ψ (σ τ ⊔ Y) M - v.acts ψ Y M) ≤ τ * exc (σ τ) Y

def HasIsolation : Prop := ∀ (s : Finset Φ), ∀ t > 0, ∀ δ > 0, ∀ᶠ ψ in plateau G t, ∃ Y A w, R.field Y ∧ R.field A ∧ 0 < exc ⊤ A ∧
  (∀ φ ∈ s, v.acts ((R.scaling φ).app ψ) (R.act φ Y) (R.act φ A) ≤ δ * exc ⊤ A) ∧
    ∀ᶠ β in thin G, ∀ φ ∈ s, v.Isolates δ w ((R.scaling φ).app ψ) ((R.scaling φ).app β) (R.act φ Y) (R.act φ A)

def Imitated (ε : ℝ) (A : Ω.Sub Unit) : Prop := ∀ U : Set Site, U.Countable → On U A → ∃ B, R.field B ∧ ∃ b ≥ (0 : ℝ),
  ∀ φ ∈ s, ∀ Y, On U Y → |v.acts ((R.scaling φ).app ψ) Y (R.act φ A) - b * exc Y (R.act φ B)| ≤ ε

def HasApproximations : Prop := ∀ (s : Finset Φ) {A}, R.field A → ∀ t > 0, ∀ ε > 0, ∀ᶠ ψ in plateau G t, R.Imitated s ψ ε A

end Symmetries
end SteinbergRankThree.Surface.Var
