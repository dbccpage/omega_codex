import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.MeanRadiusDefs
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

structure JetSlopeBounds where
  frames : Set (Frame Ω G P)
  C : ℝ
  V : Set G
  subset : frames ⊆ v.frames
  exists_frame {w : ℝ} : 0 < w → ∃ T ∈ frames, T.width = w
  move_mem {T} : T ∈ frames → ∀ g, T.move g ∈ frames
  bound_le : S.bound ≤ C
  V_mem : V ∈ 𝓝 1
  V_subset : V ⊆ S.nhd
  lower {T₀ T T'} {ψ : Profile G} {ε : ℝ} : T₀ ∈ frames → T ∈ frames → T' ∈ frames → ψ ≠ 0 → tsupport ψ ⊆ V → C * ψ.peak ≤ T₀.width →
    C * ψ.peak ≤ T.width → T'.width < T₀.width + T.width → 0 < ε → ∀ᶠ β in thin G, Into v.const ε (v.pad T' β) (v.pad T₀ β * v.pad T ψ)
  leaf {T₀ T L} {ψ : Profile G} {b : ℝ} : T₀ ∈ frames → T ∈ frames → L ∈ frames → Disjoint T.sites L.sites → ψ ≠ 0 → tsupport ψ ⊆ V →
    C * ψ.peak ≤ T₀.width → C * ψ.peak ≤ T.width → 0 < b → b < T₀.width + T.width + L.width → ∀ᶠ α in thin G, ∀ ε > 0, ∀ᶠ β in thin G,
      v.Has ε b β (v.pad T₀ β * sys (T.space ⊓ L.space) (T.D L α ⊔ T.K v.pt ψ))
  upper {T₀ T T'} {ψ : Profile G} {ε : ℝ} : T₀ ∈ frames → T ∈ frames → T' ∈ frames → ψ ≠ 0 → tsupport ψ ⊆ V → C * ψ.peak ≤ T₀.width →
    C * ψ.peak ≤ T.width → T₀.width + T.width + C * ψ.peak ≤ T'.width → 0 < ε → ∀ᶠ β in thin G, Into v.const ε (v.pad T₀ β * v.pad T ψ) (v.pad T' β)

class Twists : Prop where
  out : Nonempty v.JetSlopeBounds

variable [v.Pointed]

def HasPadDegrees (κ : ℝ) : Prop :=
  ∀ {T ψ}, T ∈ v.frames → S.Fits T ψ → ψ ≠ 0 → v.H ⬝ v.variety.cls (v.pad T ψ) ≤ T.width + κ * ψ.peak

def Bogomolov : Prop := ∀ {X}, v.variety.Finite X → v.DegLe X (v.H ⬝ v.variety.cls X)

def RadiiAdd : Prop := ∀ {X Y : Sys Ω} {T T₁ T₂ r₁ r₂ ε}, X.Over v.const v.field → Y.Over v.const v.field → T ∈ v.frames → T₁ ∈ v.frames →
  T₂ ∈ v.frames → 0 < r₁ → 0 < r₂ → 0 < ε → ∃ s ∈ thin G, ∀ α₁ ∈ s, ∀ α₂ ∈ s, ∀ Z : Sys Ω, Z.IsSub v.const (v.pad T₂ α₂ * Y) →
    ε * (v.pad T₂ α₂ * Y).rank ≤ Z.rank → ∀ r, (Z = v.pad T₂ α₂ * Y ∧ r = r₂ ∨ r = r₂ + r₂ ^ 2 / ε) → ∀ᶠ α in thin G,
      v.rad α₁ r₁ (v.pad T₁ α₁ * X) + v.rad α₂ r₂ Z - ε ≤ v.rad α (r₁ + r) (v.pad T α * (v.pad T₁ α₁ * X * Z))

end SteinbergRankThree.Surface.Var
