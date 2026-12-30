import Gln.GaussianModel.SteinbergRankThree.Frames.RationalField
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Defs

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ]

section
variable (v : S.Var)

structure Corrects : Prop where
  widen {T T' α} : T ∈ v.frames → T' ∈ v.frames → S.Fits T α → α ≠ 0 → T.width < T'.width → ∀ ε > 0, Into v.const ε (v.pad T α) (v.pad T' α)
  thin : ∃ C > 0, ∀ᶠ α : Profile G in thin G, ∀ δ > 0, ∀ᶠ β in thin G, ∀ {ε ε' w w' X Y}, C * α.peak ≤ w → C * α.peak ≤ w' →
    v.Has ε w α X → v.Has ε' w' β Y → v.Has (ε + ε' + δ) w β (X * Y)
  step : ∃ ε₀ > 0, ∃ r₀ : ℕ, ∀ᶠ γ : Profile G in Maass.thin G, ∀ᶠ β : Profile G in Maass.thin G, ∀ r ≥ r₀, ∀ {s w ε : ℝ} {X Y}, 0 < s →
    s * r / 8 ≤ w → v.Has ε₀ s (s • γ) X → v.Has ε w (s • β) Y → v.Has (ε + 2 * 2⁻¹ ^ r) (w + s * r / 2) (s • β) (X ^ r * Y)
  power : ∃ ε₀ > 0, ∃ c > 0, ∀ᶠ γ : Profile G in Maass.thin G, ∀ ε > 0, ∀ᶠ w : ℝ in atTop, ∀ᶠ β : Profile G in Maass.thin G, ∀ (m : ℕ) {s X Y}, 0 < s →
    v.Has ε₀ s (s • γ) X → v.Has ε (s * w) (s • β) Y → w ≤ m → v.Has (2 * ε) (s * (c * m)) (s • β) (X ^ m * Y)

def HasWronskians (κ : ℝ) : Prop := ∃ C > 0, ∀ h > 0, ∀ᶠ m : ℕ in atTop, ∀ {t w w' : ℝ}, 0 < t → C * t ≤ w → C * (m * t) ≤ w' →
  ∀ᶠ ψ in plateau G t, ∀ᶠ α in thin G, ∀ {ε ε' X Y}, v.Has ε w ψ X → v.Has ε' w' α Y →
    v.Has (m * ε + ε' + h) (m * (w + (κ - min h κ) * t) + w') α (X ^ m * Y)

variable [v.Pointed]

def JetsAdd (ψ : Profile G) (c : ℝ) : Prop :=
  ∀ {N A B : Ω.Sub Unit} {d}, A ≤ N → v.IsJets ψ A B → v.DegLe (sys N A) d → v.DegLe (sys N B) (d + c)

def HasJetDegrees (κ : ℝ) : Prop := ∀ t > 0, ∀ h > 0, ∀ᶠ ψ in plateau G t, v.JetsAdd ψ ((κ + h) * t)

end

namespace Symmetries
variable {v : S.Var} (R : v.Symmetries Φ)

structure ThickPointsRational : Prop where
  mem {ι : Type} [Finite ι] {E : Profile G} {A : Ω.Sub ι} {τ} : tsupport E ⊆ S.nhd → E ≠ 0 → τ ∈ Set.Ioo 0 1 → R.field A → R.field (v.shade E τ A)
  act {ι : Type} [Finite ι] {E : Profile G} {A : Ω.Sub ι} {τ} (φ) : tsupport E ⊆ S.nhd → tsupport ((R.scaling φ).app E) ⊆ S.nhd → E ≠ 0 →
    τ ∈ Set.Ioo 0 1 → R.field A → R.act φ (v.shade E τ A) = v.shade ((R.scaling φ).app E) τ (R.act φ A)

def conj (φ : Φ) (X : Sys Ω) : Sys Ω := X.map (R.act φ).toPPoint

structure Has (t : Finset Φ) (ε w : ℝ) (α : Profile G) (X : Sys Ω) : Prop where
  «over» : X.Over R.const R.field
  has {φ} : φ ∈ t → v.Has ε ((R.scaling φ).scale * w) ((R.scaling φ).app α) (R.conj φ X)

def HasFractions : Prop := ∀ {w : ℝ} {ψ : Profile G}, ψ ≠ 0 → tsupport ψ ⊆ S.nhd → S.bound * ψ.peak ≤ w → ∀ ε > 0,
  ∃ B : Ω.Sub Unit, R.Bounded B ∧ ∀ s, v.Has ε (exp s * w) (exp s • ψ) (sys ⊤ (R.act (R.Fr s) B))

variable [v.Pointed]

structure DegLe (t : Finset Φ) (X : Sys Ω) (d : ℝ) : Prop where
  «over» : X.Over R.const R.field
  le {φ} : φ ∈ t → v.DegLe (R.conj φ X) ((R.scaling φ).scale * d)

def Reaches (t : Finset Φ) (ρ : ℝ) : Prop := ∀ w > 0, ∀ ε > 0, ∃ᶠ α in thin G, ∃ X, R.Has t ε w α X ∧ R.DegLe t X (ρ * w)

def Coarsens : Prop := ∀ (t : Finset Φ), ∀ ε > 0, ∃ δ > 0, ∀ w > 0, ∀ h > 0, ∀ {ψ : Profile G}, ψ ≠ 0 →
  (∀ φ ∈ t, S.nhd ∈ 𝓝ˢ (tsupport ((R.scaling φ).app ψ))) → S.bound * ψ.peak ≤ w → ∀ᶠ α in thin G, ∀ {X d c}, R.Has t δ w α X → R.DegLe t X d →
    (∀ φ ∈ t, v.JetsAdd ((R.scaling φ).app ψ) ((R.scaling φ).scale * c)) → ∃ Y, R.Has t ε w ψ Y ∧ R.DegLe t Y (d + h + c)

end Symmetries
end SteinbergRankThree.Surface.Var
