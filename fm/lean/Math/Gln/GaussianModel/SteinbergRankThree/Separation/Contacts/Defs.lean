import Gln.GaussianModel.SteinbergRankThree.Separation.DiagonalIdeals
import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Defs

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Tensor L] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

def regular : Set (Ω.Sub Unit) := {X | v.const X ∨ ∃ T ∈ v.frames, ∃ (g : G) (ψ : _), S.Fits T ψ ∧ T.K (g • v.pt) ψ = X}

def slim (V : Set G) (C : ℝ) : Set (Ω.Sub Unit) :=
  {X | ∃ T ∈ v.frames, ∃ (g : G) (ψ : Profile G), tsupport ψ ⊆ V ∧ C * ψ.peak ≤ T.width ∧ T.K (g • v.pt) ψ = X}

structure IsValue (x : Ω.Sub Unit → L.Sub Unit) : Prop where
  rk_eq {X} : X ∈ v.regular → rk (x X) = rk X
  map_perm {X} (g) : X ∈ v.regular → x (perm g X) = perm g (x X)
  rk_sup_le {s : Finset (Ω.Sub Unit)} : ↑s ⊆ v.regular → rk (s.sup x) ≤ rk (s.sup id)

variable [ValuedField L]

def Keeps (t : Finset (Ω.Sub Unit) × ℕ) (x : Ω.Sub Unit → L.Sub Unit) : Prop :=
  ∀ X ∈ t.1, ∀ Y ∈ t.1, v.const X → v.const Y → t.2 * (rk (X ⊔ Y) - rk (red (x X) ⊔ red (x Y))) ≤ 1

structure IsPair (t : Finset (Ω.Sub Unit) × ℕ) (x y : Ω.Sub Unit → L.Sub Unit) : Prop where
  left : v.IsValue x
  right : v.IsValue y
  const {X} : v.const X → x X = y X
  keeps : v.Keeps t x

variable [IsRich Ω]

structure Contacts (V : Set G) (T : Frame Ω G P) (ψ : Profile G) : Prop where
  free {O : Set G} : IsCompact O → O ⊆ V → (∀ u ∈ O, ¬tsupport (ψ.about u) ⊆ tsupport ψ) → ∃ δ > 0, ∀ᶠ t in atTop,
    ∀ (L : Lin) [Tensor L] [ValuedField L] (x : Ω.Sub Unit → L.Sub Unit), v.IsValue x → v.Keeps t x →
      ∀ u ∈ O, δ ≤ exc (red (x (T.K v.pt ψ))) (red (x (T.K (u • v.pt) ψ)))
  gap {𝒳 : Set (Ω.Sub Unit)} {ε : ℝ} : IsCompact 𝒳 → 𝒳 ⊆ v.slim V (T.width / ψ.peak) → 0 < ε → ∃ c > 0, ∀ᶠ t in atTop,
    ∀ (L : Lin) [Tensor L] [ValuedField L] (x y : Ω.Sub Unit → L.Sub Unit), v.IsPair t x y → ∀ θ > 0,
      excMod θ (x (T.K v.pt ψ)) (y (T.K v.pt ψ)) ≤ T.unit * ψ.area / 2 →
        ∃ u ∈ (tsupport ψ)⁻¹ * tsupport ψ, ∀ X ∈ 𝒳, excMod (c * θ) (x (v.act u X)) (y X) ≤ ε
  double {ε : ℝ} : 0 < ε → ∀ᶠ s : ℝ in atTop, ∀ T' ∈ v.frames, s * T.width ≤ T'.width → ∀ δ > 0, ∀ᶠ t in atTop,
    ∀ (L : Lin) [Tensor L] [ValuedField L] (x y : Ω.Sub Unit → L.Sub Unit), v.IsPair t x y → ∀ θ > 0,
      excMod θ (x (T.K v.pt ψ)) (y (T.K v.pt ψ)) ≤ T.unit * ψ.area / 2 →
        ∃ u ∈ (tsupport ψ)⁻¹ * tsupport ψ, exc (red (x (T.K (u • v.pt) ψ))) (red (y (T.K v.pt ψ))) ≤ δ ∧
          excMod (2 * θ) (x (T'.K (u • v.pt) (s • ψ))) (y (T'.K v.pt (s • ψ))) ≤ ε * (T'.unit * (s • ψ).area)

def HasContacts : Prop := ∃ V ∈ 𝓝 1, ∀ ψ : Profile G, ψ ≠ 0 → tsupport ψ ⊆ V → ∃ w, ∀ T ∈ v.frames, w ≤ T.width → v.Contacts V T ψ

end SteinbergRankThree.Surface.Var
