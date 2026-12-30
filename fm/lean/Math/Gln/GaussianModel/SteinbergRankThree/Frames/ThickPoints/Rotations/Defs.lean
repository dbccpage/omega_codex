import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Cell

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P]

namespace Rotations
variable (k : SubField Ω) (x : P) (V : Set G) (τ : ℝ)

def Turns (T : Fin 4 → Frame Ω G P) (s t N : ℝ) : Prop := ∀ {U Y Z : Ω.Sub Unit} {E E' φ φ' α β β' : Profile G} {η ε : ℝ},
  k U → k Y → k Z → On ((T 0).sites ∪ (T 3).sites)ᶜ U →
  On ((T 0).sites ∪ (T 1).sites ∪ (T 2).sites)ᶜ Y → On ((T 0).sites ∪ (T 1).sites ∪ (T 2).sites)ᶜ Z →
  U ≤ (T 1).space ⊓ (T 2).space → Y ≤ (T 3).space → Z ≤ (T 3).space →
  (∀ ψ ∈ [E, φ, φ', β], tsupport ψ ⊆ V ∧ ψ.peak ≤ τ) → φ.peak ≤ s → φ'.peak ≤ t → β'.Inside β → (∀ h, E' h < E h → t + 3 * s ≤ E' h) →
  0 < η → η ≤ τ → (∀ h, 0 < φ h ∨ 0 < φ' h → η ≤ α h) → 0 < ε →
    ∃ (n : ℕ) (u : Fin n → G), n * η ^ 4 ≤ N ∧ ∃ V' ∈ 𝓝 (1 : G), ∃ δ > 0, ∀ (m : ℕ) (ψ : Fin m → Profile G) (g : Fin m → G),
      (∀ j, tsupport (ψ j) ⊆ V') → volume.real {h | 0 < E h ∧ ∀ j, ψ j (h * (g j)⁻¹) < τ} ≤ δ →
        exc (U ⊓ (Y ⊓ (T 0).K x E')) ((T 1).K x φ ⊔ (T 2).K x φ' ⊔ (Z ⊔ (T 0).D (T 3) β' ⊔ (T 0).K x E)) ≤
          ∑ b, ∑ j, exc (U ⊓ (Y ⊓ (T 0).space))
            ((T 1).K (u b • x) α ⊔ (T 0).D (T 2) (α.about (u b * (g j)⁻¹)) ⊔ (Z ⊔ (T 0).D (T 3) β ⊔ (T 0).K (g j • x) (ψ j))) + ε

def Divides (T T' : Frame Ω G P) : Prop := ∀ {Y Z : Ω.Sub Unit} {E E' E'' β β' : Profile G} {a : ℝ},
  k Y → k Z → On T.sitesᶜ Y → On (T.sites ∪ T'.sites)ᶜ Z → Y ≤ T'.space → (∀ ψ ∈ [E, β], tsupport ψ ⊆ V ∧ ψ.peak ≤ τ) → β'.Inside β →
  E' ≤ E → E'.peak < a → (∀ h, 0 < E'' h → E'' h + a ≤ E h) →
    exc (Y ⊓ T.space) (Z ⊔ T.D T' β' ⊔ T.K x E'') ≤ exc (Y ⊓ T.K x E') (Z ⊔ T.D T' β ⊔ T.K x E)

end Rotations

def Surface.Var.Rotates {S : Surface Ω G P} (v : S.Var) : Prop := ∃ C : ℕ, ∃ V ∈ 𝓝 (1 : G), ∃ F ⊆ v.frames,
  (∀ (w : ℝ) (R : Set Site), R.Countable → ∃ T ∈ F, w ≤ T.width ∧ Disjoint T.sites R) ∧
    ∃ᶠ x in S.generic, v.Rational x ∧ ∀ {T : Fin 4 → Frame Ω G P} {τ : ℝ}, (∀ i, T i ∈ F ∧ C * τ ≤ (T i).width) →
      (Pairwise fun i j => Disjoint (T i).sites (T j).sites) → Rotations.Divides v.const x V τ (T 0) (T 3) ∧
        ∀ {s t : ℝ}, 0 < s → 0 < t → t + 3 * s ≤ τ → Rotations.Turns v.const x V τ T s t ((τ / s) ^ C * τ ^ 4)

end SteinbergRankThree
