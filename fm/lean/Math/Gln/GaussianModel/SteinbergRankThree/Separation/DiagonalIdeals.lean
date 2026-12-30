import Gln.GaussianModel.SteinbergRankThree.Surface.GroundField

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P]

structure Frame.Apart (s : Set (Frame Ω G P)) (w : ℝ) (l : List (Frame Ω G P)) : Prop where
  mem : ∀ T ∈ l, T ∈ s
  wide : ∀ T ∈ l, w ≤ T.width
  sites : l.Pairwise fun T T' => Disjoint T.sites T'.sites

structure Frame.Ideals (s : Set (Frame Ω G P)) (V : Set G) (C : ℝ) : Prop where
  disjoint {ψ φ : Profile G} : tsupport ψ ⊆ V → tsupport φ ⊆ V → Disjoint (tsupport ψ) (tsupport φ) →
    ∃ w, ∀ T T', Apart s w [T, T'] → T.space ⊓ T'.space ≤ T.D T' ψ ⊔ T.D T' φ
  triangle {α β χ : Profile G} {T₀ T₁ T₂} : tsupport α ⊆ V → tsupport β ⊆ V → tsupport χ ⊆ V →
    (∀ u ∈ tsupport α, ∀ v ∈ tsupport β, α u + β v < χ (v * u)) → Apart s (C * (α.peak + β.peak + χ.peak)) [T₀, T₁, T₂] →
      T₀.D T₂ χ ⊓ T₁.space ≤ T₀.D T₁ α ⊔ T₁.D T₂ β
  mul_le {ψ φ χ : Profile G} : tsupport ψ ⊆ V → tsupport φ ⊆ V → (∀ u ∈ tsupport χ, χ u < ψ u + φ u) →
    ∃ (ε : Profile G) (w : ℝ), 0 < ε 1 ∧ tsupport ε ⊆ V ∧ ∀ T₀ T₀' T₁ T₁', Apart s w [T₀, T₀', T₁, T₁'] →
      T₀.D T₀' ψ ⊓ T₁.D T₁' φ ≤ T₀.D T₀' χ ⊔ (T₀.D T₁ ε ⊔ T₀'.D T₁' ε)
  le_mul {ψ : Profile G} {O : Set G} : IsOpen O → tsupport ψ ⊆ O → O ⊆ V →
    ∃ (χ ε : Profile G) (w : ℝ), tsupport χ ⊆ O ∧ 0 < ε 1 ∧ tsupport ε ⊆ V ∧ ∀ T₀ T₀' T₁ T₁', Apart s w [T₀, T₀', T₁, T₁'] →
      T₀.D T₀' χ ⊓ (T₁.space ⊓ T₁'.space) ≤ T₀.D T₀' ψ ⊓ T₁.D T₁' ψ ⊔ (T₀.D T₁ ε ⊔ T₀'.D T₁' ε)

def Surface.Ideals (S : Surface Ω G P) : Prop := ∃ V ∈ 𝓝 1, ∃ C, Frame.Ideals S.frames V C

end SteinbergRankThree
