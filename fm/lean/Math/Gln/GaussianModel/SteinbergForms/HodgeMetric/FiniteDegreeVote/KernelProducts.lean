import Gln.GaussianModel.SteinbergForms.Variety.Similarity

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Maass

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P']

def Cell.Room (α B A C : Cell G) : Prop :=
  ∀ u, ∀ v ∈ α.supp, v * u ∈ B.supp → ∀ a, a = 0 ∨ (u, a) ∈ A → (u, a + (7 : ℝ) • (α.peak ⊔ B.peak)) ∈ C

def Frames.GeneratesAt (S : Frames Ω G P) (s : Set (Frame Ω G P)) (x : P) : Prop := ∀ ⦃T T' A B C α⦄, T ∈ s → T' ∈ s → S.Fits T C → S.Fits T' B →
  S.Fits T α → S.Fits T' α → Disjoint T.sites T'.sites → A ≤ C → α.Room B A C → T.K x C ⊓ T'.space ≤ T.D T' α ⊔ T.K x A ⊓ T'.K x B

class Variety.Generating (S : Variety Ω G P) : Prop where
  out : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (Q : Type) (_ : MulAction G Q) (S₀ : Variety N G Q),
    S.Like S₀ ∧ ∀ x, S₀.GeneratesAt .univ x

theorem Variety.Like.generating {S : Variety Ω G P} {S' : Variety Ω' G P'} (h : S'.Like S) [s : S.Generating] : S'.Generating :=
  have ⟨N, a, b, c, Q, d, S₀, l, k⟩ := s.out; ⟨N, a, b, c, Q, d, S₀, h.trans l, k⟩

end SteinbergForms
