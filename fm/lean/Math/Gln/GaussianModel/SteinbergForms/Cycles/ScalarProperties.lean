import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.SimilarityInvariance
import Gln.GaussianModel.SteinbergForms.Cycles.Defs
import Gln.GaussianModel.SteinbergForms.Cycles.PointAxioms.Defs

namespace SteinbergForms.Variety

open GaussianFoundations GaussianFoundations.Galois Maass

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P']

class Smooth (S : Variety Ω G P) : Prop where
  out : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (Q : Type) (_ : MulAction G Q) (S₀ : Variety N G Q), S.Like S₀ ∧ S₀.Original

theorem Like.smooth {S : Variety Ω G P} {S' : Variety Ω' G P'} (h : S'.Like S) [s : S.Smooth] : S'.Smooth :=
  have ⟨N, a, b, c, Q, d, S₀, l, k⟩ := s.out; ⟨N, a, b, c, Q, d, S₀, h.trans l, k⟩

theorem Smooth.of_scalars [IsRich Ω] {S : Variety Ω G P} (h : S.Original) : S.Smooth := ⟨Ω, _, _, ‹_›, P, _, S, .refl S, h⟩

theorem scalars [IsRich Ω] (S : Variety Ω G P) [S.Smooth] : S.Scalars :=
  have ⟨_, _, _, _, _, _, _, l, k⟩ := Smooth.out (S := S); l.scalars k.toScalars

end SteinbergForms.Variety
