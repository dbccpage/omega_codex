import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FamilyValue
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FramesInCopies

noncomputable section

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Lin.Sub
open Filling.Divisor (deg)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {P : Type} {G : DimGroup} [MulAction G P] (Y : Fibre n K)
  (V : Variety K G P) (pt : Y.Pt → P)

abbrev mixed (D : Filling.Divisor n) (N : Frame K G P) (ψ : Cell G) : K.Sub (Fin (Y.dim D)) := Lengths.sections Y D fun y => N.K (pt y) ψ

def Algebraic (N : Frame K G P) : Prop := ∀ ψ, HodgeMetricFramesVote.Approx Y {Y.gauss.mean} fun y => N.K (pt y) ψ

structure Framed where
  width : (Fin 2 → ℝ) →ₗ[ℝ] Width
  degree : ℝ
  Z (D : Filling.Divisor n) : P → Cell G → K.Sub (Fin (Y.dim D))
  diagonal : ∃ (σ : Equiv.Perm (Fin 2)) (c : Width), c.Pos ∧ ∀ a, width a = c * a ∘ σ
  rk_frame {D} : D.Ample → rk (Y.frame D) = degree * G.vol (width (deg D))
  generic : Tendsto pt Y.gauss.mean.ae V.generic
  algebraic {N} : N ∈ V.frames → Algebraic Y pt N
  le (D x ψ) : Z D x ψ ≤ Y.frame D
  on (D x ψ) : On Y.sites (Z D x ψ)
  near {D U} : D.Ample → U.Countable → Disjoint Y.sites U → ∀ s : Finset (Cell G), ∀ ε > 0, ∃ M ∈ V.frames, M.width = width (deg D) ∧
    ∃ f, Carries U (Y.frame D) M f ∧ ∀ ψ ∈ s, ∀ x, dist (f (M.K x ψ)) (Z D x ψ) ≤ ε
  exists_frame {D} : D.Ample → ∀ p : MultipliedEmbedding Y.sites (Y.frame D), ∃ R ∈ V.full.frames, R.width = width (deg D) ∧ R.sites = Y.sites ∪ p.sites ∧
    R.space = p.app (Y.frame D) ∧ (∀ x ψ, R.K x ψ = p.app (Z D x ψ)) ∧
    ∀ N ψ, Algebraic Y pt N → Disjoint R.sites N.sites → V.full.Fits R ψ → V.full.Fits N ψ → R.D N ψ = p.app (mixed Y pt D N ψ)
  near_mixed {D U M N ψ} (g : G) : D.Ample → U.Countable → Disjoint Y.sites U → Disjoint M.sites (Y.sites ∪ U) → M.width = width (deg D) → N.sites ⊆ U →
    Algebraic Y pt N → V.Fits M ψ → V.full.Fits N ψ → ∀ ε > 0, ∃ f, Carries U (Y.frame D) M f ∧ dist (f (M.D N (ψ.about g))) (mixed Y pt D N (ψ.about g)) ≤ ε

end SteinbergForms.Cover
