import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing

noncomputable section
namespace SteinbergRankThree.Gauss.Cell
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open scoped NNReal

variable {F F' : Lin} [Tensor F] [Tensor F']

@[simp] def map (σ : SitedFieldEmbedding F F') : Cell F → Cell F'
  | piece N A C r => piece (σ N) (σ A) (σ C) r
  | add Γ Δ => add (Γ.map σ) (Δ.map σ)
  | inf Γ Δ => inf (Γ.map σ) (Δ.map σ)
  | smul t Γ => smul t (Γ.map σ)

variable [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P}

inductive Vanishes (v : S.Var) : Cell F → Profile G → Prop
  | piece {N A A' C r E} : v.Vanishes E C A' → Vanishes v (.piece N A C r) ((r - exc A' A) • E)
  | add {Γ Δ ψ φ} : Vanishes v Γ ψ → Vanishes v Δ φ → Vanishes v (.add Γ Δ) (ψ + φ)
  | inf {Γ Δ ψ} : Vanishes v Γ ψ → Vanishes v Δ ψ → Vanishes v (.inf Γ Δ) ψ
  | smul {Γ ψ} (t : ℝ≥0) : Vanishes v Γ ψ → Vanishes v (.smul t Γ) ((t : ℝ) • ψ)
  | mono {Γ ψ φ} : Vanishes v Γ ψ → φ ≤ ψ → Vanishes v Γ φ

theorem vanishes_K {v : S.Var} {T : Frame F G P} {α φ ψ : Profile G} (m : T ∈ v.frames) (e : S.Fits T ψ) (f : S.Fits T α) (i : Margin α φ ψ) (r : ℝ) :
    Vanishes v (.piece T.space (T.K v.pt α) (T.K v.pt ψ) r) (r • φ) := by
  simpa using Vanishes.piece (N := T.space) (A := T.K v.pt α) (r := r) (v.vanishes_K m e f i)

end SteinbergRankThree.Gauss.Cell
