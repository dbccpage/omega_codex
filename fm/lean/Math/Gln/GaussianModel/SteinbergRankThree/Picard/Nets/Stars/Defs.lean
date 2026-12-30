import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.Multiplication
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Frame

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (ι : Type) [Fintype ι]

structure Roots where
  label : ι → Label K Hs Γ G
  sites : ι → Set Site
  countable (a) : (sites a).Countable
  disjoint : Pairwise fun a b => Disjoint (sites a) (sites b)
  apart : Apart label

variable {K ι} [DecidableEq ι] (R : Roots K ι)

namespace Roots

abbrev pi : Label K (ι → Hs) (ι → Γ) (ι → G) := .pi _ R.apart

structure At where
  w : ι → ℝ
  pos (a) : 0 < w a
  src (a) : (R.label a).Source (canonical (w a))
  subset (a) : (src a).sites ⊆ R.sites a

namespace At

variable {R} (A B : R.At)

abbrev framings : DisjointFramings K ι := ⟨fun a => ⟨R.label a, A.w a, A.pos a, A.src a⟩, fun a b n => (R.disjoint n).mono (A.subset a) (A.subset b)⟩

abbrev frame (a : ι) : Frame K 𝔾 Lam.Point := (A.framings a).frame

abbrev cocycle : Cocycle σ (ι → Hs) (ι → Γ) := .pi fun a => canonical (A.w a)

abbrev source : R.pi.Source A.cocycle := A.framings.source

def sub (ρ : σ → (ι → G) → (ι → Hs) → NNReal) : K.Sub Unit := A.source.sub (R.pi.T A.cocycle ρ)

structure Maps (f : σ → (ι → G) → (ι → Hs) → Cl) : Prop extends IsTimes f where
  smul (γ g) : IsNull fun i z => A.cocycle γ i z * f i g z - B.cocycle γ i z * f i (γ⁻¹ • g) (γ⁻¹ • z)

def op (f : σ → (ι → G) → (ι → Hs) → Cl) : Bop K := B.source.code (R.pi.times f A.source.sec)

end At

end Roots

end SteinbergRankThree.Picard
