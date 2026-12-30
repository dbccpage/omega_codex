import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.FlatRoots

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {u : ℕ → ℝ} {𝓛 : LeafFamily v}

variable (v u) in
structure IsBoundedRootSequence (Q : ℕ → Set Site) (r : ℕ → Root Ω G P) : Prop where
  countable (n) : (Q n).Countable
  lies (n) : (r n).Lies v (Q n)
  width (n) : (r n).frame.width = u n
  size : ∃ C, ∀ᶠ n in hyperfilter ℕ, exc (r n).source (r n).null ≤ C * (r n).unit

@[simps] def Branch.toRoot {J} (b : Branch 𝓛 J) (k : Fin J → ℕ) : Root Ω G P :=
  ⟨b.root, b.space k, Stars.starRelations₂ b.root (fun j => (b.leaf j).frame (k j)) b.α, b.sites, b.unit⟩

variable (𝓛 u) in
structure NetsExactOnTests (β : Profile G) (T : ℕ → Frame Ω G P) (X : ℕ → Test v 0) (κ : ℕ → ℝ) : Prop where
  frame (n) : (X n).frame 0 = T n
  pos (n) : 0 < κ n
  size : ∃ C, ∀ᶠ n in hyperfilter ℕ, rk (T n).space * exc ((X n).coef 0) ((X n).rel 0) ≤ C * κ n
  leaf {I} {b : ℕ → Branch 𝓛 I} : Branch.Thin u b → (∀ n, Disjoint (b n).sites (X n).sites) → ∀ (k : Fin I → ℕ) j,
    Nearly (fun n d => ((b n).leaf j).op (k j + d)) (fun n d => (X n).space 0 ⊓ (b n).space (k + Pi.single j d))
      (fun n d => (X n).rel 0 ⊔ (b n).branchRelations (k + Pi.single j d) (T n) (u n • β)) fun n => κ n * (b n).unit

variable (v u) in
structure Pair (β : Profile G) where
  (T T' : ℕ → Frame Ω G P)
  R : ℕ → Set Site
  one_le (n) : 1 ≤ u n
  large : Tendsto u (hyperfilter ℕ) atTop
  cell : IsCell S β
  sized (n) : Sized v (u n) 2 (T n)
  sized' (n) : Sized v (u n) 2 (T' n)
  countable (n) : (R n).Countable
  le (n) : (T n).sites ⊆ R n
  le' (n) : (T' n).sites ⊆ R n
  disjoint (n) : Disjoint (T n).sites (T' n).sites

namespace Pair

variable {β : Profile G} (p : Pair v u β) (X : ℕ → Ω.Sub Unit) (r r' : ℕ → Root Ω G P)

abbrev swap : Pair v u β := ⟨p.T', p.T, p.R, p.one_le, p.large, p.cell, p.sized', p.sized, p.countable, p.le', p.le, fun n => (p.disjoint n).symm⟩

structure Apart (Q Q' : ℕ → Set Site) : Prop where
  left (n) : Disjoint (p.R n) (Q n)
  right (n) : Disjoint (p.R n) (Q' n)
  roots (n) : Disjoint (Q n) (Q' n)

def unit (n : ℕ) : ℝ := β.area * ((p.T n).unit * u n ^ 2 * (r n).unit) * (β.area * ((p.T' n).unit * u n ^ 2 * (r' n).unit))

def rank (n : ℕ) : ℝ :=
  exc (X n ⊓ ((r n).source ⊓ (r' n).source)) ((r n).rootRelations (p.T n) (u n • β) ⊔ (r' n).rootRelations (p.T' n) (u n • β)) / p.unit r r' n

def corank (n : ℕ) : ℝ := number (p.T n) (p.T' n) (u n • β) (r n) (r' n) (X n) / p.unit r r' n

abbrev whole (n : ℕ) : Ω.Sub Unit := (p.T n).space ⊓ (p.T' n).space

variable (𝓛) in
structure HasExactLeafNets : Prop where
  const (n) : v.const (X n)
  «on» (n) : On (p.R n) (X n)
  le (n) : X n ≤ p.whole n
  exact (B B' : ThinBranchSequence 𝓛 u) : p.Apart (fun n => (B.b n).sites) (fun n => (B'.b n).sites) → ∀ j, ∀ᶠ n in hyperfilter ℕ,
    Exact (fun d => ((B.b n).leaf j).op (B.k j + d)) (fun d => X n ⊓ ((B.b n).space (B.k + Pi.single j d) ⊓ (B'.b n).space B'.k))
      (fun d => (B.b n).branchRelations (B.k + Pi.single j d) (p.T n) (u n • β) ⊔ (B'.b n).branchRelations B'.k (p.T' n) (u n • β)) 0

end Pair

end

end SteinbergRankThree.Picard.Modules
