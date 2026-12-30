import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.WideLineNets
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Graphs

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam Function Filter Finset
open scoped NNReal

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] {ι Λ : Type} [Fintype ι] [DecidableEq ι]

variable (σ) in
theorem exists_netSize : ∃ m, ∀ w > 0, ∃ q : Fin m → σ → _, IsNet (Line.canon ()) w q :=
  Line.Wide.exists_isNet σ (p := .pi fun _ => polarisation) ⟨2, two_pos, 0, by ext : 3 <;> simp [polarisation, ← pow_mul]⟩

variable (σ) in
def netSize : ℕ := (exists_netSize σ).choose

structure FrameChainWithNet where
  R : Roots K Unit
  A : ℕ → R.At
  length : ℕ
  w : ℝ
  pos : 0 < w
  w_eq {a} : a ≤ length → (A a).w () = (A 0).w () + a * w

variable {K}

namespace FrameChainWithNet

variable (B : FrameChainWithNet K)

abbrev frame (a : ℕ) : Frame K 𝔾 Lam.Point := (B.A a).frame ()

abbrev sites : Set Site := B.R.sites ()

def net : Fin (netSize σ) → σ → (Unit → G) → (Unit → Hs) → Cl := ((exists_netSize σ).choose_spec B.w B.pos).choose

theorem isNet : IsNet (Line.canon ()) B.w B.net := ((exists_netSize σ).choose_spec B.w B.pos).choose_spec

def op (a : ℕ) (c : Fin (netSize σ)) : K.Map Unit Unit := if a < B.length then ((B.A a).op (B.A (a + 1)) (B.net c)).val else 0

end FrameChainWithNet

abbrev spare (W : ι → ℝ) : σ → (ι → G) → (ι → Hs) → ℝ≥0 := piWeight fun a => metric (W a)

namespace Roots.At

variable {R : Roots K ι} (A : R.At) (W : ι → ℝ) (w : ℝ) (μ : PiLine ι)

structure Holds : Prop where
  le : W ≤ A.w
  same : A.cocycle.Same ((Cocycle.pi fun a => canonical (W a)) * μ.cocycle w)

abbrev line : K.Sub Unit := A.sub (spare W * μ.weight w)

end Roots.At

variable (ι Λ) in
structure Hanging where
  up : Λ → ι ⊕ Λ
  depth : Λ → ℕ
  depth_lt {b c} : up b = .inr c → depth c < depth b
  α : Λ → Profile 𝔾

namespace Hanging

variable [Fintype Λ] [DecidableEq Λ] (F : Hanging ι Λ) (R : Roots K ι) (W : ι → ℝ) (S : Λ → Set Site) (T : ι → Frame K 𝔾 Lam.Point)
  (L : Λ → Frame K 𝔾 Lam.Point)

def diagonalSum₂ : K.Sub Unit := univ.sup fun b => (Sum.elim T L (F.up b)).D (L b) (F.α b)

def load (u : ι ⊕ Λ) : ℝ := ∑ b with F.up b = u, (F.α b).peak

structure Fits : Prop where
  mem (b) : L b ∈ frames K
  subset (b) : (L b).sites ⊆ S b
  countable (b) : (S b).Countable
  apart (i b) : Disjoint (R.sites i) (S b)
  disjoint : Pairwise (Disjoint on S)
  sparse (b) : Sparse graphSpread (support (F.α b))
  root (i) : graphCostWidth * F.load (.inl i) < W i
  wide (b) : rate * (graphCostWidth * ((F.α b).peak + F.load (.inr b))) < (L b).width

end Hanging

end SteinbergRankThree.Picard
