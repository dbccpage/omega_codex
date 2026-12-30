import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.LogarithmicGap
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Sections
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Defs

noncomputable section

namespace SteinbergRankThree.Bundles

open Maass Half Lam MeasureTheory Function
open scoped NNReal

variable [Datum] {σ : Scale} {P Δ H : Type} [Leaf P] [Group Δ] [MulAction Δ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H]
  (a b : Map P Δ H Hs Γ G)

def graphProd (F : Gt → Hs → Hs → ℝ≥0) (g : H) (z : P) : ℝ≥0 :=
  ∏ᶠ δ : Dˣ, F (Lam.shift (a.base g) (b.base g) δ) (unitMat δ • a.leaf z) (b.leaf z)

def logWeight (ψ : Gt → ℝ) (i : σ) : H → P → ℝ≥0 := graphProd a b fun u y z => logGap y z ^ expo (ψ u) i

def gapWeight (ψ : Gt → ℝ) (i : σ) : H → P → ℝ≥0 := graphProd a b fun u y z => gap y z ^ expo (ψ u) i

def graphTube (S : Set Gt) : Set (H × P) :=
  {x | ∃ δ, Lam.shift (a.base x.1) (b.base x.1) δ ∈ S ∧ logGap (unitMat δ • a.leaf x.2) (b.leaf x.2) < 1}

open Classical in
def graphsOf (S : Set Gt) (F : Hs → Hs → ℝ≥0) : H → P → ℝ≥0 := graphProd a b fun u y z => if u ∈ S then F y z else 1

def graphCut (S : Set Gt) (g : H) (z : P) : ℝ := Real.logb ℓ (graphsOf a b S (fun y z => 1 ⊔ ℓ ⊓ ℓ ^ 5 / spread y z) g z)

def logSpread : ℝ≥0 := graphSpread ⊔ ℓ ^ 16

structure IsLogEdge (ψ : Gt → ℝ) : Prop extends IsSimple ψ where
  sparse : Sparse logSpread (support ψ)

structure Map.Slide where
  toFun : P → Hs → P
  isFn : IsFn ⊥ fun x : P × Hs => toFun x.1 x.2
  self (z) : toFun z (b.leaf z) = z
  leaf (z y) : b.leaf (toFun z y) = y

variable {b} in
def Map.Slide.Radial {α : Type*} (m : b.Slide) (f : P → α) : Prop := ∀ z y, logGap (b.leaf z) y < 1 → f (m.toFun z y) = f z

end SteinbergRankThree.Bundles
