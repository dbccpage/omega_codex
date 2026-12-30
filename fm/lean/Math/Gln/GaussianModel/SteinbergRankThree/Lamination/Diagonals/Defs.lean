import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorAlongGraph
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.GraphIdeals

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half MeasureTheory Function
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type}

def graphWeight (a b : ι) (ψ : Gt → ℝ) (i : σ) (g : ι → G) (z : ι → Hs) : ℝ≥0 :=
  ∏ᶠ δ : Dˣ, gap (unitMat δ • z a) (z b) ^ expo (ψ (shift (g a) (g b) δ)) i

def graphGap (a b : ι) (S : Set Gt) (g : ι → G) (z : ι → Hs) : ℝ≥0 := ∏ᶠ δ ∈ shift (g a) (g b) ⁻¹' S, gap (unitMat δ • z a) (z b)

def inside (ε : ℝ) (ψ : Profile 𝔾) : Gt → ℝ := below ε (ψ.lower ε)

def graphCostWidth : ℕ := nef_graphs.choose

def graphSpread : ℝ≥0 := nef_graphs.choose_spec.choose ⊔ (exists_spread_le_of_gap.choose + 2)

structure IsEdge (ψ : Gt → ℝ) : Prop extends IsSimple ψ where
  sparse : Sparse graphSpread (support ψ)

structure OnCell (x : Point) (ψ : Gt → ℝ) (Z : Set G) (z : Hs) (t : ℝ) : Prop where
  measurable : MeasurableSet Z
  out : ∃ u : Gt, u • x = point z ∧ ∀ g ∈ Z, t ≤ ψ (onLeaf u g)

variable [Fintype ι]

structure Needs (w : ι → ℝ) (ρ : σ → (ι → G) → (ι → Hs) → ℝ≥0) : Prop where
  nonneg (a) : 0 ≤ w a
  keeps : (1 : Cocycle σ (ι → Hs) (ι → Γ)).Keeps ρ
  isNef : IsNef fun i g z => piWeight (fun a => metric (w a)) i g z * ρ i g z

variable [DecidableEq ι]

namespace Cuts

variable (L : Cuts K (ι → Hs) (ι → G))

def along (a : ι) (φ : (ι → Hs) → Hs) (t : ℝ) : L.End := L.app fun i => taylorAlong (expo t i) a φ

def pointJets (a : ι) (Z : Set G) (y : Hs) (t : ℝ) : L.End := L.only (eval a ⁻¹' Z) * L.along a (fun _ => y) t

def graphJets (a b : ι) (Z : Set (ι → G)) (δ : Dˣ) (t : ℝ) : L.End := L.only Z * L.along b (fun z => unitMat δ • z a) t

def graphKer (a b : ι) (ψ : Gt → ℝ) : L.Sub :=
  ⨅ (δ) (t) (Z) (_ : MeasurableSet Z) (_ : ∀ g ∈ Z, t ≤ ψ (shift (g a) (g b) δ)), LinearMap.ker (L.graphJets a b Z δ t)

def boxKer (F : List ι) (x : ι → Point) (A : ι → Gt → ℝ) : L.Sub :=
  ⨅ (Z : ι → Set G) (y : ι → Hs) (t : ι → ℝ) (_ : ∀ a ∈ F, OnCell (x a) (A a) (Z a) (y a) (t a)),
    LinearMap.ker (F.map fun a => L.pointJets a (Z a) (y a) (t a)).prod

end Cuts

variable (K ι) in
structure DisjointFramings where
  toFun : ι → Framing K
  disjoint : Pairwise fun a b => Disjoint (toFun a).source.sites (toFun b).source.sites

namespace DisjointFramings

instance : CoeFun (DisjointFramings K ι) fun _ => ι → Framing K := ⟨toFun⟩

variable (T : DisjointFramings K ι)

theorem apart : Apart fun a => (T a).label := Label.Source.apart (fun a => (T a).source) T.disjoint

def label : Label K (ι → Hs) (ι → Γ) (ι → G) := .pi _ T.apart

def cocycle : Cocycle σ (ι → Hs) (ι → Γ) := .pi fun a => canonical (T a).w

protected def metric : σ → (ι → G) → (ι → Hs) → ℝ≥0 := piWeight fun a => metric (T a).w

def source : T.label.Source T.cocycle := .pi (fun a => (T a).source) T.disjoint

def ideal (ρ : σ → (ι → G) → (ι → Hs) → ℝ≥0) : T.label.Sub := T.label.T T.cocycle fun i g z => T.metric i g z * ρ i g z

end DisjointFramings

end SteinbergRankThree.Lam
