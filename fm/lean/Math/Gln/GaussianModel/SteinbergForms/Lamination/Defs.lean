import Gln.GaussianModel.SteinbergForms.Lamination.CanonicalBundles
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Lemmas
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory
open SteinbergRankThree (AdicField)
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Type}

def haarRatio : ℝ := (volume : Measure LeafGroup).haarScalarFactor (volume.comap LeafGroup.toTranslationGroup)

def cellUnit (L : Cuts K Hs₂ LeafGroup) : ℝ := L.unit * haarRatio / m.factorial ^ 2

def cellKer (L : Cuts K Hs₂ LeafGroup) (x : Point) (ψ : Set (Gd × Width)) : L.Sub :=
  ⨅ (u : Gd) (z) (_ : u • x = point z) (t) (Z) (_ : MeasurableSet Z) (_ : ∀ g ∈ Z, (onLeaf u g, t) ∈ ψ),
    (L.boxIdeal (fun j y => gap (z j) (y j)) t).comap (L.only Z)

variable (K) in
structure Framing where
  label : Label K Hs₂ Γ LeafGroup
  w : Width
  pos : w.Pos
  source : label.Source (canonical w)

variable (K V) in
structure DisjointFramings where
  toFun : V → Framing K
  disjoint : Pairwise fun a b => Disjoint (toFun a).source.sites (toFun b).source.sites

variable (V) in
structure Edge where
  start : V ⊕ LeafGroup × Hs₂
  tip : V

namespace Edge
variable (e : Edge V)

def base (δ : D'ˣ) (z : V → Hs₂) : Hs₂ := unitMat δ • e.start.elim z Prod.snd

def addr (δ : D'ˣ) (g : V → LeafGroup) : Gd := shift (e.start.elim g Prod.fst) (g e.tip) δ

def dist (δ : D'ˣ) (j : Fin 2) (z : V → Hs₂) : ℝ≥0 := gap (e.base δ z j) (z e.tip j)

def ker [Fintype V] (L : Cuts K (V → Hs₂) (V → LeafGroup)) (ψ : Set (Gd × Width)) : L.Sub :=
  ⨅ (δ) (t) (Z) (_ : MeasurableSet Z) (_ : ∀ g ∈ Z, (e.addr δ g, t) ∈ ψ), (L.boxIdeal (e.dist δ) t).comap (L.only Z)

end Edge

variable [Fintype V]

def jointKer {ι : Type} (L : Cuts K (V → Hs₂) (V → LeafGroup)) (e : ι → Edge V) (ψ : ι → Set (Gd × Width)) : L.Sub :=
  ⨅ (δ : ι → D'ˣ) (t : ι → Width) (Z) (_ : MeasurableSet Z) (_ : ∀ g ∈ Z, ∀ k, ((e k).addr (δ k) g, t k) ∈ ψ k),
    (⨆ k, L.boxIdeal ((e k).dist (δ k)) (t k)).comap (L.only Z)

namespace DisjointFramings

instance : CoeFun (DisjointFramings K V) fun _ => V → Framing K := ⟨toFun⟩

variable [DecidableEq V] (T : DisjointFramings K V)

theorem apart : Apart fun a => (T a).label := Label.Source.apart (fun a => (T a).source) T.disjoint
def label : Label K (V → Hs₂) (V → Γ) (V → LeafGroup) := .pi _ T.apart
def cocycle : Cocycle σ (V → Hs₂) (V → Γ) := .pi fun a => canonical (T a).w
protected def metric : σ → (V → LeafGroup) → (V → Hs₂) → ℝ≥0 := piWeight fun a => metric (T a).w
def source : T.label.Source T.cocycle := .pi (fun a => (T a).source) T.disjoint

end DisjointFramings
end SteinbergForms.Lam
