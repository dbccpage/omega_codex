import Gln.GaussianModel.RationalPoints.Height.NearlyExactPoints
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Defs
import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.HermitianMatrices

noncomputable section
namespace GaussianFoundations.Points
open Filter Topology
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] {σ : Type} {I : Type*}

namespace Point
variable (P Q : Point k L)

def slack : ℝ := P.naive - P.canonical

def polar : ℂ := ⟨((P + Q).canonical - P.canonical - Q.canonical) / 2, (P.canonical + Q.canonical - (P + (⟨0, 1⟩ : GaussianInt) • Q).canonical) / 2⟩

def pairing : ℂ := P.polar (Q.copy (exists_indep (P line) (Q line)).choose)

def variance : ℝ := P.canonical - (P.pairing P).re

open Classical in
def degree [Fintype σ] (P : σ → Point k L) : Herm σ →+ ℝ :=
  .mk' (fun N => ∑ j, ∑ l, ((N j l : ℂ) * if j = l then ((P j).canonical : ℂ) else (P j).pairing (P l)).re) fun _ _ => by
    simp only [Herm.add_apply, map_add, add_mul, Complex.add_re, Finset.sum_add_distrib]

end Point

structure Tight (l : Filter I) (P : I → Point k L) : Prop where
  isBundleLineTerm (i) : Bdl (P i line)
  bounded : ∃ B, ∀ᶠ i in l, (P i).naive ≤ B
  slack : Tendsto (fun i => (P i).slack) l (𝓝 0)

structure ScalesHeights {K : Class L} (φ : PHom K L') (c : ℝ) : Prop where
  mem_perm (g) {X : L.Sub (Fin 4)} : K X → K (perm g X)
  map_perm (g) {X : L.Sub (Fin 4)} : K X → φ (perm g X) = perm g (φ X)
  mapIsBundle {X : L.Sub (Fin 4)} : K X → Bdl X → Bdl (φ X)
  ht_eq {X : L.Sub (Fin 4)} : K X → Bdl X → ht (φ X) = c * ht X

end GaussianFoundations.Points
