import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Bundles MeasureTheory Function Finset
open scoped Classical

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ : Type}

@[reducible] def two {F F' : Framing K} (d : Disjoint F.source.sites F'.source.sites) : DisjointFramings K (Fin 2) :=
  ⟨![F, F'], by simp [Pairwise, Fin.forall_fin_two]; exact ⟨d, d.symm⟩⟩

@[irreducible] def edge (F F' : Framing K) (ψ : Gt → ℝ) : K.Sub Unit :=
  if d : Disjoint F.source.sites F'.source.sites then (two d).source.sub ((two d).label.graphKer 0 1 ψ) else ⊥

variable (K) in
structure TestTree extends Bundles.Tests K where
  W : Framing K
  subset : W.source.sites ⊆ B
  V_eq (s) : V ⟨.subtype _, s⟩ = W.source.space
  (τ C : ℝ)
  τ_pos : 0 < τ
  C_pos : 0 < C

namespace TestTree

variable (𝒯 : TestTree K)

def curve (g : Equiv.Perm Site) (s : ℤˣ) : Curve 𝒯.B := g • ⟨.subtype _, s⟩

def profile (S : Set Gt) : Gt → ℝ := S.indicator fun _ => 𝒯.τ

variable (ι) in
structure Star [Fintype ι] where
  root : Framing K
  leaf : ι → Framing K
  α : ι → Gt → ℝ
  peak : ι → ℝ
  isEdge (i) : IsLogEdge (α i)
  le (i u) : α i u ≤ peak i
  root_top : root.source.space = ⊤
  leaf_top (i) : (leaf i).source.space = ⊤
  root_apart (i) : Disjoint root.source.sites (leaf i).source.sites
  apart : Pairwise fun i j => Disjoint (leaf i).source.sites (leaf j).source.sites
  wide : 𝒯.C * (1 + ∑ i, (peak i + 1)) ≤ root.w

variable {𝒯} [Fintype ι] [Fintype κ] (X : 𝒯.Star ι)

namespace Star

def treeEdgeSum : K.Sub Unit := univ.sup fun i => edge X.root (X.leaf i) (X.α i)

def jets : ℝ := X.root.frame.unit * ∏ i, ((X.leaf i).frame.unit * ∫ u, X.α i u ^ 2)

def width : ℝ := X.root.frame.width + ∑ i, (X.leaf i).frame.width

variable (κ) in
structure Tree where
  up : κ → ι
  copy : κ → Equiv.Perm Site
  S : κ → Set Gt
  measurable (j) : MeasurableSet (S j)
  bounded (j) : IsCompact (closure (S j))
  sparse (j) : Sparse logSpread (S j)
  root_apart (j) : Disjoint X.root.source.sites (copy j '' 𝒯.B)
  leaf_apart (i j) : Disjoint (X.leaf i).source.sites (copy j '' 𝒯.B)
  apart : Pairwise fun i j => Disjoint (copy i '' 𝒯.B) (copy j '' 𝒯.B)
  wide (i) : 𝒯.C * (X.peak i + 1 + Nat.card {j // up j = i}) ≤ (X.leaf i).w

namespace Tree

variable {X} (T : X.Tree κ) (s : κ → ℤˣ)

def curves : Finset (Curve 𝒯.B) := univ.image fun j => 𝒯.curve (T.copy j) (s j)

def top : K.Sub Unit := univ.inf fun j => perm (T.copy j) 𝒯.W.source.space

def curveEdgePart (j : κ) (S : Set Gt) : K.Sub Unit := edge (X.leaf (T.up j)) (𝒯.W.copy (T.copy j)) (𝒯.profile S)

inductive Poly : K.Sub Unit → Prop
  | top : Poly T.top
  | bot : Poly ⊥
  | edge (i) : Poly (edge X.root (X.leaf i) (X.α i) ⊓ T.top)
  | twig (j) {S} : MeasurableSet S → S ⊆ T.S j → Poly (T.curveEdgePart j S ⊓ T.top)
  | inf {P Q} : Poly P → Poly Q → Poly (P ⊓ Q)
  | sup {P Q} : Poly P → Poly Q → Poly (P ⊔ Q)

def number : ℝ := 𝒯.ν (T.curves s) T.top -
  𝒯.ν (T.curves s) ((univ.sup fun i => edge X.root (X.leaf i) (X.α i) ⊓ T.top) ⊔ univ.sup fun j => T.curveEdgePart j (T.S j) ⊓ T.top)

def jets : ℝ := X.jets * ∏ j, volume.real (T.S j)

end Tree

end Star

variable (𝒯)

structure Lattices : Prop where
  pair {ι κ : Type} [Fintype ι] [Fintype κ] {X : 𝒯.Star ι} (T : X.Tree κ) (s) {P Q} : T.Poly P → T.Poly Q → 𝒯.Pair (T.curves s) P Q
  distrib {ι κ : Type} [Fintype ι] [Fintype κ] {X : 𝒯.Star ι} (T : X.Tree κ) {P Q Z} : T.Poly P → T.Poly Q → T.Poly Z → P ⊓ (Q ⊔ Z) ≤ P ⊓ Q ⊔ P ⊓ Z
  coprime {ι κ : Type} [Fintype ι] [Fintype κ] {X : 𝒯.Star ι} (T : X.Tree κ) (j) {S} : MeasurableSet S →
    T.top ≤ T.curveEdgePart j (T.S j ∩ S) ⊓ T.top ⊔ T.curveEdgePart j (T.S j \ S) ⊓ T.top

def Nearly (V : Set Gt) (c ε : ℝ) : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] ⦃X : 𝒯.Star ι⦄ (T : X.Tree (Fin 2)),
  (∀ a ∈ support (X.α (T.up 0)), ∀ a' ∈ support (X.α (T.up 1)), ∀ b ∈ T.S 0, ∀ b' ∈ T.S 1, b' * a' * (b * a)⁻¹ ∈ V) →
    |∑ s : ℤˣ, ∑ s' : ℤˣ, (s : ℤ) * (s' : ℤ) * T.number ![s, s'] + 2 * c * T.jets| ≤ 2 * ε * T.jets

structure Numbers (d E : ℝ) (k : Gt → ℝ) : Prop where
  one {ι : Type} [Fintype ι] {X : 𝒯.Star ι} (T : X.Tree (Fin 1)) : |∑ s, T.number ![s] - 2 * d * X.width * T.jets| ≤ E * (1 + ∑ i, (X.peak i + 1)) * T.jets
  two {ι : Type} [Fintype ι] {X : 𝒯.Star ι} (T : X.Tree (Fin 2)) : ∑ s, ∑ s', T.number ![s, s'] = 2 * d ^ 2 * T.jets
  signed (u) : ∀ ε > 0, ∃ V ∈ nhds u, 𝒯.Nearly V (k u) ε
  three {ι : Type} [Fintype ι] {X : 𝒯.Star ι} (T : X.Tree (Fin 3)) (s) : T.number s = 0

end TestTree

end SteinbergRankThree.Picard.Wild
