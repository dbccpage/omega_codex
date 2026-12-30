import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.SimplexExponents
import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.OperatorProducts
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.Defs

noncomputable section

namespace SteinbergForms.Leaf

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (IsProj)
open SteinbergRankThree.Datum (ℓ)
open Filling (Divisor)
open scoped NNReal Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n m : ℕ} {Γ G ι : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G]

@[ext] structure Rim where
  centre : Roots ℂ_[ℓ]
  depth : ℚ
  pos : 0 < depth

def Rim.size (c : Rim) (y : Roots ℂ_[ℓ]) : ℝ≥0 := max ‖y - c.centre‖₊ (pw c.depth)

def Rim.Apart (c c' : Rim) : Prop := c.depth = c'.depth → pw c.depth < ‖c.centre - c'.centre‖₊

@[simps] def Vertex.over (v : Vertex m) (c : Rim) : Vertex m := ⟨v.basis, v.height, c.centre, c.depth, c.pos⟩

def Vertex.bound (v : Vertex m) (D : Divisor (m + 1)) (β : Rim →₀ ℝ) (z : Pt (m + 1)) : ℝ≥0 :=
  (D.prod fun l e => (v.metric l.side z / z.wall l.side l.form) ^ e) * β.prod fun c e => c.size z.base ^ e

namespace Annulus
variable (A : Annulus)

def Holds (μ : ℝ) (c : Rim) : Prop := c.size A.centre ≤ pw (A.depth + μ) ∧ ∀ h ∈ A.holes, pw (h.2 - μ) ≤ c.size h.1

def Misses (c : Rim) : Prop := ∀ y ∈ A.set 0, pw c.depth ≤ ‖y - c.centre‖₊

def Inner [NeZero n] (μ : ℝ) (W : Finset (Fin 2 × (Fin n → ℚ_[ℓ]))) (Y : Set (Pt n)) : Prop := Bounded Y ∧ ∃ c > 0, Y ⊆ A.zone μ W c

end Annulus

structure HasPoles (W : Finset (Fin 2 × (Fin n → ℚ_[ℓ]))) (D : Divisor n) : Prop where
  sides (k) : ∃ l, (k, l) ∈ W
  mem : ∀ l ∈ D.support, (l.side, l.form) ∈ W

def core (P : Set (Pt n)) (ρ : ι → Pt n → ℝ≥0) (d : ι → ℝ) (t : ℝ) : Set (Pt n) := {z ∈ P | ∀ i, ρ i z ^ d i ≤ pw t}

structure Setting.Jet [Fintype ι] (L : Setting K n Γ G) (P : Set (Pt n)) (ρ : ι → Pt n → ℝ≥0) (d : ι → ℝ) (η B : ℝ) (Z : Set G) (T : Set Site)
    (e π : Bop K) where
  read : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K
  mul_read (φ) : π * read φ = read φ
  on_read {S} {φ : L.Fun} : T ⊆ S → φ.On S → (read φ).On S
  read_left {c : Bop K} (φ) : c.On Tᶜ → read (L.left c φ) = c * read φ
  read_copy {p : Equiv.Perm Site} (h φ) : (∀ s ∈ T, p s = s) → read ((L.copy p h).map φ) = p • read φ
  scale : IsProj e ∧ e.On L.sitesᶜ
  read_scale (φ) : read (L.left e φ) = read φ
  le {φ : L.Fun} {r} : φ.IsBoundedByPow Z (core P ρ d η) (fun _ => r) → ‖read φ‖₊ ≤ r
  taylor {φ : L.Fun} {s t : ℝ} : t ∈ Set.Icc 0 B → L.left e φ = φ → φ.Near P (fun _ => pw (s + t)) → φ.IsBoundedByPow Z (core P ρ d η) (fun _ => pw s) →
    ‖read φ‖₊ ≤ pw (s + t) → φ.IsBoundedByPow Z (core P ρ d (η + t)) fun _ => pw (s + t)
  exists_lift {d' : ι → ℝ} : (∀ i, d' i ∈ Set.Ioo 0 (d i)) → ∃ (φ : L.Fun) (p : Bop K), IsProj p ∧ π * p = p ∧ p * π = p ∧
    p.rank * ∏ i, d i = π.rank * ∏ i, d' i ∧ p * read φ = p ∧ φ.Analytic P ∧
    φ.IsBoundedByPow .univ P (fun z => max 1 (pw (-η) * Finset.univ.sup fun i => ρ i z ^ d' i)) ∧
    ∀ (ψ : L.Fun) (s t : ℝ), η ≤ t → (∀ i, t * d i ≤ B * d' i) → ψ.Near P (fun _ => pw s) → ψ.IsBoundedByPow Z (core P ρ d' t) (fun _ => pw s) →
      ‖p * read ψ‖₊ ≤ pw (s - t)

abbrev Colour (m : ℕ) := Option (Fin 2 × Fin m)

abbrev Side := Fin 2 ⊕ Rim

def sides (V : Finset Rim) : Finset Side := Finset.univ.disjSum V

def Rim.volume (c : Rim) (m : ℕ) (d : Side → ℝ) : ℝ := (d (.inl 0) * d (.inl 1)) ^ m * d (.inr c)

def Vertex.plane (v : Vertex m) (k : Fin 2) (x : Tilted) : Fin (m + 1) → Curve := ∑ i : Fin (m + 1), teich x ^ (m - i) • v.row k i

structure Grid (v : Vertex m) (V : Finset Rim) where
  count : ℕ
  count_pos : 0 < count
  root : Fin 2 → Colour m × Fin count → Tilted
  spot : Rim → Colour m × Fin count → Roots ℂ_[ℓ]
  root_le (k a) : ‖root k a‖₊ ≤ 1
  root_far (k) : Pairwise fun a b => ‖root k a - root k b‖₊ = 1
  spot_le : ∀ c ∈ V, ∀ a, ‖spot c a - c.centre‖₊ ≤ pw c.depth
  spot_far : ∀ c ∈ V, ∀ c' ∈ V, ∀ a a', ‖spot c a - spot c' a'‖₊ < pw c.depth → c = c' ∧ a = a'

def patterns (m : ℕ) : Finset (Colour m → Option (Fin 2)) := Finset.univ.image fun (p : Equiv.Perm (Colour m)) i => (p i).map Prod.fst

namespace Grid
variable {v : Vertex m} {V : Finset Rim} (X : Grid v V)

def dist : Side → Colour m × Fin X.count → Pt (m + 1) → ℝ≥0
  | .inl k, a, z => ‖z.form k (v.plane k (X.root k a))‖₊ / v.metric k z
  | .inr c, a, z => ‖z.base - X.spot c a‖₊ / c.size z.base

def size (d : Side → ℝ) (z : Pt (m + 1)) : ℝ≥0 := Finset.univ.sup fun i => ∏ k ∈ sides V, ∏ a, X.dist k (i, a) z ^ (d k / X.count)

def tubes (d : Side → ℝ) (t : ℝ) : Set (Pt (m + 1)) := {z | Roots.log z.base ≠ 0 ∧ X.size d z ≤ pw t}

abbrev Node := V × patterns m × (Colour m → Fin X.count)

variable {X}

def Node.side (u : X.Node) (i : Colour m) : Side := (u.2.1.1 i).elim (.inr u.1) .inl

def Node.dist (u : X.Node) (i : Colour m) : Pt (m + 1) → ℝ≥0 := X.dist (u.side i) (i, u.2.2 i)

def Node.class (u : X.Node) : Set (Pt (m + 1)) := {z | Roots.log z.base ≠ 0 ∧ ∀ i, u.dist i z < 1}

end Grid

structure Setting.Listing (L : Setting K (m + 1) Γ G) (v : Vertex m) (V : Finset Rim) extends Grid v V where
  apart : (V : Set Rim).Pairwise Rim.Apart
  depth : Option (Fin 2) → ℕ
  depth_pos (k) : 0 < depth k
  J : Type
  [fintype : Fintype J]
  node : J → toGrid.Node
  leaves : J → Set G
  piece : J → Set (Pt (m + 1))
  point : J → G × Pt (m + 1)
  point_mem (j) : point j ∈ leaves j ×ˢ piece j
  measurable (j) : MeasurableSet (leaves j)
  leaves_subset (j) : leaves j ⊆ L.window
  affinoid (j) : Affinoid (piece j)
  dist_le (j) : ∀ z ∈ piece j, ∀ i, (node j).dist i z ≤ pw (depth ((node j).2.1.1 i))
  unique (u : toGrid.Node) (g : G) {z : Pt (m + 1)} : Roots.log z.base ≠ 0 → (∀ i, u.dist i z ≤ pw (depth (u.2.1.1 i))) →
    ∃! p : Γ × J, node p.2 = u ∧ L.toG p.1 * g ∈ leaves p.2 ∧ L.toSL p.1 • z ∈ piece p.2
  eq_or_disjoint {j j'} (h : SL(m + 1, ℚ_[ℓ])) : node j = node j' → h • piece j' = piece j ∨ Disjoint (h • piece j') (piece j)
  mass : ℚ
  hasMass (j) : Filling.Cells.HasMass (piece j) (fun i z => ((node j).dist i z / pw (depth ((node j).2.1.1 i)) : ℝ≥0)) mass
  covolume : ℝ
  covolume_pos : 0 < covolume
  sum_volume (u) : ∑ j, Set.indicator {j | node j = u} (fun j => volume.real (leaves j)) j = covolume

namespace Setting.Listing
attribute [instance] fintype
variable {L : Setting K (m + 1) Γ G} {v : Vertex m} {V : Finset Rim} (X : L.Listing v V) (d : Side → ℝ)

def rim (j : X.J) : Rim := (X.node j).1

def unit : ℝ := (patterns m).card * X.covolume * (L.unit * X.mass * Grids.simplex (Colour m))

def share (Z : Set G) : ℝ := volume.real Z / ((patterns m).card * X.covolume * X.count ^ (2 * m + 1))

def loss : ℝ := (∑ k ∈ sides V, d k) * ((∑ k, X.depth k + 1 : ℕ) / X.count)

protected def core (j : X.J) (t : ℝ) : Set (Pt (m + 1)) := core (X.piece j) (X.node j).dist (fun i => d ((X.node j).side i) / X.count) t

protected abbrev Jet (j : X.J) := L.Jet (X.piece j) (X.node j).dist (fun i => d ((X.node j).side i) / X.count) (X.loss d)

abbrev Jets (T : Set Site) (e : Bop K) (π : X.J → Bop K) := ∀ j, X.Jet d j 1 (X.leaves j) T e (π j)

end Listing

def long (L : Setting K (m + 1) Γ G) (v : Vertex m) (V : Finset Rim) : Filter (L.Listing v V) :=
  comap (fun X => ((∑ k, X.depth k + 1 : ℕ) / X.count : ℝ)) (𝓝 0) ⊓
    ⨅ c : V, comap (fun X => ⋃ p, Grid.Node.class (X := X.toGrid) (c, p)) (v.over c).generic.smallSets

end SteinbergForms.Leaf.Setting
