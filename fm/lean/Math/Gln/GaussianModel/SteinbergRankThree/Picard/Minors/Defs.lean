import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Graphs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.BuildingVertices

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Lam MvPolynomial MeasureTheory Topology
open Bundles (IsUnitFn)
open scoped NNReal

variable [Datum] (ι : Type) [Fintype ι]

abbrev Lines : Type := admissible ι

abbrev Poly : Type := MvPolynomial (Lines ι) ℝ

structure Piece where
  Z : Set (ι → G)
  v : ι → Vertex
  measurable : MeasurableSet Z
  bounded : IsCompact (closure Z)

variable {ι}

def Positive (μ : Lines ι) : Prop := ∀ g z, 0 < μ.1.ω g z

def Under (μ ν : Lines ι) : Prop := ∃ a b, Positive a ∧ Positive b ∧ (μ + a).1.Below (ν + b).1

inductive Piece.Relation (p : Piece ι) : Poly ι → Prop
  | add (μ ν : Lines ι) : Relation p (X (μ + ν) - X μ - X ν)
  | apart {n : ℕ} (μ ν : Fin n → Lines ι) (f : Fin n → (ι → Hs) → Cl) : (∀ i, IsFn ⊥ (f i)) → (∀ i, Positive (ν i) ∨ f i = 1 ∧ Under (ν i) (μ i)) →
    (∀ g ∈ p.Z, ∀ z, (∀ i, 0 < (p.v i).hat (z i)) →
      (∀ i, ‖f i z‖₊ * (ν i).1.ω g z ≤ (μ i).1.ω g z) ∧ ∃ i, ‖f i z‖₊ * (ν i).1.ω g z = (μ i).1.ω g z) → Relation p (∏ i, (X (μ i) - X (ν i)))

def Piece.ideal (p : Piece ι) : Ideal (Poly ι) := .span {x | p.Relation x}

def Covers (S : Finset (Piece ι)) : Prop := ∀ g (v : ι → Vertex), ∃ γ : ι → Γ, ∃ p ∈ S, γ • g ∈ p.Z ∧ ∀ i, unitMat (γ i) • v i = p.v i

def Bounded (χ : Poly ι →ₗ[ℝ] ℝ) : Prop := ∀ T : Finset (Poly ι), ∃ C, ∀ x S, Covers S →
  (∀ p ∈ S, ∃ c : Poly ι → ℝ, (∀ t, |c t| ≤ 1) ∧ x - ∑ t ∈ T, c t • t ∈ p.ideal) → |χ x| ≤ C

structure IsCycle (χ : Poly ι →ₗ[ℝ] ℝ) : Prop where
  bounded : Bounded χ
  vertical {μ ν : Lines ι} : Line.Like μ.1 ν.1 → ∀ x, χ (X μ * x) = χ (X ν * x)

def divisor (e : Edge ι) : Poly ι := X ⟨_, twist_mem e⟩ - X ⟨_, graph_mem e⟩

def HasSmall (𝒮 : Set (Set G)) : Prop := ∀ u : G, ∃ N ∈ 𝓝 u, ∀ U ⊆ N, IsOpen U → volume (frontier U) = 0 → U ∈ 𝒮

def HasNumbers {r : ℕ} (χ : Poly (Fin r ⊕ Fin r) →ₗ[ℝ] ℝ) (k : Fin r → Fin r → G → ℝ) : Prop := ∃ 𝒮, HasSmall 𝒮 ∧
  ∀ (π : Equiv.Perm (Fin r)) (U : Fin r → Set G) (e : Fin r → Edge (Fin r ⊕ Fin r)),
    (∀ i, U i ∈ 𝒮 ∧ (e i).a = .inl i ∧ (e i).b = .inr (π i) ∧ (e i).U = G.toGt '' U i) → ∀ s : Finset (Fin r),
      χ (∏ i, divisor (e i) * if i ∈ s then X ⟨_, canon_mem (e i).b⟩ else divisor (e i)) = if s = ∅ then ∏ i, ∫ u in U i, k i (π i) u else 0

end SteinbergRankThree.Picard.Minors
