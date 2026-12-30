import Gln.GaussianModel.SteinbergForms.Leaf.Weight.VerticalDivisors
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.Defs

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter
open scoped NNReal MatrixGroups Topology
variable [SteinbergRankThree.Datum] {n m : ℕ}

namespace Potential

def lg (x : ℝ≥0) : ℝ := Real.logb ℓ x

def Stays {α : Type*} [Preorder α] (ρ : Pt n → α) (a b : α) (x y : Pt n) : Prop := (ρ x ≤ a → ρ y < b) ∧ (ρ y ≤ a → ρ x < b)

def close (B : Set (Pt n)) : Filter (Pt n × Pt n) :=
  𝓟 {p | p.1 ∈ B} ⊓ generate {N | ∃ s : Stage, ∃ g ∈ s.polys n, ∃ a b, a < b ∧ N = {p | Stays (‖g ·‖₊) a b p.1 p.2}}

def around (B : Set (Pt n)) : Filter (Pt n) := (close B).map Prod.snd

def fine (B : Set (Pt n)) : Filter (Set (Pt n)) := (close B).lift' fun N => {V | ∃ x ∈ B, ∀ z ∈ V, (x, z) ∈ N}

def Slow {α : Type*} [TopologicalSpace α] (B : Set (Pt n)) (ρ : Pt n → α) : Prop :=
  ∀ 𝒲 : Ultrafilter (Pt n × Pt n), 𝒲.1 ≤ close B → ∃ a, Tendsto (fun p => ρ p.1) 𝒲.1 (𝓝 a) ∧ Tendsto (fun p => ρ p.2) 𝒲.1 (𝓝 a)

def Psh (V : Set (Pt n)) [NeZero n] (φ : Pt n → ℝ) : Prop := ∀ x ∈ V, ∀ ε > 0, ∀ (ι : Type) [Finite ι] (U : ι → Set (Pt n)) (c : ι → ℝ),
  (∀ i, Affinoid (U i) ∧ U i ⊆ V ∧ ∀ z ∈ U i, φ z ≤ c i) →
    ∃ f, Analytic V f ∧ ∃ k > (0 : ℝ), (ℓ : ℝ) ^ ((φ x - ε) * k) ≤ ‖f x‖ ∧ ∀ i, ∀ z ∈ U i, ‖f z‖ ≤ (ℓ : ℝ) ^ ((c i + ε) * k)

def Harmonic (V : Set (Pt n)) (G : Pt n → ℝ) : Prop := ∃ C, ∀ k : ℝ, ∃ g, Analytic V g ∧ ∀ z ∈ V, g z ≠ 0 ∧ |lg ‖g z‖₊ - k * G z| ≤ C

def NearPsh [NeZero n] (V : Set (Pt n)) (σ : Pt n → ℝ) (E : ℝ) : Prop := ∃ φ, Psh V φ ∧ ∀ z ∈ V, |σ z - φ z| ≤ E

end Potential
open Potential

open Classical in
def Annulus.edges (A : Annulus) : Finset (Roots ℂ_[ℓ] × ℚ) := insert (A.centre, A.depth) A.holes

namespace Vertex
variable (v : Vertex m)

def pieces (S : Finset (Roots ℂ_[ℓ] × ℚ)) (F : MvPolynomial (Option (Fin 2 × Fin m)) ℤ) : Set (Pt (m + 1)) :=
  {z | ∃ e ∈ S, ∃ p, z ∈ piece ⟨v.basis, v.height, e.1, e.2, p⟩ F 0}

def green (l : Fin 2 × (Fin (m + 1) → ℚ_[ℓ])) (z : Pt (m + 1)) : ℝ := lg (v.metric l.1 z / z.wall l.1 l.2)

def toric (A : Annulus) (S : Finset (Roots ℂ_[ℓ] × ℚ)) (W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))) : Submodule ℝ (Pt (m + 1) → ℝ) :=
  .span ℝ (insert 1 (v.green '' W ∪ ((fun y z => lg ‖z.base - y‖₊) '' (A.set 0)ᶜ ∪ (fun (e : _ × ℚ) z => lg (max ‖z.base - e.1‖₊ (pw e.2))) '' S)))

def PshOn (A : Annulus) (τ : Fin 2 → ℝ) (B : Set (Pt (m + 1))) (N : Set (Pt (m + 1) × Pt (m + 1))) (σ : Pt (m + 1) → ℝ) (E : ℝ) : Prop :=
  ∀ x ∈ B, ∀ V, Affinoid V → (∀ z ∈ V, (x, z) ∈ N ∧ z.base ∈ A.set 0) →
    ∃ l : Fin 2 → _, (∀ k, Above V (·.wall k (l k))) ∧ NearPsh V (fun z => σ z + ∑ k, τ k * v.green (k, l k) z) E

def row (k : Fin 2) (i j : Fin (m + 1)) : Curve := v.basis k i j • teich (Function.surjInv untilt_surjective (toC (scalar (v.height k i)))⁻¹)

def tube (a : Fin 2 × Fin m → Curve) (r : ℝ≥0) : Set (Pt (m + 1)) :=
  {z | ∀ k i, ‖z.form k (v.row k i.succ - a (k, i) • v.row k 0)‖₊ ≤ r * ‖z.form k (v.row k 0)‖₊}

def monomials (F : MvPolynomial (Option (Fin 2 × Fin m)) ℤ) : Submonoid (Pt (m + 1) → ℝ≥0) := .closure {g | (∃ q : ℚ, g = fun _ => pw q) ∨
  (∃ k a, g = fun z => ‖z.form k a / v.form k 0 z‖₊) ∨ (∃ y, g = (‖·.base - y‖₊)) ∨ g = fun z => ‖MvPolynomial.aeval (v.coord · z) F‖₊}

def corners (F : MvPolynomial (Option (Fin 2 × Fin m)) ℤ) (μ : ℝ) {ι : Type} (a b : ι → Pt (m + 1) → ℝ≥0) : Set (Pt (m + 1)) :=
  {z | (∀ ν < μ, z ∉ v.piece F ν) ∨ 2 * m + 1 ≤ {i | a i z = b i z}.ncard}

end Vertex
end SteinbergForms.Leaf
