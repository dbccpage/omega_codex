import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.Superharmonic
import Gln.GaussianModel.SteinbergForms.Lamination.CanonicalBundles
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Chamber
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximations

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Set

def Bdd [SteinbergRankThree.Datum] {m : ℕ} (R : ℕ) (h : GL (Fin (m + 1)) ℚ_[ℓ]) : Prop := ∀ j k, ‖h.1 j k‖ ≤ ℓ ^ R ∧ ‖h⁻¹.1 j k‖ ≤ ℓ ^ R

def OnChambers [SteinbergRankThree.Datum] {m : ℕ} (ψ : Hs m → ℝ) : Prop :=
  ∀ γ : GL (Fin (m + 1)) ℚ_[ℓ], ∃ (c : ℝ) (b : Fin (m + 1) → ℝ), ∀ z ∈ Lam.chamber, ψ (γ • z) = c + ∑ i, b i * Real.log ‖z.vec i‖

variable [Datum]

structure IsLaminationLengthCost (R : ℕ) (C : ℝ) (V : ℝ → Set G) (r : Fin 2 → ℝ) (u : G → LocalGL₂ → ℝ → Hs₂ → ℝ) : Prop where
  one_le : 1 ≤ C
  pos (j) : 0 < r j
  nhds : ∀ ε > 0, V ε ∈ 𝓝 1
  super (g h) : IsSuper (region Hs₂ R) (u g h)
  scalar (c : Fin 2 → ℚ_[ℓ]ˣ) (g h) : u g ((fun j => .scalar (Fin n) (c j)) * h) = u g h
  invariant (γ : Γ) (g h) : ∀ z ∈ region Hs₂ R, ∀ θ ≥ 0, u (Γ.toG γ * g) (unitMat γ.1 * h) θ z = u g h θ z
  frame (j) {a} (g h) : Bdd 1 a → ∀ z ∈ region Hs₂ R, (Pi.mulSingle j a : LocalGL₂) • z ∈ region Hs₂ R → ∀ θ ≥ 0,
    |u g (h * Pi.mulSingle j a) θ z - u g h θ ((Pi.mulSingle j a : LocalGL₂) • z)| ≤ C * r j
  vertex (j) {a} (g h) : Bdd 0 a → ∀ z ∈ region Hs₂ 0, ∀ θ ≥ 0, u g (h * Pi.mulSingle j a) θ z = u g h θ ((Pi.mulSingle j a : LocalGL₂) • z)
  slow (g h) : ∀ z ∈ region Hs₂ R, ∀ z' ∈ region Hs₂ R, ∀ θ ≥ 0, ∀ η > 0, (∀ j k, ‖(z' j).vec k - (z j).vec k‖ ≤ (ℓ : ℝ) ^ (-C - θ / (η * r j))) →
    |u g h θ z' - u g h θ z| ≤ C * η * θ
  continuous (g h) : ∀ ε > 0, ∀ v ∈ V ε, ∀ z ∈ region Hs₂ R, ∀ θ ≥ 0, |u (g * v) h θ z - u g h θ z| ≤ ε * θ

def leastRate (u : G → LocalGL₂ → ℝ → Hs₂ → ℝ) : ℝ := ⨅ z : region Hs₂ 0, rate (u 1 1 · z)

def typical : Filter G where
  sets := {S | ∃ O : Set (G × LocalSL), IsOpen O ∧ Dense O ∧ ∀ γ g, (Γ.toG γ * g, Γ.toSL γ) ∈ O → g ∈ S}
  univ_sets := ⟨univ, by simp⟩
  sets_of_superset := fun ⟨O, o, d, h⟩ s => ⟨O, o, d, fun γ g m => s (h γ g m)⟩
  inter_sets := fun ⟨_, o, d, h⟩ ⟨_, o', d', h'⟩ => ⟨_, o.inter o', d.inter_of_isOpen_left d' o, fun γ g m => ⟨h γ g m.1, h' γ g m.2⟩⟩

end SteinbergForms.Length
