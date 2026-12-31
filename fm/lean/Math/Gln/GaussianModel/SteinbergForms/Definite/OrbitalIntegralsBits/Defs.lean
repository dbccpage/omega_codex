import Gln.GaussianModel.SteinbergForms.Definite.Defs

noncomputable section
namespace SteinbergForms.Definite
open MeasureTheory
open IsLattice (domain)
open scoped ENNReal
variable [Datum] {p : ℕ} [Fact p.Prime] {α : Type}

def Stable (ψ : LeafGroup → α) : Prop := ∀ c, ∃ h, CM.det h = c ∧ ∀ u, ψ (LeafGroup.conj (Full.toAddr h) u) = ψ u

def Regular [Zero α] (P : SplitPrime D p) (ψ : LeafGroup → α) : Prop :=
  ∀ g : NormOneGroup D FullAdeleRing, ψ (Full.toGc g) ≠ 0 → ∀ f k, 2 ≤ k → (P.full.glAt g).1.charpoly ≠ f ^ k

def trace (ψ : LeafGroup → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x in domain (NormOneGroup.of (B := D) FullAdeleRing), ∑' γ, ψ (Full.toGc (x⁻¹ * NormOneGroup.of FullAdeleRing γ * x))

def parahoric (S : Fin 2 → Finset (Fin n)) : Subgroup LocalSL := Minors.faceStabiliser {s | s.2 ∈ S s.1}

def traceAt (S : Fin 2 → Finset (Fin n)) (ψ : LeafGroup → ℝ≥0∞) : ℝ≥0∞ := (volume (parahoric S : Set LocalSL))⁻¹ *
  ∫⁻ x in domain Γ.diag, ∑' γ, {y : AllPlacesGroup | y.2 ∈ parahoric S}.indicator (fun y => ψ (G.toGc y.1)) (x⁻¹ * Γ.diag γ * x)

open Classical in
def faces (k : ℕ) : Finset (Fin 2 → Finset (Fin n)) := {S | (∀ i, (S i).Nonempty) ∧ (∑ i, (S i).card) % 2 = k}

end SteinbergForms.Definite
